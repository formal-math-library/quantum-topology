import Canon.InfinityCat.Simplices
import Canon.Lemmas.InfinityCat.CatElements.StagePairings
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.SSet.JoyalHorn.Basic

/-!
# Extending maps from the proper chains of stages of a horn

A horn `Λ[n, k]` with `k` not the last vertex determines an element on the chains of stages at
the last vertex that omit one vertex other than `k` or pass through one vertex before the last.
Such a map into a quasicategory extends to all chains of stages when the horn is inner, and
also for `k = 0` when the edges through the first two vertices go to invertible edges.

## Main definitions and results

* `InfinityCat.properChains`: these chains.
* `InfinityCat.exists_properChains_extension`: the extension.
-/

universe u

open CategoryTheory Simplicial SSet Opposite CoherentNerve

namespace InfinityCat

variable {n : ℕ}

/-- The last vertex of the thickening of a simplex. -/
abbrev lastVertex (n : ℕ) : SimplicialThickening (Idx.{u} (op ⦋n⦌)) :=
  ⟨⟨Fin.last n⟩⟩

/-- The vertices before the last one other than `k`. -/
def omittable (k : Fin (n + 1)) : Set (Idx.{u} (op ⦋n⦌)) :=
  {c | c.down ≠ k ∧ c.down ≠ Fin.last n}

/-- The chains of stages at the last vertex that omit one vertex other than `k` and the last or
pass through one vertex before the last. -/
abbrev properChains (k : Fin (n + 1)) : (nerve (Stage (lastVertex.{u} n))).Subcomplex :=
  chainsWith (Stage.ProperSet (omittable k)) (Stage.properSet_mono _)

/-- The starts of a chain of stages at the last vertex, as a simplex of `Δ[n]`. -/
def startsMap (n : ℕ) : nerve (Stage (lastVertex.{u} n)) ⟶ Δ[n] where
  app _ := ↾fun x => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => (x.obj i).start.as.down, fun _ _ h => (leOfHom (x.map (homOfLE h))).1⟩)
  naturality _ _ _ := rfl

theorem startsMap_apply {d : SimplexCategoryᵒᵖ} (x : (nerve (Stage (lastVertex.{u} n))).obj d)
    (i : Fin (d.unop.len + 1)) :
    stdSimplex.asOrderHom ((startsMap n).app d x) i = (x.obj i).start.as.down :=
  rfl

/-- The short stages in the order of their starts. -/
def shortMap (n : ℕ) : (Δ[n] : SSet.{u}) ⟶ nerve (Stage (lastVertex.{u} n)) where
  app d := ↾fun y => Monotone.functor
    (f := fun i => Stage.short (j := lastVertex.{u} n) ⟨stdSimplex.asOrderHom y i⟩ (Fin.le_last _))
    fun a b h => Stage.le_iff.2 ⟨(stdSimplex.asOrderHom y).monotone h, fun t ht hbt => by
      rcases Stage.mem_short.1 ht with rfl | rfl
      · exact Stage.mem_short.2 (Or.inl
          (le_antisymm ((stdSimplex.asOrderHom y).monotone h) hbt))
      · exact Stage.mem_short.2 (Or.inr rfl)⟩
  naturality _ _ _ := rfl

/-- A chain of short stages is given by its starts. -/
theorem shortMap_startsMap {d : SimplexCategoryᵒᵖ}
    (x : (nerve (Stage (lastVertex.{u} n))).obj d)
    (hx : Stage.ShortSet (Set.range x.obj)) :
    (shortMap n).app d ((startsMap n).app d x) = x :=
  CategoryTheory.Functor.ext (fun i => (Stage.eq_short (hx _ ⟨i, rfl⟩)).symm)
    fun _ _ _ => Subsingleton.elim _ _

variable {k : Fin (n + 1)}

/-- The short chains over the horn are proper or low. -/
theorem properOrLow_shortMap {d : SimplexCategoryᵒᵖ} {y : (Δ[n] : SSet.{u}).obj d}
    (hy : y ∈ (Λ[n, k] : (Δ[n] : SSet.{u}).Subcomplex).obj d) :
    Stage.ProperOrLow (omittable k) (Set.range ((shortMap n).app d y).obj) := by
  obtain ⟨c, hc⟩ := (Set.ne_univ_iff_exists_notMem _).1 ((mem_horn_iff _ _).1 hy)
  simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_or, not_exists] at hc
  by_cases hcl : c = Fin.last n
  · refine Or.inr ?_
    rintro _ ⟨i, rfl⟩
    exact show (⟨stdSimplex.asOrderHom y i⟩ : Idx.{u} (op ⦋n⦌)) < ⟨Fin.last n⟩ from
      lt_of_le_of_ne (Fin.le_last _) fun e => hc.1 i (hcl ▸ congrArg ULift.down e)
  · refine Or.inl (Or.inl ⟨⟨c⟩, ⟨hc.2, hcl⟩, ?_⟩)
    rintro _ ⟨i, rfl⟩ hmem
    rcases Stage.mem_short.1 hmem with e | e
    · exact hc.1 i (congrArg ULift.down e).symm
    · exact hcl (congrArg ULift.down e)

/-- The starts of a short chain that is proper or low lie in the horn. -/
theorem startsMap_mem_horn (hk : k ≠ Fin.last n) {d : SimplexCategoryᵒᵖ}
    {x : (nerve (Stage (lastVertex.{u} n))).obj d}
    (hB : Stage.ProperOrLow (omittable k) (Set.range x.obj))
    (hS : Stage.ShortSet (Set.range x.obj)) :
    (startsMap n).app d x ∈ (Λ[n, k] : (Δ[n] : SSet.{u}).Subcomplex).obj d := by
  rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
  simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_or, not_exists]
  have hlast : (∀ i, (x.obj i).start.as < (lastVertex.{u} n).as) →
      ∃ c, (∀ i, ¬stdSimplex.asOrderHom ((startsMap n).app d x) i = c) ∧ ¬c = k := fun h =>
    ⟨Fin.last n, fun i e => (h i).ne (ULift.ext _ _ e), hk.symm⟩
  rcases hB with (⟨c, hc, hc'⟩ | ⟨c, hc⟩) | hlow
  · exact ⟨c.down, fun i e => hc' _ ⟨i, rfl⟩
      ((ULift.ext _ _ e : (x.obj i).start.as = c) ▸ (x.obj i).path.left), hc.1⟩
  · refine hlast fun i => ?_
    have h := hc _ ⟨i, rfl⟩
    rcases hS _ ⟨i, rfl⟩ c h.2 with e | e
    · exact e ▸ h.1
    · exact absurd e h.1.ne
  · exact hlast fun i => hlow _ ⟨i, rfl⟩

variable {W : SSet.{u}}

open Truncated in
/-- In a quasicategory the third edge of a triangle with two invertible edges is invertible. -/
theorem isInvertibleEdge_δ_one [Quasicategory W] (t : W _⦋2⦌)
    (h₂ : W.IsInvertibleEdge (W.δ 2 t)) (h₀ : W.IsInvertibleEdge (W.δ 0 t)) :
    W.IsInvertibleEdge (W.δ 1 t) := by
  obtain ⟨_, _, _, a, b, c, h, rfl⟩ := SSet.Edge.CompStruct.exists_of_simplex t
  rw [h.d₂, SSet.isInvertibleEdge_iff_isIso_homMk] at h₂
  rw [h.d₀, SSet.isInvertibleEdge_iff_isIso_homMk] at h₀
  rw [h.d₁, SSet.isInvertibleEdge_iff_isIso_homMk,
    ← HomotopyCategory.homMk_comp_homMk h.toTruncated]
  infer_instance

/-- A map on the proper chains of a horn extends to all chains of stages at the last vertex, if
the horn is inner or the edges through the first two vertices go to invertible edges. -/
theorem exists_properChains_extension {m : ℕ} {k : Fin (m + 3)} [Quasicategory W]
    (hk : k ≠ Fin.last (m + 2)) (f : (properChains.{u} k : SSet.{u}) ⟶ W)
    (h₀ : k = 0 → ∀ x : (properChains.{u} k : SSet.{u}) _⦋1⦌,
      ((∀ i, (⟨0⟩ : Idx.{u} (op ⦋m + 2⦌)) ∈ (x.1.obj i).path.I) ∨
        ∀ i, (⟨1⟩ : Idx.{u} (op ⦋m + 2⦌)) ∈ (x.1.obj i).path.I) →
      W.IsInvertibleEdge (f.app _ x)) :
    ∃ F : nerve (Stage (lastVertex.{u} (m + 2))) ⟶ W, (properChains k).ι ≫ F = f := by
  let O := omittable.{u} k
  have hle : properChains k ≤ chainsWith (Stage.ProperOrLow O) (Stage.properOrLow_mono O) :=
    chainsWith_mono fun _ => Or.inl
  obtain ⟨f₁, hf₁⟩ := (Stage.lowToggle O).exists_extension (Stage.properSet_mono O)
    (Stage.properOrLow_mono O) hle f
  let hornMap : (Λ[m + 2, k] : SSet.{u}) ⟶
      (chainsWith (Stage.ProperOrLow O) (Stage.properOrLow_mono O) : SSet.{u}) :=
    Subcomplex.lift (Λ[m + 2, k].ι ≫ shortMap (m + 2)) (by
      rintro d _ ⟨y, rfl⟩
      exact properOrLow_shortMap y.2)
  obtain ⟨τ, hτ⟩ : ∃ τ : Δ[m + 2] ⟶ W, Λ[m + 2, k].ι ≫ τ = hornMap ≫ f₁ := by
    by_cases h0 : k = 0
    · subst h0
      let a : Stage (lastVertex.{u} (m + 2)) := Stage.short ⟨0⟩ (Fin.zero_le _)
      let c : Stage (lastVertex.{u} (m + 2)) := Stage.short ⟨1⟩ (Fin.le_last _)
      let b : Stage (lastVertex.{u} (m + 2)) := a.addVertex ⟨1⟩
      have hab : a ≤ b := Stage.le_iff.2 ⟨le_rfl, fun _ ht _ => Or.inl ht⟩
      have hb : (⟨1⟩ : Idx.{u} (op ⦋m + 2⦌)) ∈ b.path.I :=
        Or.inr ⟨rfl, Fin.zero_le (1 : Fin (m + 3)), Fin.le_last _⟩
      have hbc : b ≤ c := Stage.le_iff.2 ⟨Fin.zero_le (1 : Fin (m + 3)), fun t ht hct => by
        rcases ht with ht | ⟨rfl, -, -⟩
        · rcases Stage.mem_short.1 ht with rfl | rfl
          · exact absurd hct (not_le.2 (show (0 : Fin (m + 3)) < 1 from Fin.zero_lt_one))
          · exact Stage.mem_short.2 (Or.inr rfl)
        · exact Stage.mem_short.2 (Or.inl rfl)⟩
      let t : ComposableArrows (Stage (lastVertex.{u} (m + 2))) 2 :=
        ComposableArrows.mk₂ (homOfLE hab) (homOfLE hbc)
      have ht : Stage.ProperOrLow O (Set.range t.obj) := by
        refine Or.inr ?_
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Fin.last_pos'
        · exact Fin.last_pos'
        · exact show (1 : Fin (m + 3)) < Fin.last (m + 2) from Fin.one_lt_last
      let t' : (chainsWith (Stage.ProperOrLow O) (Stage.properOrLow_mono O) : SSet.{u}) _⦋2⦌ :=
        ⟨t, ht⟩
      let T := chainsWith (Stage.ProperOrLow O (j := lastVertex.{u} (m + 2)))
        (Stage.properOrLow_mono O)
      have hedge : ∀ (i : Fin 3) (v : Idx.{u} (op ⦋m + 2⦌)),
          v.down ≠ Fin.last (m + 2) → (v = ⟨0⟩ ∨ v = ⟨1⟩) →
            (∀ l : Fin 2, v ∈ (((nerve _).δ i t : ComposableArrows _ 1).obj l).path.I) →
              W.IsInvertibleEdge (W.δ i (f₁.app _ t')) := by
        intro i v hv hv01 hl
        have hp : Stage.ProperSet O
            (Set.range ((nerve _).δ i t : ComposableArrows _ 1).obj) := by
          refine Or.inr ⟨v, ?_⟩
          rintro _ ⟨l, rfl⟩
          exact ⟨lt_of_le_of_ne (Fin.le_last _) fun e => hv (congrArg ULift.down e), hl l⟩
        have h := h₀ rfl ⟨(nerve _).δ i t, hp⟩ (by
          rcases hv01 with rfl | rfl
          · exact Or.inl hl
          · exact Or.inr hl)
        rw [← hf₁] at h
        have e : W.δ i (f₁.app _ t') = f₁.app _ ((T : SSet.{u}).δ i t') :=
          (NatTrans.naturality_apply f₁ (SimplexCategory.δ i).op t').symm
        rw [e]
        exact h
      have h₁ := isInvertibleEdge_δ_one (f₁.app _ t')
        (hedge 2 ⟨0⟩ (Fin.last_pos').ne (Or.inl rfl) fun l => by
          fin_cases l
          · exact Or.inl rfl
          · exact Or.inl (Or.inl rfl))
        (hedge 0 ⟨1⟩ Fin.one_lt_last.ne (Or.inr rfl) fun l => by
          fin_cases l
          · exact hb
          · exact Or.inl rfl)
      have he : (hornMap ≫ f₁).app _ (hornInitialEdge m) = W.δ 1 (f₁.app _ t') := by
        refine Eq.trans (congrArg (f₁.app _) ?_)
          (NatTrans.naturality_apply f₁ (SimplexCategory.δ (1 : Fin 3)).op t')
        refine Subtype.ext (CategoryTheory.Functor.ext (fun l => ?_)
          fun _ _ _ => Subsingleton.elim _ _)
        fin_cases l <;> rfl
      obtain ⟨I⟩ : W.IsInvertibleEdge ((hornMap ≫ f₁).app _ (hornInitialEdge m)) := he ▸ h₁
      have : InnerFibration (Limits.terminal.from W) := inferInstance
      have : Quasicategory (⊤_ SSet.{u}) := by
        rw [quasicategory_iff_innerFibration, innerFibration_iff,
          Subsingleton.elim (Limits.terminal.from (⊤_ SSet.{u})) (𝟙 _)]
        exact innerFibrations.id_mem _
      obtain ⟨τ, hτ, -⟩ := JoyalHorn.exists_lift_horn_zero_of_isEquivalenceEdge
        (F := Limits.terminal.from W) (hornMap ≫ f₁) (Limits.terminal.from _)
        (Limits.terminal.hom_ext _ _) (hornInitialEdge m) rfl rfl ⟨I⟩
      exact ⟨τ, hτ⟩
    · obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling (Fin.pos_of_ne_zero h0)
        (lt_of_le_of_ne (Fin.le_last k) hk) (hornMap ≫ f₁)
      exact ⟨τ, hτ.symm⟩
  let S := chainsWith (Stage.ShortSet (j := lastVertex.{u} (m + 2))) fun _ _ h hB a ha => hB a (h ha)
  let B₂ := chainsWith (Stage.ProperLowOrShort O (j := lastVertex.{u} (m + 2)))
    (Stage.properLowOrShort_mono O)
  obtain ⟨f₂, hf₂, -⟩ := exists_glue
    (chainsWith (Stage.ProperOrLow O) (Stage.properOrLow_mono O)) S B₂ (fun d x hx => hx)
    f₁ (S.ι ≫ startsMap (m + 2) ≫ τ) fun d x hA hB => by
      have hmem := startsMap_mem_horn hk hA hB
      refine Eq.trans (congrArg (f₁.app d) ?_)
        (congrArg (fun φ => φ.app d ⟨_, hmem⟩) hτ).symm
      exact Subtype.ext (shortMap_startsMap x hB).symm
  obtain ⟨f₃, hf₃⟩ := (Stage.shortToggle O).exists_extension (Stage.properLowOrShort_mono O)
    (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) f₂
  refine ⟨Subcomplex.lift (B := chainsWith (fun _ : Set (Stage (lastVertex.{u} (m + 2))) => True)
    fun _ _ _ _ => trivial) (𝟙 _) (fun _ _ _ => trivial) ≫ f₃, ?_⟩
  ext d x
  have e₁ : f₃.app d ⟨x.1, trivial⟩ = f₂.app d ⟨x.1, Or.inl (Or.inl x.2)⟩ :=
    congrArg (fun φ => φ.app d ⟨x.1, Or.inl (Or.inl x.2)⟩) hf₃
  refine e₁.trans ((hf₂ d x.1 _ (Or.inl x.2)).trans ?_)
  exact congrArg (fun φ => φ.app d x) hf₁

end InfinityCat
