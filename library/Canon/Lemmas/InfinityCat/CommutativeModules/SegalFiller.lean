import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianInitialExtension
import Canon.Lemmas.InfinityCat.IntervalHomotopy
import Canon.Lemmas.InfinityCat.RelativeAdjoint.AdjunctionExtension
import Canon.Lemmas.InfinityCat.RelativeColimit
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.EquivalenceLifting

/-!
# Families of cones over edges whose associated functors are jointly an equivalence

Let `p : X ⟶ S` be a coCartesian fibration over a quasicategory and `φ i : s ⟶ t i` edges whose
associated functors give an equivalence from the fibre over `s` to the product of the fibres
over the `t i`.  A boundary in `X` with last vertex over `s`, with a horn of last index on it
for each `i` whose last edge is coCartesian over `φ i`, extends, over any given simplices of the
base, to a simplex with simplices on it for all `i`.  This is the lifting property of relative
products (Lurie, *Higher algebra*, Remark 2.1.2.10 and Example 2.1.2.18).

Boundary and horns are moved along coCartesian edges to the fibre over `s`, the horns on to the
fibres over the `t i`, where they are filled as their last edges are invertible; the equivalence
lifts the faces of the fillers to the fibre over `s` relative to the boundary, and everything is
pulled back.

## Main results

* `InfinityCat.IsEquivalence.exists_extension_rel`: lifting along an equivalence relative to a
  simplicial subset with all the vertices.
* `InfinityCat.exists_filler_of_isEquivalence_pi_lift`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

/-- Along an equivalence, a map on a simplicial subset with all the vertices and an extension of
its image extend to a map and a homotopy of its image to the given extension that is constant on
the subset. -/
theorem IsEquivalence.exists_extension_rel {X Y B : SSet.{u}} {E : X ⟶ Y} (h : IsEquivalence E)
    (A : B.Subcomplex) (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) (g : (A : SSet.{u}) ⟶ X)
    (τ : B ⟶ Y) (w : g ≫ E = A.ι ≫ τ) :
    ∃ (g' : B ⟶ X) (e' : B ⊗ Δ[1] ⟶ Y), A.ι ≫ g' = g ∧
      A.ι ▷ Δ[1] ≫ e' = fst _ _ ≫ A.ι ≫ τ ∧ ι₀ ≫ e' = g' ≫ E ∧ ι₁ ≫ e' = τ := by
  obtain ⟨hX, hY, -⟩ := id h
  let C : SSet.QCat.{u} := ⟨X, hX⟩
  let D : SSet.QCat.{u} := ⟨Y, hY⟩
  obtain ⟨G, η, ε, -, ⟨η₀, η₁, hη⟩, -, ⟨ε₀, ε₁, -⟩, htri, -⟩ :=
    exists_inverse_prisms (C := C) (D := D) (E := ObjectProperty.homMk E) h
  refine exists_arrow_extension_counit η ε η₀ η₁ ε₀ ε₁ htri A hA g τ (fst _ _ ≫ A.ι ≫ τ)
    ((ι₀_fst_assoc _ _).trans w.symm) (ι₁_fst_assoc _ _) fun n b _ _ => ?_
  let z : (A : SSet.{u}) _⦋0⦌ :=
    ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b, hA _⟩
  have hiso : ∀ {f₀ f₁ : (A : SSet.{u}) ⟶ X} (e : (A : SSet.{u}) ⊗ Δ[1] ⟶ X) (e₀ : ι₀ ≫ e = f₀)
      (e₁ : ι₁ ≫ e = f₁), X.IsInvertibleEdge (SSet.yonedaEquiv (lift (const z) (𝟙 Δ[1]) ≫ e)) →
        IsIso (Truncated.HomotopyCategory.homMk (MapEdge.component e e₀ e₁ z).toTruncated) :=
    fun e e₀ e₁ he => (SSet.isInvertibleEdge_iff_isIso_homMk _).1 he
  have h₁ := hiso (g ▷ Δ[1] ≫ η) (f₀ := g) (f₁ := g ≫ E ≫ G)
    (by rw [ι₀_comp_assoc]; exact (congrArg (g ≫ ·) η₀).trans (Category.comp_id _))
    (by rw [ι₁_comp_assoc]; exact congrArg (g ≫ ·) η₁)
    (by
      have := (isInvertibleEdge_iff_edge _).1 (hη (g.app _ z))
      rw [lift_whiskerRight_assoc, const_comp]
      exact this)
  have h₂ := hiso ((fst _ _ ≫ A.ι ≫ τ) ≫ G) (f₀ := g ≫ E ≫ G) (f₁ := A.ι ≫ τ ≫ G)
    (by simp [ι₀_fst_assoc, reassoc_of% w]) (by simp [ι₁_fst_assoc])
    (by
      rw [Category.assoc, Category.assoc, lift_fst_assoc, const_comp]
      exact Eq.mpr (congrArg X.IsInvertibleEdge (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => X.map r.op _)
        (Subsingleton.elim _ (SimplexCategory.σ 0)))) ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩)
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ h₂

namespace SegalFiller

variable {n : ℕ}

/-- The horn of last index. -/
abbrev lastHorn (n : ℕ) : (Δ[n + 2] : SSet.{u}).Subcomplex := Λ[n + 2, Fin.last (n + 2)]

/-- The face opposite to the last vertex. -/
abbrev lastFace (n : ℕ) : (Δ[n + 1] : SSet.{u}) ⟶ Δ[n + 2] := SSet.stdSimplex.δ (Fin.last (n + 2))

/-- The face has the same vertices. -/
theorem asOrderHom_lastFace {d : SimplexCategoryᵒᵖ} (z : (Δ[n + 1] : SSet.{u}).obj d)
    (l : Fin (d.unop.len + 1)) :
    SSet.stdSimplex.asOrderHom ((lastFace n).app d z) l = (SSet.stdSimplex.asOrderHom z l).castSucc :=
  Fin.succAbove_last_apply _

/-- A simplex of the boundary of the face lies in the horn. -/
theorem lastFace_mem_lastHorn {d : SimplexCategoryᵒᵖ} {z : (Δ[n + 1] : SSet.{u}).obj d}
    (hz : z ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj d) :
    (lastFace n).app d z ∈ (lastHorn n).obj d := by
  obtain ⟨l, hl⟩ := (mem_boundary_iff_notMem_range _).1 hz
  intro h
  rcases h.ge (Set.mem_univ l.castSucc) with ⟨k, hk⟩ | hk
  · exact hl ⟨k, Fin.castSucc_injective _ ((asOrderHom_lastFace z k).symm.trans hk)⟩
  · exact (Fin.castSucc_lt_last l).ne hk

/-- The boundary of the face, in the horn. -/
def faceToHorn (n : ℕ) : (∂Δ[n + 1] : SSet.{u}) ⟶ (lastHorn n : SSet.{u}) :=
  Subcomplex.lift (∂Δ[n + 1].ι ≫ lastFace n) (by
    rintro d _ ⟨z, rfl⟩
    exact lastFace_mem_lastHorn z.2)

/-- The face is injective. -/
theorem lastFace_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((lastFace.{u} n).app d) := fun z z' h =>
  SSet.stdSimplex.ext _ _ fun l => Fin.castSucc_injective _ ((asOrderHom_lastFace z l).symm.trans
    ((congrArg (fun q => SSet.stdSimplex.asOrderHom q l) h).trans (asOrderHom_lastFace z' l)))

instance mono_lastFace : Mono (lastFace.{u} n) :=
  (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2 (lastFace_injective d)

instance mono_faceToHorn : Mono (faceToHorn.{u} n) :=
  mono_of_mono_fac (Subcomplex.lift_ι _ _ : faceToHorn.{u} n ≫ (lastHorn n).ι = _)

/-- The edge of the horn between the two last vertices. -/
def lastEdge (n : ℕ) : (lastHorn.{u} n : SSet.{u}) _⦋1⦌ :=
  ⟨SSet.stdSimplex.edge (n + 2) (Fin.last (n + 1)).castSucc (Fin.last (n + 2)) (Fin.le_last _), by
    intro h
    rcases h.ge (Set.mem_univ (0 : Fin (n + 3))) with ⟨k, hk⟩ | hk
    · fin_cases k <;> exact absurd (congrArg Fin.val hk) (Nat.succ_ne_zero _)
    · exact absurd (congrArg Fin.val hk) (by simp)⟩

/-- A simplex of the boundary lies in the horn or on the face opposite to the last vertex. -/
theorem mem_lastHorn_or_exists {d : SimplexCategoryᵒᵖ} {z : (Δ[n + 2] : SSet.{u}).obj d}
    (hz : z ∈ (∂Δ[n + 2] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj d) :
    z ∈ (lastHorn n).obj d ∨ ∃ y, (lastFace n).app d y = z := by
  obtain ⟨l, hl⟩ := (mem_boundary_iff_notMem_range _).1 hz
  by_cases h : l = Fin.last (n + 2)
  · subst h
    refine Or.inr ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun k => Fin.castPred (SSet.stdSimplex.asOrderHom z k) (fun e => hl ⟨k, e⟩), fun a b hab => ?_⟩),
      SSet.stdSimplex.ext _ _ fun k => ?_⟩
    · exact Fin.castPred_le_castPred_iff.2 ((SSet.stdSimplex.asOrderHom z).monotone hab)
    · exact (asOrderHom_lastFace _ k).trans (Fin.castSucc_castPred _ fun e => hl ⟨k, e⟩)
  · refine Or.inl fun hu => ?_
    rcases hu.ge (Set.mem_univ l) with h' | h'
    exacts [hl h', h h']

/-- The horn lies in the boundary. -/
theorem lastHorn_le_boundary {d : SimplexCategoryᵒᵖ} {z : (Δ[n + 2] : SSet.{u}).obj d}
    (hz : z ∈ (lastHorn n).obj d) : z ∈ (∂Δ[n + 2] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj d := by
  obtain ⟨l, hl⟩ := (Set.ne_univ_iff_exists_notMem _).1 hz
  exact (mem_boundary_iff_notMem_range _).2 ⟨l, fun h => hl (Or.inl h)⟩

variable {X Z : SSet.{u}}

/-- Maps on the horn and on the face that agree on the boundary of the face glue, also in
families. -/
theorem exists_glue (l : Z ⊗ (lastHorn n : SSet.{u}) ⟶ X) (L : Z ⊗ Δ[n + 1] ⟶ X)
    (h : Z ◁ faceToHorn n ≫ l = Z ◁ ∂Δ[n + 1].ι ≫ L) :
    ∃ g : Z ⊗ (∂Δ[n + 2] : SSet.{u}) ⟶ X,
      (∀ d r (y : (lastHorn n : SSet.{u}).obj d) hy, g.app d (r, ⟨y.1, hy⟩) = l.app d (r, y)) ∧
        ∀ d r y hy, g.app d (r, ⟨(lastFace n).app d y, hy⟩) = L.app d (r, y) := by
  have : Mono (Z ◁ (lastHorn n).ι) := (NatTrans.mono_iff_mono_app _).2 fun _ =>
    (mono_iff_injective _).2 fun a b e => Prod.ext (congrArg (·.1) e :)
      (Subtype.ext (congrArg (·.2) e :))
  have : Mono (Z ◁ lastFace n) := (NatTrans.mono_iff_mono_app _).2 fun d =>
    (mono_iff_injective _).2 fun a b e => Prod.ext (congrArg (·.1) e :)
      (lastFace_injective d (congrArg (·.2) e :))
  obtain ⟨w, hw₁, hw₂⟩ := exists_map_on_union (Z ◁ (lastHorn n).ι) (Z ◁ lastFace n) l L (by
    rintro d ⟨r, y⟩ ⟨r', y'⟩ e
    obtain rfl : r = r' := (congrArg Prod.fst e :)
    have e' : y.1 = (lastFace n).app d y' := (congrArg Prod.snd e :)
    have hy' : y' ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj d := by
      by_contra hb
      have hy := y.2
      rw [e'] at hy
      apply hy
      refine Set.eq_univ_of_forall fun k => ?_
      by_cases hk : k = Fin.last (n + 2)
      · exact Or.inr hk
      · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hk
        obtain ⟨a, ha⟩ : j ∈ Set.range (SSet.stdSimplex.asOrderHom y') := by
          by_contra hj
          exact hb ((mem_boundary_iff_notMem_range _).2 ⟨j, hj⟩)
        exact Or.inl ⟨a, (asOrderHom_lastFace y' a).trans (congrArg Fin.castSucc ha)⟩
    have e'' : (faceToHorn n).app d ⟨y', hy'⟩ = y := Subtype.ext e'.symm
    rw [← e'']
    exact congrArg (fun φ => φ.app d (r, (⟨y', hy'⟩ : (∂Δ[n + 1] : SSet.{u}).obj d))) h)
  let g : Z ⊗ (∂Δ[n + 2] : SSet.{u}) ⟶ X := Subcomplex.lift (Z ◁ ∂Δ[n + 2].ι) (by
    rintro d _ ⟨⟨r, y⟩, rfl⟩
    rcases mem_lastHorn_or_exists y.2 with hy | ⟨y', hy'⟩
    · exact Or.inl ⟨(r, ⟨y.1, hy⟩), rfl⟩
    · exact Or.inr ⟨(r, y'), Prod.ext rfl hy'⟩) ≫ w
  exact ⟨g, fun d r y hy => hw₁ d (r, y) _, fun d r y hy => hw₂ d (r, y) _⟩

variable {S : SSet.{u}} {p : X ⟶ S}

/-- A homotopy on the horn and on the face is pulled back from a filler at its end, if its
component at the last vertex is invertible. -/
theorem exists_pullback [InnerFibration p] [Quasicategory S]
    (R : Δ[1] ⊗ Δ[n + 2] ⟶ S) (l : Δ[1] ⊗ (lastHorn n : SSet.{u}) ⟶ X)
    (L : Δ[1] ⊗ Δ[n + 1] ⟶ X) (h : Δ[1] ◁ faceToHorn n ≫ l = Δ[1] ◁ ∂Δ[n + 1].ι ≫ L)
    (hl : l ≫ p = Δ[1] ◁ (lastHorn n).ι ≫ R) (hL : L ≫ p = Δ[1] ◁ lastFace n ≫ R)
    (θ : Δ[n + 2] ⟶ X) (hθl : (lastHorn n).ι ≫ θ = atEnd 1 l)
    (hθL : lastFace n ≫ θ = atEnd 1 L) (hθp : θ ≫ p = atEnd 1 R)
    (hlast : Nonempty (Edge.mk' (component l
      ((lastHorn n : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (lastEdge n)))).InvStruct) :
    ∃ θ₀ : Δ[n + 2] ⟶ X, (lastHorn n).ι ≫ θ₀ = atEnd 0 l ∧ lastFace n ≫ θ₀ = atEnd 0 L ∧
      θ₀ ≫ p = atEnd 0 R := by
  obtain ⟨g, hg₁, hg₂⟩ := exists_glue l L h
  obtain ⟨W, hW, -, hWp⟩ := exists_lift_homotopy_one (p := p) ∂Δ[n + 2]
    (fun b => by simp [boundary_obj_eq_univ]) g θ R
    (by
      ext d ⟨z, hz⟩
      rcases mem_lastHorn_or_exists hz with hz' | ⟨y, rfl⟩
      · exact (hg₁ d _ ⟨z, hz'⟩ hz).trans
          (congrArg (fun φ => φ.app d (⟨z, hz'⟩ : (lastHorn n : SSet.{u}).obj d)) hθl).symm
      · exact (hg₂ d _ y hz).trans (congrArg (fun φ => φ.app d y) hθL).symm)
    (by
      ext d ⟨r, ⟨z, hz⟩⟩
      rcases mem_lastHorn_or_exists hz with hz' | ⟨y, rfl⟩
      · exact (congrArg (p.app d) (hg₁ d r ⟨z, hz'⟩ hz)).trans
          (congrArg (fun φ => φ.app d (r, (⟨z, hz'⟩ : (lastHorn n : SSet.{u}).obj d))) hl)
      · exact (congrArg (p.app d) (hg₂ d r y hz)).trans
          (congrArg (fun φ => φ.app d (r, y)) hL))
    hθp
    (fun m b _ hb => by
      obtain ⟨I⟩ := hlast
      refine ⟨I.ofEq ?_⟩
      have hsurj : ∀ i, ∃ k, SSet.stdSimplex.asOrderHom b k = i := fun i => by
        by_contra hi
        exact hb ((mem_boundary_iff_notMem_range _).2 ⟨i, hi⟩)
      obtain ⟨k, hk⟩ := hsurj (Fin.last (n + 2))
      have hlst : SSet.stdSimplex.asOrderHom b (Fin.last (m + 1)) = Fin.last (n + 2) :=
        le_antisymm (Fin.le_last _) (hk ▸ (SSet.stdSimplex.asOrderHom b).monotone (Fin.le_last k))
      let v₁ := (lastHorn n : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (lastEdge n)
      have hv : v₁.1 = (Δ[n + 2] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b :=
        SSet.stdSimplex.ext _ _ fun _ => hlst.symm
      refine congrArg SSet.yonedaEquiv ?_
      ext d r
      refine (hg₁ d r ((const v₁ : (Δ[1] : SSet.{u}) ⟶ (lastHorn n : SSet.{u})).app d r)
        (lastHorn_le_boundary ((const v₁ : (Δ[1] : SSet.{u}) ⟶
          (lastHorn n : SSet.{u})).app d r).2)).symm.trans ?_
      exact congrArg (fun z => g.app d (r, z))
        (Subtype.ext (congrArg ((Δ[n + 2] : SSet.{u}).map _) hv)))
  refine ⟨atEnd 0 W, ?_, ?_, by rw [Category.assoc, hWp]⟩
  · ext d y
    exact (congrArg (fun φ : Δ[1] ⊗ (∂Δ[n + 2] : SSet.{u}) ⟶ X => φ.app d (endSimplex d 0,
      (⟨y.1, lastHorn_le_boundary y.2⟩ : (∂Δ[n + 2] : SSet.{u}).obj d))) hW).trans (hg₁ d _ y _)
  · ext d y
    have hy : (lastFace n).app d y ∈ (∂Δ[n + 2] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj d :=
      (mem_boundary_iff_notMem_range _).2 ⟨Fin.last _, fun ⟨k, hk⟩ =>
        (Fin.castSucc_lt_last _).ne ((asOrderHom_lastFace y k).symm.trans hk)⟩
    exact (congrArg (fun φ : Δ[1] ⊗ (∂Δ[n + 2] : SSet.{u}) ⟶ X => φ.app d (endSimplex d 0,
      (⟨_, hy⟩ : (∂Δ[n + 2] : SSet.{u}).obj d))) hW).trans (hg₂ d _ y hy)

/-- The contraction of the simplex onto its edge between the last two vertices. -/
def contractToEdge (n : ℕ) : (Δ[1] ⊗ Δ[n + 2] : SSet.{u}) ⟶ Δ[n + 2] :=
  mapOfPair ⟨fun x => if x.1 = 0 then x.2 else max x.2 (Fin.last (n + 1)).castSucc, fun x y h => by
    dsimp only
    split_ifs with hx hy hy
    · exact h.2
    · exact h.2.trans (le_max_left _ _)
    · exact absurd (le_antisymm (h.1.trans hy.le) (Fin.zero_le _)) hx
    · exact max_le_max h.2 le_rfl⟩

/-- The last vertex goes to the end of an edge, the others to its start. -/
def toEdge (n : ℕ) : (Δ[n + 2] : SSet.{u}) ⟶ Δ[1] :=
  SSet.stdSimplex.map (SimplexCategory.Hom.mk
    ⟨fun k => if k = Fin.last (n + 2) then 1 else 0, fun a b h => by
      dsimp only
      split_ifs with ha hb
      · exact le_rfl
      · exact absurd (le_antisymm (Fin.le_last _) (ha ▸ h)) hb
      · exact Fin.zero_le _
      · exact le_rfl⟩)

/-- The contraction of the last coordinate to the end of the edge. -/
def contractToEnd (n : ℕ) : (Δ[1] ⊗ Δ[n + 2] : SSet.{u}) ⟶ Δ[1] :=
  mapOfPair ⟨fun x => if x.2 = Fin.last (n + 2) then 1 else x.1, fun x y h => by
    dsimp only
    split_ifs with hx hy
    · exact le_rfl
    · exact absurd (le_antisymm (Fin.le_last _) (hx ▸ h.2)) hy
    · exact Fin.le_last _
    · exact h.1⟩

/-- The components of a homotopy lie over those of the homotopy below. -/
theorem app_component {K : SSet.{u}} {l : Δ[1] ⊗ K ⟶ X} {R : Δ[1] ⊗ K ⟶ S} (h : l ≫ p = R)
    (k : K _⦋0⦌) : p.app _ (component l k) = component R k := by
  rw [component, ← SSet.yonedaEquiv_comp, Category.assoc, h]

/-- The end of a homotopy with coCartesian components keeps coCartesian edges. -/
theorem isCoCartesianEdge_atEnd_one [Quasicategory S] (hp : InnerFibration p) {K : SSet.{u}}
    (l : Δ[1] ⊗ K ⟶ X) (hl : ∀ k, IsCoCartesianEdge p (component l k)) (e : K _⦋1⦌)
    (he : IsCoCartesianEdge p ((atEnd 0 l).app _ e)) :
    IsCoCartesianEdge p ((atEnd 1 l).app _ e) :=
  isCoCartesianEdge_app_end hp (lift (snd _ _) (fst _ _) ≫ l) e he fun k => by
    rw [← Category.assoc, comp_lift, lift_snd, lift_fst]
    exact hl k

/-- The ends of a homotopy lie over those of the homotopy below. -/
theorem atEnd_comp_of_comp_eq {K K' : SSet.{u}} {l : Δ[1] ⊗ K ⟶ X} {f : K ⟶ K'}
    {R : Δ[1] ⊗ K' ⟶ S} (h : l ≫ p = Δ[1] ◁ f ≫ R) (ε : Fin 2) :
    atEnd ε l ≫ p = f ≫ atEnd ε R := by
  rw [Category.assoc, h]
  exact atEnd_whiskerLeft ε f R

/-- The component of a restricted homotopy. -/
theorem component_whiskerLeft {K K' : SSet.{u}} (φ : Δ[1] ⊗ K' ⟶ X) (f : K ⟶ K') (k : K _⦋0⦌) :
    component (Δ[1] ◁ f ≫ φ) k = component φ (f.app _ k) := by
  refine congrArg SSet.yonedaEquiv ?_
  rw [lift_whiskerLeft_assoc, const_comp]

/-- An edge that is degenerate has an inverse. -/
theorem nonempty_invStruct_component_snd {K : SSet.{u}} (f : K ⟶ X) (k : K _⦋0⦌) :
    Nonempty (Edge.mk' (component (snd Δ[1] K ≫ f) k)).InvStruct := by
  rw [component_snd]
  exact ⟨(Edge.InvStruct.invStructId (f.app _ k)).ofEq rfl⟩

end SegalFiller

open SegalFiller

/-- **Families of cones over edges whose associated functors are jointly an equivalence fill.**
Over a coCartesian fibration, a boundary with last vertex over `s` and horns of last index on
it, whose last edges are coCartesian over edges `φ i : s ⟶ t i` with this property, extend to
simplices over given simplices of the base. -/
theorem exists_filler_of_isEquivalence_pi_lift {X S : SSet.{u}} {p : X ⟶ S} [Quasicategory S]
    (hp : IsCoCartesianFibration p) {I : Type u} {s : S _⦋0⦌} {t : I → S _⦋0⦌}
    (φ : ∀ i, Edge s (t i)) (G : ∀ i, (fibre p s : SSet.{u}) ⟶ fibre p (t i))
    (hG : ∀ i, IsAssociatedFunctor p (φ i) (G i)) (hE : IsEquivalence (Pi.lift G)) {n : ℕ}
    (a : (∂Δ[n + 1] : SSet.{u}) ⟶ X) (v : Δ[n + 1] ⟶ S)
    (Ψ : I → ((lastHorn.{u} n : SSet.{u}) ⟶ X)) (T : I → ((Δ[n + 2] : SSet.{u}) ⟶ S))
    (ha : a ≫ p = ∂Δ[n + 1].ι ≫ v) (hΨ : ∀ i, Ψ i ≫ p = (lastHorn n).ι ≫ T i)
    (hT : ∀ i, lastFace n ≫ T i = v) (haΨ : ∀ i, faceToHorn n ≫ Ψ i = a)
    (hlast : ∀ i, IsCoCartesianEdge p ((Ψ i).app _ (lastEdge n)))
    (hφ : ∀ i, (T i).app _ (lastEdge n).1 = (φ i).edge)
    (hs : v.app _ (SSet.stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) = s) :
    ∃ (σ : Δ[n + 1] ⟶ X) (Θ : I → (Δ[n + 2] ⟶ X)), ∂Δ[n + 1].ι ≫ σ = a ∧ σ ≫ p = v ∧
      ∀ i, (lastHorn n).ι ≫ Θ i = Ψ i ∧ lastFace n ≫ Θ i = σ ∧ Θ i ≫ p = T i := by
  have := hp.1
  let vlast : (lastHorn n : SSet.{u}) _⦋0⦌ :=
    (lastHorn n : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (lastEdge n)
  have hconst : ∀ (i : I) (d : SimplexCategoryᵒᵖ), (T i).app d
      ((const vlast.1 : (Δ[1] : SSet.{u}) ⟶ Δ[n + 2]).app d (endSimplex d 0)) =
        S.map (SimplexCategory.const d.unop ⦋0⦌ 0).op (t i) := fun i d => by
    refine (NatTrans.naturality_apply (T i) _ vlast.1).trans
      (congrArg (S.map (SimplexCategory.const d.unop ⦋0⦌ 0).op) ?_)
    rw [← (φ i).tgt_eq, ← hφ i, ← δ_naturality_apply]
    exact congrArg ((T i).app _) (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
  -- first to the fibre over `s`
  let R₁ : Δ[1] ⊗ Δ[n + 1] ⟶ S := contractToLast (n + 1) ≫ v
  have hR₁₀ : atEnd 0 R₁ = v := by
    ext d y
    exact congrArg (v.app d) (contractToLast_app_zero (n + 1) d y)
  have hR₁₁ : atEnd 1 R₁ = const s := by
    ext d y
    refine (congrArg (v.app d) (contractToLast_app_one (n + 1) d y)).trans ?_
    exact (NatTrans.naturality_apply v _ _).trans
      (congrArg (S.map (SimplexCategory.const d.unop ⦋0⦌ 0).op) hs)
  obtain ⟨L₁, hL₁p, hL₁₀, hL₁c⟩ := hp.exists_transport_homotopy a (Δ[1] ◁ ∂Δ[n + 1].ι ≫ R₁)
    (by rw [lift_whiskerLeft_assoc, Category.id_comp, ha, ← hR₁₀]
        ext d y; rfl)
  let a₁ : (∂Δ[n + 1] : SSet.{u}) ⟶ (fibre p s : SSet.{u}) :=
    Subcomplex.lift (atEnd 1 L₁) (range_le_fibre p s _
      ((atEnd_comp_of_comp_eq hL₁p 1).trans ((congrArg (_ ≫ ·) hR₁₁).trans (comp_const _ _))))
  let R₁' : I → (Δ[1] ⊗ Δ[n + 2] ⟶ S) := fun i => contractToEdge n ≫ T i
  have hR₁' : ∀ i, Δ[1] ◁ lastFace n ≫ R₁' i = R₁ := fun i => by
    ext d ⟨r, y⟩
    refine Eq.trans (congrArg ((T i).app d) ?_)
      (congrArg (fun ψ => ψ.app d ((contractToLast (n + 1)).app d (r, y))) (hT i))
    refine SSet.stdSimplex.ext _ _ fun l => Eq.trans ?_ (asOrderHom_lastFace _ l).symm
    change (if SSet.stdSimplex.asOrderHom r l = 0 then _ else max _ _) =
      Fin.castSucc (if SSet.stdSimplex.asOrderHom r l = 0 then SSet.stdSimplex.asOrderHom y l else Fin.last _)
    split_ifs
    · exact asOrderHom_lastFace y l
    · refine max_eq_right ((asOrderHom_lastFace y l).trans_le ?_)
      exact Fin.castSucc_le_castSucc_iff.2 (Fin.le_last _)
  have hR₁'₀ : ∀ i, atEnd 0 (R₁' i) = T i := fun i => by
    ext d y
    exact congrArg ((T i).app d) (SSet.stdSimplex.ext _ _ fun l => rfl)
  have hR₁'₁ : ∀ i, atEnd 1 (R₁' i) = toEdge n ≫ SSet.yonedaEquiv.symm (φ i).edge := fun i => by
    rw [show SSet.yonedaEquiv.symm (φ i).edge =
      SSet.yonedaEquiv.symm (lastEdge n).1 ≫ T i from by rw [yonedaEquiv_symm_comp, hφ i]]
    ext d y
    refine congrArg ((T i).app d) (SSet.stdSimplex.ext _ _ fun l => ?_)
    change max (SSet.stdSimplex.asOrderHom y l) (Fin.last (n + 1)).castSucc =
      SSet.stdSimplex.asOrderHom (lastEdge.{u} n).1
        (if SSet.stdSimplex.asOrderHom y l = Fin.last (n + 2) then 1 else 0)
    split_ifs with hl
    · rw [hl]
      exact max_eq_left (Fin.le_last _)
    · exact max_eq_right (Nat.lt_succ_iff.1 (Fin.val_lt_last hl) :)
  have hpush₁ : ∀ i, ∃ l : Δ[1] ⊗ (lastHorn n : SSet.{u}) ⟶ X,
      l ≫ p = Δ[1] ◁ (lastHorn n).ι ≫ R₁' i ∧ Δ[1] ◁ faceToHorn n ≫ l = L₁ ∧
        atEnd 0 l = Ψ i ∧ ∀ k, IsCoCartesianEdge p (component l k) := fun i =>
    hp.exists_transport_of_mono (faceToHorn n) (Ψ i) (Δ[1] ◁ (lastHorn n).ι ≫ R₁' i) L₁
      (by rw [lift_whiskerLeft_assoc, Category.id_comp, hΨ i, ← hR₁'₀ i]
          ext d y; rfl)
      (by rw [hL₁p, ← hR₁' i]
          ext d y; rfl)
      (hL₁₀.trans (haΨ i).symm) hL₁c
  choose l₁ hl₁p hl₁j hl₁₀ hl₁c using hpush₁
  -- on to the fibres over the `t i`
  choose H hH hH₀ hH₁ using hG
  let swap : ∀ T : SSet.{u}, Δ[1] ⊗ T ⟶ T ⊗ Δ[1] := fun T => lift (snd _ _) (fst _ _)
  let cyl : ∀ (i : I) {K : SSet.{u}}, (K ⟶ (fibre p s : SSet.{u})) → (Δ[1] ⊗ K ⟶ X) :=
    fun i {K} b => Δ[1] ◁ b ≫ swap _ ≫ H i
  have hcyl : ∀ (i : I) {K : SSet.{u}} (b : K ⟶ (fibre p s : SSet.{u})),
      cyl i b ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm (φ i).edge ∧
        atEnd 0 (cyl i b) = b ≫ (fibre p s).ι ∧
        atEnd 1 (cyl i b) = b ≫ G i ≫ (fibre p (t i)).ι ∧
        ∀ k, IsCoCartesianEdge p (component (cyl i b) k) := fun i {K} b => by
    refine ⟨?_, ?_, ?_, fun k => ?_⟩
    · ext d ⟨r, y⟩
      exact congrArg (fun ψ => ψ.app d (b.app d y, r)) (hH i).1
    · rw [← hH₀ i]; rfl
    · rw [← hH₁ i]; rfl
    · refine cast (congrArg (IsCoCartesianEdge p) ?_) ((hH i).2 (b.app _ k))
      refine congrArg SSet.yonedaEquiv ?_
      ext d r
      exact congrArg (fun z => (H i).app d (z, r)) (NatTrans.naturality_apply b _ k).symm
  let R₂ : I → (Δ[1] ⊗ Δ[n + 2] ⟶ S) := fun i =>
    contractToEnd n ≫ SSet.yonedaEquiv.symm (φ i).edge
  have hR₂face : ∀ i, Δ[1] ◁ lastFace n ≫ R₂ i = fst _ _ ≫ SSet.yonedaEquiv.symm (φ i).edge :=
    fun i => by
      ext d ⟨r, y⟩
      refine congrArg ((SSet.yonedaEquiv.symm (φ i).edge).app d)
        (SSet.stdSimplex.ext _ _ fun l => if_neg fun h => ?_)
      exact (Fin.castSucc_lt_last _).ne ((asOrderHom_lastFace y l).symm.trans h)
  have hR₂₀ : ∀ i, atEnd 0 (R₂ i) = toEdge n ≫ SSet.yonedaEquiv.symm (φ i).edge := fun i => by
    ext d y
    refine congrArg ((SSet.yonedaEquiv.symm (φ i).edge).app d) (SSet.stdSimplex.ext _ _ fun l => ?_)
    rfl
  have hR₂₁ : ∀ i, atEnd 1 (R₂ i) = const (t i) := fun i => by
    ext d y
    refine Eq.trans ?_ (hconst i d)
    dsimp only [R₂]
    rw [show SSet.yonedaEquiv.symm (φ i).edge =
      SSet.yonedaEquiv.symm (lastEdge n).1 ≫ T i from by rw [yonedaEquiv_symm_comp, hφ i]]
    refine congrArg ((T i).app d) (SSet.stdSimplex.ext _ _ fun l => ?_)
    change SSet.stdSimplex.asOrderHom (lastEdge.{u} n).1
      (if SSet.stdSimplex.asOrderHom y l = Fin.last (n + 2) then 1 else 1) = _
    simp only [ite_self]
    rfl
  have hR₁vlast : ∀ i, component (R₁' i) vlast.1 = S.σ 0 (t i) := fun i => by
    refine Eq.trans ?_ ((hconst i (op ⦋1⦌)).trans
      (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => S.map r.op (t i)) (Subsingleton.elim _ _)))
    refine congrArg ((T i).app _) (SSet.stdSimplex.ext _ _ fun l => ?_)
    change (if _ then Fin.last (n + 2) else max (Fin.last (n + 2)) _) = Fin.last (n + 2)
    split_ifs
    · rfl
    · exact max_eq_left (Fin.le_last _)
  have hR₂vlast : ∀ i, component (R₂ i) vlast.1 = S.σ 0 (t i) := fun i => by
    refine Eq.trans ?_ ((hconst i (op ⦋1⦌)).trans
      (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => S.map r.op (t i)) (Subsingleton.elim _ _)))
    rw [component, show R₂ i = contractToEnd n ≫ SSet.yonedaEquiv.symm (lastEdge n).1 ≫ T i from
      by rw [yonedaEquiv_symm_comp, hφ i]]
    refine congrArg ((T i).app _) (SSet.stdSimplex.ext _ _ fun l => ?_)
    change SSet.stdSimplex.asOrderHom (lastEdge.{u} n).1
      (if Fin.last (n + 2) = Fin.last (n + 2) then 1 else _) = Fin.last (n + 2)
    rw [if_pos rfl]
    rfl
  have hpush₂ : ∀ i, ∃ l : Δ[1] ⊗ (lastHorn n : SSet.{u}) ⟶ X,
      l ≫ p = Δ[1] ◁ (lastHorn n).ι ≫ R₂ i ∧ Δ[1] ◁ faceToHorn n ≫ l = cyl i a₁ ∧
        atEnd 0 l = atEnd 1 (l₁ i) ∧ ∀ k, IsCoCartesianEdge p (component l k) := fun i =>
    hp.exists_transport_of_mono (faceToHorn n) (atEnd 1 (l₁ i))
      (Δ[1] ◁ (lastHorn n).ι ≫ R₂ i) (cyl i a₁)
      ((atEnd_whiskerLeft 0 _ _).trans ((congrArg (_ ≫ ·) ((hR₂₀ i).trans (hR₁'₁ i).symm)).trans
        (atEnd_comp_of_comp_eq (hl₁p i) 1).symm))
      (by rw [(hcyl i a₁).1, ← MonoidalCategory.whiskerLeft_comp_assoc,
            show faceToHorn n ≫ (lastHorn n).ι = ∂Δ[n + 1].ι ≫ lastFace n from rfl,
            MonoidalCategory.whiskerLeft_comp_assoc, hR₂face i, whiskerLeft_fst_assoc])
      (by
        refine ((hcyl i a₁).2.1).trans ?_
        rw [← atEnd_whiskerLeft, hl₁j i]
        exact Subcomplex.lift_ι _ _)
      (hcyl i a₁).2.2.2
  choose l₂ hl₂p hl₂j hl₂₀ hl₂c using hpush₂
  have hl₂₁p : ∀ i, atEnd 1 (l₂ i) ≫ p = (lastHorn n).ι ≫ const (t i) := fun i =>
    (atEnd_comp_of_comp_eq (hl₂p i) 1).trans (congrArg (_ ≫ ·) (hR₂₁ i))
  have hfill : ∀ i, ∃ τ : Δ[n + 2] ⟶ X,
      (lastHorn n).ι ≫ τ = atEnd 1 (l₂ i) ∧ τ ≫ p = const (t i) := fun i => by
    refine JoyalHorn.exists_lift_horn_last_of_isEquivalenceEdge _ _ (hl₂₁p i) (lastEdge n)
      rfl rfl ?_
    refine (IsCoCartesianEdge.invStruct_of_degenerate (p := p) (s := t i) ?_ ?_)
    · refine isCoCartesianEdge_atEnd_one hp.1 (l₂ i) (hl₂c i) _ ?_
      rw [hl₂₀ i]
      refine isCoCartesianEdge_atEnd_one hp.1 (l₁ i) (hl₁c i) _ ?_
      rw [hl₁₀ i]
      exact hlast i
    · exact ((congrArg (fun ψ => ψ.app (op ⦋1⦌) (lastEdge n)) (hl₂₁p i)).trans
        (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => S.map r.op (t i)) (Subsingleton.elim _ _)) :)
  choose τ hτh hτp using hfill
  let b : ∀ i, Δ[n + 1] ⟶ (fibre p (t i) : SSet.{u}) := fun i =>
    Subcomplex.lift (lastFace n ≫ τ i) (range_le_fibre p _ _ (by
      rw [Category.assoc, hτp i, comp_const]))
  have hab : ∀ i, a₁ ≫ G i ≫ (fibre p (t i)).ι = faceToHorn n ≫ atEnd 1 (l₂ i) := fun i => by
    rw [← atEnd_whiskerLeft, hl₂j i]
    exact ((hcyl i a₁).2.2.1).symm
  obtain ⟨ā, e, hā, he, he₀, he₁⟩ := hE.exists_extension_rel ∂Δ[n + 1]
    (fun y => by simp [boundary_obj_eq_univ]) a₁ (Pi.lift b) (Pi.hom_ext _ _ fun i => by
      rw [← cancel_mono (fibre p (t i)).ι, Category.assoc, Category.assoc, Category.assoc,
        Category.assoc, Pi.lift_π_assoc, Pi.lift_π_assoc, hab i, ← hτh i]
      rfl)
  let h : ∀ i, Δ[1] ⊗ Δ[n + 1] ⟶ X := fun i => swap _ ≫ e ≫ Pi.π _ i ≫ (fibre p (t i)).ι
  have hback : ∀ i, ∃ θ : Δ[n + 2] ⟶ X, (lastHorn n).ι ≫ θ = atEnd 1 (l₁ i) ∧
      lastFace n ≫ θ = ā ≫ (fibre p s).ι ∧ θ ≫ p = atEnd 1 (R₁' i) := fun i => by
    obtain ⟨θ, hθh, hθf, hθp⟩ := exists_pullback (p := p) (const (t i))
      (snd _ _ ≫ atEnd 1 (l₂ i)) (h i)
      (by
        ext d ⟨r, y⟩
        refine Eq.trans ?_ (congrArg (fun ψ => ((fibre p (t i)).ι.app d)
          ((Pi.π (fun j => (fibre p (t j) : SSet.{u})) i).app d (ψ.app d (y, r)))) he).symm
        refine (congrArg (fun ψ => ψ.app d y) (hab i)).symm.trans ?_
        refine congrArg (fun ψ => ψ.app d y)
          ((?_ : a₁ ≫ G i = ∂Δ[n + 1].ι ≫ Pi.lift b ≫ Pi.π _ i) =≫ (fibre p (t i)).ι)
        rw [Pi.lift_π, ← cancel_mono (fibre p (t i)).ι, Category.assoc, hab i, ← hτh i]
        rfl)
      (by rw [Category.assoc, hl₂₁p i, comp_const, comp_const, comp_const])
      (by simp only [h, Category.assoc, fibre_ι_comp, comp_const])
      (τ i) ((hτh i).trans (atEnd_snd 1 _).symm)
      (by
        change _ = ι₁ ≫ e ≫ Pi.π _ i ≫ (fibre p (t i)).ι
        rw [reassoc_of% he₁, Pi.lift_π_assoc]
        exact (Subcomplex.lift_ι _ _).symm)
      ((hτp i).trans (comp_const _ _).symm)
      (nonempty_invStruct_component_snd _ _)
    refine (exists_pullback (p := p) (R₂ i) (l₂ i) (cyl i ā)
      (by rw [hl₂j i, ← hā]; rfl) (hl₂p i) (by rw [(hcyl i ā).1, hR₂face i]) θ
      (hθh.trans (atEnd_snd 0 _))
      (by
        rw [hθf, (hcyl i ā).2.2.1]
        change ι₀ ≫ e ≫ Pi.π _ i ≫ (fibre p (t i)).ι = _
        rw [reassoc_of% he₀, Pi.lift_π_assoc])
      (hθp.trans ((comp_const _ _).trans (hR₂₁ i).symm)) ?_).imp fun θ' h' =>
        ⟨h'.1.trans (hl₂₀ i), h'.2.1.trans (hcyl i ā).2.1,
          h'.2.2.trans ((hR₂₀ i).trans (hR₁'₁ i).symm)⟩
    exact IsCoCartesianEdge.invStruct_of_degenerate (hl₂c i vlast)
      ((app_component (hl₂p i) vlast).trans
        ((component_whiskerLeft (R₂ i) (lastHorn n).ι vlast).trans (hR₂vlast i)))
  choose Θ₁ hΘ₁h hΘ₁f hΘ₁p using hback
  obtain ⟨W, hW, hW₁, hWp⟩ := exists_lift_homotopy_one (p := p) ∂Δ[n + 1]
    (fun y => by simp [boundary_obj_eq_univ]) L₁ (ā ≫ (fibre p s).ι) R₁
    (by rw [reassoc_of% hā]; exact (Subcomplex.lift_ι _ _).symm) hL₁p
    (by rw [Category.assoc, fibre_ι_comp, comp_const]; exact hR₁₁.symm)
    (fun m b _ hb => by
      refine IsCoCartesianEdge.invStruct_of_degenerate (hL₁c _) (s := s) ?_
      refine (app_component hL₁p _).trans ?_
      have hsurj : ∀ i, ∃ k, SSet.stdSimplex.asOrderHom b k = i := fun i => by
        by_contra hi
        exact hb ((mem_boundary_iff_notMem_range _).2 ⟨i, hi⟩)
      obtain ⟨k, hk⟩ := hsurj (Fin.last (n + 1))
      have hlst : SSet.stdSimplex.asOrderHom b (Fin.last (m + 1)) = Fin.last (n + 1) :=
        le_antisymm (Fin.le_last _) (hk ▸ (SSet.stdSimplex.asOrderHom b).monotone (Fin.le_last k))
      refine Eq.trans ?_ (congrArg (S.σ 0) hs)
      refine Eq.trans (congrArg (v.app _) ?_)
        (σ_naturality_apply v 0 (SSet.stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))))
      refine SSet.stdSimplex.ext _ _ fun l => ?_
      change (if _ then SSet.stdSimplex.asOrderHom b (Fin.last (m + 1)) else Fin.last (n + 1)) =
        Fin.last (n + 1)
      split_ifs
      exacts [hlst, rfl])
  have hfinal : ∀ i, ∃ θ : Δ[n + 2] ⟶ X, (lastHorn n).ι ≫ θ = Ψ i ∧
      lastFace n ≫ θ = atEnd 0 W ∧ θ ≫ p = T i := fun i =>
    (exists_pullback (p := p) (R₁' i) (l₁ i) W ((hl₁j i).trans hW.symm) (hl₁p i)
      (hWp.trans (hR₁' i).symm) (Θ₁ i) (hΘ₁h i) ((hΘ₁f i).trans hW₁.symm) (hΘ₁p i)
      (IsCoCartesianEdge.invStruct_of_degenerate (hl₁c i vlast)
        ((app_component (hl₁p i) vlast).trans
          ((component_whiskerLeft (R₁' i) (lastHorn n).ι vlast).trans (hR₁vlast i))))).imp
      fun θ h' => ⟨h'.1.trans (hl₁₀ i), h'.2.1, h'.2.2.trans (hR₁'₀ i)⟩
  choose Θ hΘ using hfinal
  refine ⟨atEnd 0 W, Θ, ?_, by rw [Category.assoc, hWp]; exact hR₁₀, hΘ⟩
  rw [← atEnd_whiskerLeft, hW]
  exact hL₁₀

end InfinityCat
