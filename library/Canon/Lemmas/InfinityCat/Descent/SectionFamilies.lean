import Canon.Lemmas.InfinityCat.CoCartesianSectionsInitial
import Canon.Lemmas.InfinityCat.FamiliesInvertible
import Canon.Lemmas.InfinityCat.RelativeAdjoint.EndsUnion

/-!
# CoCartesian sections as a family over their source

The coCartesian sections of `p : X ⟶ B` over a map `F : K ⟶ B` form, with evaluation, a family
`sections ⊗ K ⟶ X` over `F`; maps to the sections are such families with coCartesian edges along
`K`.  A morphism of sections is invertible as soon as its values are, and its value at a vertex
is invertible as soon as the value at a vertex of which the first is a retract is.

## Main definitions and results

* `InfinityCat.sectionsEval`: the family.
* `InfinityCat.exists_lift_sectionsEval`, `InfinityCat.sectionsEval_hom_ext`: maps to sections.
* `InfinityCat.exists_edge_sectionsEval`, `InfinityCat.exists_section_extension_of_contraction`.
* `InfinityCat.isInvertibleEdge_of_retract`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.LocalizationExistence (pairEdge pairCompStruct homMk_square)
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {X B K K' : SSet.{u}} (p : X ⟶ B)

/-- The family of the coCartesian sections over their source. -/
noncomputable def sectionsEval (g : K ⊗ Δ[0] ⟶ B) :
    (coCartesianSections p g : SSet.{u}) ⊗ K ⟶ X :=
  lift (snd (coCartesianSections p g : SSet.{u}) K) (fst (coCartesianSections p g : SSet.{u}) K) ≫
    MonoidalClosed.uncurry ((coCartesianSections p g).ι ≫ fst _ _)

variable {p} {g : K ⊗ Δ[0] ⟶ B} {F : K ⟶ B}

/-- The family lies over the map of the sources. -/
theorem sectionsEval_comp (hg : g = fst _ _ ≫ F) :
    sectionsEval p g ≫ p = snd _ _ ≫ F := by
  have h := uncurry_coCartesianFamilies_comp (q := p) (g := g)
    (𝟙 (coCartesianSections p g : SSet.{u}))
  rw [Category.id_comp] at h
  rw [sectionsEval, Category.assoc, h, hg, whiskerLeft_fst_assoc, lift_fst_assoc]

/-- The family of a map to the sections. -/
theorem whiskerRight_sectionsEval {T : SSet.{u}}
    (h : T ⟶ (coCartesianSections p g : SSet.{u})) :
    h ▷ K ≫ sectionsEval p g = lift (snd T K) (fst T K) ≫
      MonoidalClosed.uncurry (h ≫ (coCartesianSections p g).ι ≫ fst _ _) := by
  rw [sectionsEval,
    MonoidalClosed.uncurry_natural_left h ((coCartesianSections p g).ι ≫ fst _ _),
    ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ MonoidalClosed.uncurry ((coCartesianSections p g).ι ≫ fst _ _)) ?_
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp

/-- The family has coCartesian edges along the sources. -/
theorem isCoCartesianEdge_sectionsEval (a : (coCartesianSections p g : SSet.{u}) _⦋0⦌)
    (f : K _⦋1⦌) :
    IsCoCartesianEdge p
      ((sectionsEval p g).app _ ((coCartesianSections p g : SSet.{u}).σ 0 a, f)) :=
  isCoCartesianEdge_uncurry_coCartesianFamilies (𝟙 (coCartesianSections p g : SSet.{u})) f a

/-- A family with coCartesian edges along the sources comes from a map to the sections. -/
theorem exists_lift_sectionsEval (hg : g = fst _ _ ≫ F) {T : SSet.{u}} (H : T ⊗ K ⟶ X)
    (hH : H ≫ p = snd T K ≫ F)
    (hHc : ∀ (y : T _⦋0⦌) (f : K _⦋1⦌), IsCoCartesianEdge p (H.app _ (T.σ 0 y, f))) :
    ∃ h : T ⟶ (coCartesianSections p g : SSet.{u}), h ▷ K ≫ sectionsEval p g = H := by
  obtain ⟨h, hh, -⟩ := exists_hom_coCartesianFamilies (q := p) (g := g)
    (lift (snd K T) (fst K T) ≫ H) (stdSimplex.isTerminalObj₀.from T)
    (by rw [Category.assoc, hH, lift_snd_assoc, hg, whiskerLeft_fst_assoc])
    (fun e y => hHc y e)
  refine ⟨h, ?_⟩
  rw [whiskerRight_sectionsEval, hh, ← Category.assoc, comp_lift, lift_fst, lift_snd,
    lift_fst_snd, Category.id_comp]

/-- Maps to the sections are determined by their families. -/
theorem sectionsEval_hom_ext {T : SSet.{u}} {h h' : T ⟶ (coCartesianSections p g : SSet.{u})}
    (e : h ▷ K ≫ sectionsEval p g = h' ▷ K ≫ sectionsEval p g) : h = h' := by
  refine coCartesianFamilies_hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [whiskerRight_sectionsEval, whiskerRight_sectionsEval] at e
  have : IsIso (lift (snd T K) (fst T K)) :=
    ⟨lift (snd K T) (fst K T), by simp [comp_lift], by simp [comp_lift]⟩
  exact (cancel_epi (lift (snd T K) (fst T K))).1 e

/-- The section of a vertex lies over the map of the sources, with coCartesian edges. -/
theorem lift_const_sectionsEval (hg : g = fst _ _ ≫ F)
    (x : (coCartesianSections p g : SSet.{u}) _⦋0⦌) :
    (lift (SSet.const x) (𝟙 K) ≫ sectionsEval p g) ≫ p = F ∧
      ∀ f : K _⦋1⦌, IsCoCartesianEdge p
        ((lift (SSet.const x) (𝟙 K) ≫ sectionsEval p g).app _ f) := by
  refine ⟨by rw [Category.assoc, sectionsEval_comp hg, lift_snd_assoc, Category.id_comp],
    fun f => ?_⟩
  have h := isCoCartesianEdge_sectionsEval (p := p) x f
  rw [← const_app_one (A := K) x f] at h
  exact h

/-- Restriction of sections restricts the family. -/
theorem coCartesianSectionsRestrict_sectionsEval (γ : K' ⟶ K) :
    coCartesianSectionsRestrict p g γ ▷ K' ≫ sectionsEval p (γ ▷ Δ[0] ≫ g) =
      (coCartesianSections p g : SSet.{u}) ◁ γ ≫ sectionsEval p g := by
  rw [whiskerRight_sectionsEval, coCartesianSectionsRestrict, Subcomplex.lift_ι_assoc,
    Category.assoc, whiskerRight_fst, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre, sectionsEval,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_eq]
  ext d x
  rfl

/-- A morphism of two sections is given by its family. -/
theorem exists_edge_sectionsEval (hg : g = fst _ _ ≫ F)
    (x y : (coCartesianSections p g : SSet.{u}) _⦋0⦌) (H : Δ[1] ⊗ K ⟶ X)
    (h₀ : endIncl 0 K ≫ H = lift (SSet.const x) (𝟙 K) ≫ sectionsEval p g)
    (h₁ : endIncl 1 K ≫ H = lift (SSet.const y) (𝟙 K) ≫ sectionsEval p g)
    (hH : H ≫ p = snd _ _ ≫ F) :
    ∃ φ : Δ[1] ⟶ (coCartesianSections p g : SSet.{u}),
      φ.app _ (stdSimplex.obj₀Equiv.symm 0) = x ∧ φ.app _ (stdSimplex.obj₀Equiv.symm 1) = y ∧
        φ ▷ K ≫ sectionsEval p g = H := by
  have hend : ∀ (ε : Fin 2) (z : (coCartesianSections p g : SSet.{u}) _⦋0⦌),
      endIncl ε K ≫ H = lift (SSet.const z) (𝟙 K) ≫ sectionsEval p g → ∀ f : K _⦋1⦌,
        H.app _ (((Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm ε), f) :
            (Δ[1] ⊗ K : SSet.{u}) _⦋1⦌) =
          (sectionsEval p g).app _ (((coCartesianSections p g : SSet.{u}).σ 0 z, f) :
            ((coCartesianSections p g : SSet.{u}) ⊗ K) _⦋1⦌) :=
    fun ε z hz f => by
      have h := congrArg (fun φ : K ⟶ X => φ.app _ f) hz
      rw [← const_app_one (A := K) (stdSimplex.obj₀Equiv.symm ε) f, ← const_app_one (A := K) z f]
      exact h
  obtain ⟨φ, hφ⟩ := exists_lift_sectionsEval hg H hH fun s f => by
    obtain ⟨ε, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    match ε with
    | 0 => rw [hend 0 x h₀]; exact isCoCartesianEdge_sectionsEval x f
    | 1 => rw [hend 1 y h₁]; exact isCoCartesianEdge_sectionsEval y f
  have hv : ∀ (ε : Fin 2) (z : (coCartesianSections p g : SSet.{u}) _⦋0⦌),
      endIncl ε K ≫ H = lift (SSet.const z) (𝟙 K) ≫ sectionsEval p g →
        φ.app _ (stdSimplex.obj₀Equiv.symm ε) = z := fun ε z hz => by
    let pt : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm ε)
    have e : pt ≫ φ = SSet.const z := by
      refine sectionsEval_hom_ext ?_
      rw [comp_whiskerRight_assoc, hφ,
        show pt ▷ K = snd _ _ ≫ endIncl ε K from
          CartesianMonoidalCategory.hom_ext _ _ (by simp [pt]) (by simp [pt]),
        Category.assoc, hz, ← Category.assoc, comp_lift, comp_const, Category.comp_id]
      refine congrArg (· ≫ _) ?_
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
    have h := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ (coCartesianSections p g : SSet.{u}) =>
      f.app _ (stdSimplex.obj₀Equiv.symm 0)) e
    simpa only [pt, NatTrans.comp_app_apply, const_app_vertex] using h
  exact ⟨φ, hv 0 x h₀, hv 1 y h₁, hφ⟩

/-- Sections extend along boundaries when their values at the centre of a contraction do. -/
theorem exists_section_extension_of_contraction [Quasicategory B] (hp : IsCoCartesianFibration p)
    (hg : g = fst _ _ ≫ F) {k₀ : K _⦋0⦌} {c : K ⊗ Δ[1] ⟶ K} (hc₀ : ι₀ ≫ c = SSet.const k₀)
    (hc₁ : ι₁ ≫ c = 𝟙 K) (hcv : lift (SSet.const k₀) (𝟙 Δ[1]) ≫ c = SSet.const k₀) {n : ℕ}
    (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ (coCartesianSections p g : SSet.{u})) (w : Δ[n + 1] ⟶ X)
    (hw : lift σ (SSet.const k₀) ≫ sectionsEval p g = ∂Δ[n + 1].ι ≫ w)
    (hwp : w ≫ p = SSet.const (F.app _ k₀)) :
    ∃ l, ∂Δ[n + 1].ι ≫ l = σ ∧ lift l (SSet.const k₀) ≫ sectionsEval p g = w := by
  let u : K ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ X :=
    lift (snd _ _) (fst _ _) ≫ σ ▷ K ≫ sectionsEval p g
  have hσ : (σ ▷ K ≫ sectionsEval p g) ≫ p = snd _ _ ≫ F := by
    rw [Category.assoc, sectionsEval_comp hg, whiskerRight_snd_assoc]
  obtain ⟨w', hw'p, hw'u, hw'v, hw'c⟩ := hp.exists_family_extension_of_contraction hc₀ hc₁ hcv
    ∂Δ[n + 1].ι (fst K Δ[n + 1] ≫ F) u w
    (by rw [Category.assoc, hσ, lift_snd_assoc, whiskerLeft_fst_assoc])
    (by rw [hwp, lift_fst_assoc, const_comp])
    (by
      rw [← hw, ← Category.assoc, comp_lift, lift_snd, lift_fst, lift_whiskerRight_assoc,
        Category.id_comp])
    (fun e k => by
      have h := isCoCartesianEdge_uncurry_coCartesianFamilies σ e k
      refine cast (congrArg (IsCoCartesianEdge p) ?_) h
      exact congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⊗ K ⟶ X =>
        φ.app _ ((∂Δ[n + 1] : SSet.{u}).σ 0 k, e)) (whiskerRight_sectionsEval σ).symm)
  obtain ⟨l, hl⟩ := exists_lift_sectionsEval hg (lift (snd _ _) (fst _ _) ≫ w')
    (by rw [Category.assoc, hw'p, lift_fst_assoc]) (fun y f => hw'c f y)
  refine ⟨l, sectionsEval_hom_ext ?_, ?_⟩
  · rw [comp_whiskerRight_assoc, hl, ← Category.assoc,
      show (∂Δ[n + 1].ι ▷ K) ≫ lift (snd Δ[n + 1] K) (fst Δ[n + 1] K) =
        lift (snd _ _) (fst _ _) ≫ K ◁ ∂Δ[n + 1].ι from
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp) |> fun e => e,
      Category.assoc, hw'u, ← Category.assoc, comp_lift, lift_snd, lift_fst, lift_fst_snd,
      Category.id_comp]
  · rw [show lift l (SSet.const k₀) = lift (𝟙 _) (SSet.const k₀) ≫ l ▷ K by
        rw [lift_whiskerRight, Category.id_comp],
      Category.assoc, hl, ← Category.assoc, comp_lift, lift_snd, lift_fst, hw'v]

/-- The component of a morphism at a vertex is invertible if the component at a vertex of which
the first is a retract is. -/
theorem isInvertibleEdge_of_retract {A E : SSet.{u}} [Quasicategory E] (ev : A ⊗ K ⟶ E)
    {x y : A _⦋0⦌} (e : Edge x y) {b b' : K _⦋0⦌} (r : Edge b b') (s : Edge b' b)
    (c : Edge.CompStruct r s (Edge.id b))
    (h : E.IsInvertibleEdge (ev.app _ (e.edge, K.σ 0 b'))) :
    E.IsInvertibleEdge (ev.app _ (e.edge, K.σ 0 b)) := by
  let f := HomotopyCategory.homMk ((pairEdge e (Edge.id b)).map ev).toTruncated
  let f' := HomotopyCategory.homMk ((pairEdge e (Edge.id b')).map ev).toTruncated
  have hf' : IsIso f' :=
    (isInvertibleEdge_iff_isIso_homMk ((pairEdge e (Edge.id b')).map ev)).1
      h
  have hid : ∀ z : A _⦋0⦌,
      HomotopyCategory.homMk ((pairEdge (Edge.id z) r).map ev).toTruncated ≫
        HomotopyCategory.homMk ((pairEdge (Edge.id z) s).map ev).toTruncated = 𝟙 _ := fun z => by
    refine (HomotopyCategory.homMk_comp_homMk
      ((pairCompStruct (Edge.CompStruct.compId (Edge.id z)) c).map ev).toTruncated).trans ?_
    refine Eq.trans ?_ (HomotopyCategory.homMk_id _)
    refine congrArg HomotopyCategory.homMk ?_
    refine congrArg Edge.toTruncated (Edge.ext ?_)
    exact σ_naturality_apply ev 0 ((z, b) : (A ⊗ K) _⦋0⦌)
  have hf : IsIso f := by
    refine ⟨HomotopyCategory.homMk ((pairEdge (Edge.id y) r).map ev).toTruncated ≫ inv f' ≫
      HomotopyCategory.homMk ((pairEdge (Edge.id x) s).map ev).toTruncated, ?_, ?_⟩
    · rw [← Category.assoc, homMk_square ev e r, Category.assoc, IsIso.hom_inv_id_assoc, hid]
    · rw [Category.assoc, Category.assoc, ← homMk_square ev e s, IsIso.inv_hom_id_assoc, hid]
  have := (isInvertibleEdge_iff_isIso_homMk ((pairEdge e (Edge.id b)).map ev)).2 hf
  exact this

end InfinityCat
