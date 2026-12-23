/-
Projective schemes from functions on an affine open cover.
-/
import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.FiniteOverProjectiveSpace

/-!
# Coordinates from an affine open cover

A proper scheme with finitely many affine open parts, and functions on them that are the ratios of
sections of a line bundle that cut out these parts, is projective.

## Main definitions

* `AlgebraicGeometry.ProjectiveCoordinates.ofOpenImmersion`: coordinates from an open cover.

## Main results

* `AlgebraicGeometry.ProjectiveCoordinates.exists_isClosedImmersion`: a closed immersion into a
  projective space.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A proper scheme with coordinates on affine charts has a closed immersion into a projective
space. -/
theorem ProjectiveCoordinates.exists_isClosedImmersion {A : Type u} [CommRing A] {Y : Scheme.{u}}
    {n : ℕ} {s : Y ⟶ Spec (.of A)} [IsProper s] (D : ProjectiveCoordinates s n)
    (hD : ∀ i, IsAffineOpen (D.chart i)) (h : Function.Surjective D.pivot) :
    ∃ (m : ℕ) (f : Y ⟶ projectiveSpaceRing m A),
      IsClosedImmersion f ∧ f ≫ projectiveSpaceToBase m A = s := by
  let P := projectiveSpaceChartData n A
  have : IsAffineHom D.toProjectiveSpace := isAffineHom_of_forall_exists_isAffineOpen _ fun x ↦ by
    obtain ⟨l, hl⟩ := Opens.mem_iSup.1 (P.iSup_chart.ge (Opens.mem_top x))
    obtain ⟨i, rfl⟩ := h l
    exact ⟨P.chart (D.pivot i), hl, P.isAffineOpen_chart _, (D.preimage_basicOpen i).symm ▸ hD i⟩
  have : IsProper (D.toProjectiveSpace ≫ projectiveSpaceToBase n A) :=
    D.toProjectiveSpace_toBase.symm ▸ inferInstance
  have : IsProper D.toProjectiveSpace := .of_comp _ (projectiveSpaceToBase n A)
  have : IsFinite D.toProjectiveSpace := IsFinite.iff_isProper_and_isAffineHom.2 ⟨‹_›, ‹_›⟩
  exact exists_isClosedImmersion_of_isFinite s _ D.toProjectiveSpace_toBase

/-- Functions on an open part, in a scheme mapped to it. -/
theorem appLE_map_appIso_inv {X Y W : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] {p : W ⟶ Y}
    {c : W ⟶ X} (hc : c ≫ f = p) {V : Y.Opens} (hV : V ≤ f ''ᵁ ⊤) (h : ⊤ ≤ p ⁻¹ᵁ V) (x : Γ(X, ⊤)) :
    p.appLE V ⊤ h (Y.presheaf.map (homOfLE hV).op ((f.appIso ⊤).inv x)) = c.appTop x := by
  subst hc
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE,
    ← Scheme.Hom.appLE_comp_appLE c f (f ''ᵁ ⊤) ⊤ ⊤ (f.preimage_image_eq ⊤).ge le_top,
    ← Category.assoc, ← Scheme.Hom.appIso_hom', Iso.inv_hom_id, Category.id_comp]
  exact congr($(c.app_eq_appLE.symm) x)

/-- Functions on an open set are determined by their values on a scheme that maps isomorphically to
it. -/
theorem appLE_injective {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] {V : Y.Opens}
    (hV : V ≤ f.opensRange) (h : ⊤ ≤ f ⁻¹ᵁ V) : Function.Injective (f.appLE V ⊤ h) := by
  have := f.isIso_app V hV
  have : IsIso (X.presheaf.map (eqToHom (top_le_iff.1 h).symm).op) := inferInstance
  exact (ConcreteCategory.bijective_of_isIso
    (f.app V ≫ X.presheaf.map (eqToHom (top_le_iff.1 h).symm).op)).1

/-- Coordinates from functions on finitely many open parts. -/
def ProjectiveCoordinates.ofOpenImmersion {A : Type u} [CommRing A] {Y : Scheme.{u}}
    {s : Y ⟶ Spec (.of A)} {n : ℕ} {ι : Type} [Finite ι] (e : ι ≃ Fin (n + 1)) {X : ι → Scheme.{u}}
    (f : ∀ i, X i ⟶ Y) [∀ i, IsOpenImmersion (f i)] (hf : ∀ y, ∃ i, y ∈ Set.range (f i))
    (r : ∀ i, ι → Γ(X i, ⊤)) (h₁ : ∀ i, r i i = 1)
    (h₂ : ∀ i j, Set.range (pullback.fst (f i) (f j)) = (X i).basicOpen (r i j))
    (h₃ : ∀ i j l, (pullback.fst (f i) (f j)).appTop (r i j) *
      (pullback.snd (f i) (f j)).appTop (r j l) = (pullback.fst (f i) (f j)).appTop (r i l)) :
    ProjectiveCoordinates s n where
  index := ι
  pivot := e
  chart i := f i ''ᵁ ⊤
  iSup_chart := by
    refine top_le_iff.1 fun y _ ↦ ?_
    obtain ⟨i, x, rfl⟩ := hf y
    exact Opens.mem_iSup.2 ⟨i, x, trivial, rfl⟩
  ratio i l := ((f i).appIso ⊤).inv (r i (e.symm l))
  ratio_pivot i := by rw [e.symm_apply_apply, h₁, map_one]
  basicOpen_ratio i j := by
    rw [e.symm_apply_apply, ← Scheme.image_basicOpen]
    refine Opens.ext ?_
    show f i '' _ = (f i '' Set.univ) ∩ (f j '' Set.univ)
    rw [← h₂, ← Set.range_comp, Set.image_univ, Set.image_univ]
    exact IsOpenImmersion.range_pullback_to_base_of_left _ _
  ratio_mul i j l := by
    let p := pullback.fst (f i) (f j) ≫ f i
    have hV : p.opensRange = f i ''ᵁ ⊤ ⊓ f j ''ᵁ ⊤ := Opens.ext <| by
      show Set.range p = (f i '' Set.univ) ∩ (f j '' Set.univ)
      rw [Set.image_univ, Set.image_univ]
      exact IsOpenImmersion.range_pullback_to_base_of_left _ _
    have hp : ⊤ ≤ p ⁻¹ᵁ (f i ''ᵁ ⊤ ⊓ f j ''ᵁ ⊤) := by
      rw [← hV, Scheme.Hom.preimage_opensRange]
    have h₄ : pullback.fst (f i) (f j) ≫ f i = p := rfl
    have h₅ : pullback.snd (f i) (f j) ≫ f j = p := pullback.condition.symm
    refine appLE_injective p hV.ge hp ?_
    rw [map_mul, appLE_map_appIso_inv (f i) h₄, appLE_map_appIso_inv (f i) h₄,
      appLE_map_appIso_inv (f j) h₅, e.symm_apply_apply]
    exact h₃ i j _

end AlgebraicGeometry
