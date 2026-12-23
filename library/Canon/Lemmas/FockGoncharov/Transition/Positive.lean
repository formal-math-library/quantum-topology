/-
The transition maps are positive rational maps.
-/
import Canon.Lemmas.FockGoncharov.TorusPolynomial
import Canon.Lemmas.FockGoncharov.Atlas.IsomorphicCoordinates
import Canon.Lemmas.FockGoncharov.Transition.Transition

/-!
# Positive transition maps

The subtraction-free formulas for the coordinates in a second triangulation are positive
rational functions on the torus of the first, and give the coordinates wherever one of their
presentations as ratios of polynomials is defined; off a hypersurface of the torus of the first
triangulation every point has exactly one point of the second.

## Main statement

* `FockGoncharov.isPositiveTransition_hasCoordinates`: the transition maps are positive.
-/

open Surface MvPolynomial AlgebraicGeometry
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

universe u

variable {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M] {P : Finset M} {m : ℕ}
  {F E F' E' : Type} {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E} {σ : E → F × Fin 3}
  (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e)
  {T' : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F' E'} {σ' : E' → F' × Fin 3}
  (hσ' : ∀ e, T'.side (σ' e).1 (σ' e).2 = e)
  {mate : F × Fin 3 → F × Fin 3} (hmate : ∀ q, T.IsMate q (mate q))
  {mate' : F' × Fin 3 → F' × Fin 3} (hmate' : ∀ q, T'.IsMate q (mate' q))

omit [TopologicalSpace M] [CompactSpace M] [T2Space M] in
/-- The value of an integer polynomial at a point, in its two forms. -/
theorem aeval_eq_coordHom {K : Type} [Field K] (x : ChartIndex F E m → K)
    (p : MvPolynomial (ChartIndex F E m) ℤ) : aeval x p = coordHom x p := by
  simp only [coordHom, coe_eval₂Hom, aeval_def]
  congr 1

include hσ hσ' hmate hmate' in
/-- **The change of coordinates between two triangulations is a positive rational map.** -/
theorem isPositiveTransition_hasCoordinates (hm : 0 < m) :
    IsPositiveTransition (fun K _ x x' =>
      ∃ L : FramedLocalSystem K m P, HasCoordinates T σ L x ∧ HasCoordinates T' σ' L x') := by
  obtain ⟨D, hD0, hD⟩ := exists_genericity_polynomial hσ hσ' hmate hmate' (m := m) hm
  refine ⟨?_, D, hD0, fun K _ _ x hx hxD => ?_⟩
  swap
  · obtain ⟨L, hL⟩ := exists_hasCoordinates hm hσ (fun q => ⟨_, hmate q⟩) hx
    obtain ⟨y, hy⟩ := hD K L x hL (by rwa [← aeval_eq_coordHom])
    refine ⟨y, ⟨L, hL, hy⟩, fun y' ⟨L', hL', hy'⟩ => ?_⟩
    have hiso := (isIsomorphic_iff_of_hasCoordinates hm hσ hL hL').2 rfl
    exact ((isIsomorphic_iff_of_hasCoordinates hm hσ' hy hy').1 hiso).symm
  intro i
  set X' : ChartIndex F E m → FractionRing (MvPolynomial (ChartIndex F E m) ℤ) :=
    fun i => algebraMap (MvPolynomial (ChartIndex F E m) ℤ) _ (X i)
  have hX : ∀ i, X' i ≠ 0 := fun i =>
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero i)
  obtain ⟨L₀, hL₀⟩ := exists_hasCoordinates
    (K := FractionRing (MvPolynomial (ChartIndex F E m) ℤ)) hm hσ (fun q => ⟨_, hmate q⟩) hX
  obtain ⟨y₀, hy, hmem⟩ := exists_hasCoordinates_of_mem hσ hσ' hmate hmate' hm
    isPositivePart_natRatios hL₀ fun i => ⟨X i, 1, X_ne_zero i, one_ne_zero, by
      simp [X', natPolyFrac]⟩
  obtain ⟨num, den, hnum, hden, hy'⟩ := hmem i
  obtain ⟨A, B, hAB⟩ := exists_polynomial_ratio hσ hσ' hmate hmate' hm i
  obtain ⟨e, -⟩ := hAB _ L₀ X' y₀ hL₀ hy
  have hc : coordHom X' = algebraMap (MvPolynomial (ChartIndex F E m) ℤ) _ :=
    ringHom_ext (fun n => by simp [coordHom]) fun i => by simp [coordHom, X']
  rw [hc] at e
  have key : A * MvPolynomial.map (Nat.castRingHom ℤ) den =
      B * MvPolynomial.map (Nat.castRingHom ℤ) num := by
    refine IsFractionRing.injective _ (FractionRing (MvPolynomial (ChartIndex F E m) ℤ)) ?_
    rw [map_mul, map_mul, ← e]
    simp only [natPolyFrac, RingHom.comp_apply] at hy'
    rw [← hy']
    ring
  have hnum' := isPositive_natPolynomial hnum
  have hden' := isPositive_natPolynomial hden
  refine ⟨_, hnum'.mul hden'.inv, fun a b hab K _ _ x x' ⟨L, hL, hL'⟩ => ?_⟩
  have hd0 : MvPolynomial.map (Nat.castRingHom ℤ) den ≠ 0 := fun h => hden
    (MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective (h.trans (map_zero _).symm))
  have hn : natPolynomial (ChartIndex F E m) den ≠ 0 := fun h => hd0
    (torusPolynomial_injective (h.trans (map_zero _).symm))
  have hba : MvPolynomial.map (Nat.castRingHom ℤ) num * b =
      a * MvPolynomial.map (Nat.castRingHom ℤ) den := by
    refine torusPolynomial_injective ?_
    rw [map_mul, map_mul, ← hab]
    show natPolynomial _ num * _ = _ * natPolynomial _ den
    field_simp
  have hBa : B * a = A * b := mul_right_cancel₀ hd0 (by
    linear_combination (-B) * hba - b * key)
  obtain ⟨e', hB⟩ := hAB K L x x' hL hL'
  rw [aeval_eq_coordHom, aeval_eq_coordHom]
  refine mul_right_cancel₀ hB ?_
  have := congrArg (coordHom x) hBa
  rw [map_mul, map_mul] at this
  linear_combination coordHom x b * e' - this

end FockGoncharov
