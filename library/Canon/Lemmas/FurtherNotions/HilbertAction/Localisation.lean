/-
Localised classes and the symmetric functions that correspond to them.
-/
import Canon.Lemmas.EllipticHall.HilbertInvariant.Invariant
import Canon.Lemmas.FurtherTheory.EllipticHall.ModifiedExpansion
import Canon.Lemmas.FurtherNotions.HilbertAction.Isomorphism

/-!
# Classes in the K-theory of the Hilbert schemes as symmetric functions

The isomorphism of the geometric action with the polynomial representation, up to the plethysm,
takes a class to the combination of modified Macdonald functions with its coefficients, and the sum
over the fixed points to the principal specialisation.

## Main results

* `FurtherNotions.HilbertAction.rayMap_box`: the element of a ray for the colour of one box.
* `FurtherNotions.HilbertAction.isFixedPointExpansion_of_forall`: the image of a class.
* `FurtherNotions.HilbertAction.exteriorEulerSeries_of_isFixedPointExpansion`: the sum over the fixed
  points.
* `FurtherNotions.HilbertAction.exists_isomorphism`: every combination is the image of a class.
-/

noncomputable section

namespace FurtherNotions.HilbertAction

open EllipticHall EllipticHall.HallAlgebra FurtherTheory MvPolynomial SkeinStructure
  SymmetricFunction

variable {K : Type*} [Field K] {q t : K}
  {ρ : nonnegative q⁻¹ t →ₐ[K] Module.End K (MvPolynomial ℕ K)}

/-- The element of the colour of one box on the ray of `x` is `(q - 1) u_x`. -/
theorem rayMap_box (h : IsMacdonaldRepresentation q⁻¹ t ρ) {lam : YoungDiagram}
    (hlam : lam.cells = {(0, 0)}) {P : MvPolynomial ℕ K} (hP : IsMacdonaldFunction q t⁻¹ lam P)
    {x : Index} (hx : 0 ≤ (x : ℤ × ℤ).1) {ι : MvPolynomial ℕ K →ₐ[K] nonnegative q⁻¹ t}
    (hι : IsRayMap (fun k => q ^ k - 1) x ι) : ι P = (q - 1) • nonnegativeU q⁻¹ t x hx := by
  have hs : scale x 1 one_pos = x := Subtype.ext (one_smul ℤ _)
  rw [FixedPoint.isMacdonaldFunction_box_eq hlam hP,
    rayMap_powerSum h.not_root hι one_pos (by rwa [hs])]
  simp [hs]

variable [CharZero K]

/-- A linear map that takes the classes of the fixed points to the modified Macdonald functions
takes a class to the combination with its coefficients. -/
theorem isFixedPointExpansion_of_forall {Φ : (YoungDiagram →₀ K) →ₗ[K] MvPolynomial ℕ K}
    (h : ∀ μ, IsModifiedMacdonald q t μ (Φ (Finsupp.single μ 1))) (c : YoungDiagram →₀ K) :
    FixedPoint.IsFixedPointExpansion q t (Φ c) c := by
  refine ⟨_, fun μ _ => h μ, ?_⟩
  conv_lhs => rw [← c.sum_single, map_finsuppSum]
  refine Finsupp.sum_congr fun μ _ => ?_
  rw [← Finsupp.smul_single_one, map_smul]

/-- **The sum over the fixed points** is the principal specialisation of the function before the
plethysm. -/
theorem exteriorEulerSeries_of_isFixedPointExpansion (hqt : AlgebraicIndependent ℚ ![q, t])
    {f : MvPolynomial ℕ K} {c : YoungDiagram →₀ K}
    (h : FixedPoint.IsFixedPointExpansion q t (powerSumScaling (fun k => (1 - t⁻¹ ^ k)⁻¹) f) c) :
    HilbertScheme.exteriorEulerSeries q t c = principalSpecialization t⁻¹ Polynomial.X f := by
  obtain ⟨H, hH, e⟩ := h
  obtain ⟨σ, hσ⟩ := exists_localisation K
  rw [← (hσ q t hqt).2 c H hH, ← e, (hσ q t hqt).1]

/-- Every combination of modified Macdonald functions is the image of the class with its
coefficients. -/
theorem exists_isomorphism (hqt : AlgebraicIndependent ℚ ![q, t]) {f : MvPolynomial ℕ K}
    {c : YoungDiagram →₀ K} (h : FixedPoint.IsFixedPointExpansion q t f c) :
    ∃ (A : nonnegative q⁻¹ t →ₐ[K] Module.End K (YoungDiagram →₀ K))
      (ρ : nonnegative q⁻¹ t →ₐ[K] Module.End K (MvPolynomial ℕ K))
      (Φ : (YoungDiagram →₀ K) ≃ₗ[K] MvPolynomial ℕ K),
      IsGeometricAction q t A ∧ IsMacdonaldRepresentation q⁻¹ t ρ ∧
        (∀ a c, Φ (A a c) = powerSumScaling (fun k => (1 - t⁻¹ ^ k)⁻¹)
          (ρ a (powerSumScaling (fun k => 1 - t⁻¹ ^ k) (Φ c)))) ∧
        Φ (Finsupp.single ⊥ 1) = 1 ∧ Φ c = f := by
  obtain ⟨A, hA, -⟩ := existsUnique_isGeometricAction hqt
  obtain ⟨ρ, hρ, -⟩ := existsUnique_isMacdonaldRepresentation (algebraicIndependent_inv_left hqt)
  obtain ⟨Φ, ⟨hΦ, h1⟩, -⟩ := existsUnique_isomorphism hA hρ
  obtain ⟨B, hB⟩ := exists_modifiedBasis hqt
  refine ⟨A, ρ, Φ, hA, hρ, hΦ, h1, ?_⟩
  exact ((FixedPoint.isFixedPointExpansion_iff hB).1 (isFixedPointExpansion_of_forall
    (isModifiedMacdonald_of_isomorphism hρ hA (Φ := Φ.toLinearMap) hΦ h1) c)).trans
      ((FixedPoint.isFixedPointExpansion_iff hB).1 h).symm

end FurtherNotions.HilbertAction

end
