/-
Lemmas only: the class of a lens space surgery from the shape of the Alexander polynomial.
-/
import Canon.Lemmas.FloerApplications.LensSpace.UnknotSurgery
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Lemmas.NumberTheory.DedekindReciprocity
import Canon.Lemmas.FurtherProofs.IntegralGamma.Proofs.Slopes
import Canon.Lemmas.FurtherProofs.LensSpaceIntegral.Proofs.TorsionClass
import Canon.Surgery.UnknotCharacterisation.Proofs.Diffeomorph

/-!
# The class of a lens space surgery

Let the surgery of slope `n` on a knot be an oriented lens space `L(n, q)`.  Walker's formula gives
`Γ` of the Alexander polynomial.  If the coefficients of the polynomial are `0` and `±1`, alternate
in sign and begin with `1`, then the exponent of the dual knot is on the Berge list up to sign and
inversion, and the polynomial has degree at most `n / 2`.

## Main results

* `FurtherProofs.LensSpaceIntegral.gamma_eq_of_surgery`
* `FurtherProofs.LensSpaceIntegral.exists_isBergeParameter_of_shape`
-/

open Metric LaurentPolynomial Manifold3 Knot FloerLinks.Greene
open _root_.Greene (IsBergeParameter)
open scoped Manifold ContDiff LaurentPolynomial

noncomputable section

namespace FurtherProofs.LensSpaceIntegral

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K} {n : ℕ} {q : ℤ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
  [IsManifold (𝓡 3) ∞ L] {oL : Manifold.Orientation (𝓡 3) L} {h : M ≃ₜ L}

/-- **`Γ` of a lens space surgery.**  If the surgery of slope `n ≥ 1` on a knot is an oriented
`L(n, q)`, then `Γ = n (s(q, n) + s(1, n))` for its Alexander polynomial: the lens space is also a
surgery on the great circle. -/
theorem gamma_eq_of_surgery (hT : T.IsZeroFramed) (hn : 0 < n)
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(n : ℤ)] ![1] oM)
    (hL : IsOrientedLensSpace n q oL) (hh : oM.HomeomorphPreserves oL h) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsAlexanderPolynomial K.complement Δ) :
    Casson.IsWalkerInvariant.gamma Δ = n * (dedekindSum q n + dedekindSum 1 n) := by
  have hN := FarFloer.LensSpace.isOrientedDehnSurgery_tube_zero hL
  simp only [Matrix.cons_fin_one] at hM hN
  have h1 : Alexander.IsAlexanderPolynomial SphereTube.greatCircle.complement 1 := by
    rw [SphereTube.greatCircle_eq_unknot_toSphere]
    exact (Alexander.isAlexanderPolynomial_unknot_complement_iff 1).2 isUnit_one
  have h0 : Casson.IsWalkerInvariant.gamma (1 : ℤ[T;T⁻¹]) = 0 := by
    rw [Casson.IsWalkerInvariant.gamma, AddMonoidAlgebra.one_def]
    simp only [AddMonoidAlgebra.coeff_single]
    simp [Finsupp.sum_single_index]
  have e := IntegralGamma.gamma_sub_dedekindSum_eq hT ((SphereTube.tube_isZeroFramed_iff 0).2 rfl)
    hn hM hN (diffeomorphic_of_surgery_homeomorphPreserves hM hN hh) hΔ h1
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [dedekindSum_neg, h0] at e
  field_simp at e
  push_cast at e
  linarith

/-- The class and the degree of a lens space surgery of slope `n ≥ 2` on a knot whose Alexander
polynomial has the coefficients `0` and `±1`, alternating from the top coefficient `1` on: the
exponent `a` of the dual knot is on the Berge list up to sign and inversion, and the polynomial has
degree at most `n / 2`. -/
theorem exists_isBergeParameter_of_shape (hT : T.IsZeroFramed) (hn : 2 ≤ n)
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(n : ℤ)] ![1] oM)
    (hL : IsOrientedLensSpace n q oL) (hh : oM.HomeomorphPreserves oL h) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ)
    (hval : ∀ i, Δ.coeff i ∈ ({-1, 0, 1} : Set ℤ))
    (halt : ∀ a b : ℤ, a < b → Δ.coeff a ≠ 0 → Δ.coeff b ≠ 0 →
      (∀ c, a < c → c < b → Δ.coeff c = 0) → Δ.coeff a * Δ.coeff b < 0)
    (htop : ∃ t, IsGreatest {i : ℤ | Δ.coeff i ≠ 0} t ∧ Δ.coeff t = 1) {a : ℤ}
    (ha : (n : ℤ) ∣ q * a ^ 2 + 1) {ε : ℤˣ} {j : ℤ}
    (hA : ∀ t : ℂˣ, t ^ n = 1 → eval₂ (Int.castRingHom ℂ) t Δ *
      ((t : ℂ) ^ a - 1) * ((t : ℂ) ^ (q * a) - 1) =
        ((ε : ℤ) : ℂ) * (t : ℂ) ^ j * ((t : ℂ) - 1) ^ 2) :
    (∃ k : ℤ, IsBergeParameter n k ∧
      ((n : ℤ) ∣ k - a ∨ (n : ℤ) ∣ k + a ∨ (n : ℤ) ∣ k * a - 1 ∨ (n : ℤ) ∣ k * a + 1)) ∧
      ∀ i, Δ.coeff i ≠ 0 → 2 * |i| ≤ (n : ℤ) := by
  have hq : IsCoprime (n : ℤ) q := hL.2.choose_spec.1.isCoprime (by omega)
  obtain ⟨g, hg, htop⟩ := htop
  have hsym := coeff_neg_of_invert_eq hΔ.2.1
  have hg0 : 0 ≤ g := by
    have := hg.2 (show Δ.coeff (-g) ≠ 0 by rw [hsym, htop]; exact one_ne_zero)
    omega
  lift g to ℕ using hg0
  refine exists_isBergeParameter_and_degree_le hn hq ha hsym (sum_coeff_eq_one_of_eval₂ hΔ.2.2) hg
    htop (fun x => ?_) halt hA (gamma_eq_of_surgery hT (by omega) hM hL hh hΔ.1)
  have := hval x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
  omega

end FurtherProofs.LensSpaceIntegral
