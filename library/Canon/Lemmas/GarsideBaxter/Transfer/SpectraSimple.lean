/-
The eigenvalue series of the `L^+_{i,1}` on a simple module.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.DegreeHeight
import Canon.Lemmas.GarsideBaxter.Transfer.PrefundamentalPolynomial
import Canon.Lemmas.GarsideBaxter.Transfer.SeriesUnit
import Canon.Lemmas.GarsideBaxter.Transfer.SpectrumGeneric

/-!
# Eigenvalue series on a simple module

At a generic point, on a common eigenvector of weight `ω - ∑ ht_i α_i` in a simple module with
highest monomial `top`, the eigenvalue series of `L^+_{i,1}` is `c Q_i f_i`: it is a polynomial
times the series `f_i` of the top, its constant term does not vanish, and Baxter's relations turn
the eigenvalues of the fundamental modules into q-characters, whose behaviour at infinity gives
`deg Q_i = ht_i`.

## Main declarations

* `GarsideBaxter.Transfer.exists_baxterPolynomials_simple`.
-/

open Module Matrix QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open QuantumGroup.QuantumAffine.Borel (IsSimpleOfLWeight prefundamentalLWeight)
open scoped ModuleCat

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {e₀ : borel C q} {f₀ : QuantumLoop C q}
  {Θ : (Option I → ℕ) → TensorProduct ℂ (borel C q) (QuantumLoop C q)}

/-- **The eigenvalue series on a simple module are multiples of `Q_i f_i`, `deg Q_i = ht_i`.** -/
theorem exists_baxterPolynomials_simple (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hgcd : Finset.univ.gcd C.d = 1) (hq : ¬ IsOfFinOrder q) {h : ℂ} (hh : Complex.exp h = q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) {Ω : Type} [Field Ω] [Algebra ℂ Ω]
    (φ : MvPowerSeries I ℂ →ₐ[ℂ] Ω) {v : I → Ωˣ} (hvinj : Function.Injective (torusEval v))
    (hv : ∀ n : I → ℕ, ((∏ i, v i ^ C.toWeight (fun i => (n i : ℤ)) i : Ωˣ) : Ω) *
      ∏ i, φ (MvPowerSeries.X i) ^ n i = 1)
    (L : I → ℂˣ → ModuleCat.{0} (borel C q))
    (hL : ∀ i a, IsSimpleOfLWeight C q (L i a) (prefundamentalLWeight i a 1))
    {S : TypeOneModule C q} (hS : IsSimpleModule (QuantumAffine C q) S) {ω : I → ℤ}
    {top : I × ℂˣ →₀ ℤ} (htop : IsHighestMonomial C q S ω top) {y : I → ℤ} {ht : I → ℕ}
    (hht : ∀ j, ω j - y j = ∑ i, C.cartan j i * (ht i : ℤ)) {D : ℕ} (b : Basis (Fin D) ℂ S)
    {n : Type} [Fintype n] [DecidableEq n]
    (bz : Basis n ℂ (QuantumAffine.weightSpace C q S y))
    (μ : TypeOneModule C q → ℕ → Ω) (θ : I → PowerSeries Ω) (w : Fin D → Ω) (hw : w ≠ 0)
    (hz : ∀ z : I → ℤ, (LinearMap.toMatrix b b (cartanFactor C q h z S)).map (algebraMap ℂ Ω) *ᵥ
      w = algebraMap ℂ Ω (Complex.exp (-h * (weightPairing C z y : ℂ))) • w)
    (hθ : ∀ j m, (loweringSeries C b (twistedTrace C q Θ h (L j 1) S m)).map φ *ᵥ w =
      PowerSeries.coeff m (θ j) • w)
    (hμ : ∀ V m, evalTransferMatrix Θ h S hq b V v m *ᵥ w = μ V m • w)
    (hbl : ∃ u : n → Ω, u ≠ 0 ∧
      ∀ V m, (coefficientMatrix Θ h S hq bz V m).map (torusEval v) *ᵥ u = μ V m • u) :
    ∃ Q : I → Polynomial Ω, ∀ i, ((Q i).coeff 0 = 1 ∧ (Q i).natDegree = ht i) ∧
      ∃ c : Ω, c ≠ 0 ∧ θ i = PowerSeries.C c *
        ((Q i : PowerSeries Ω) * (baxterSeries C q top i).map (algebraMap ℂ Ω)) := by
  classical
  let _ : Algebra (MvPowerSeries I ℂ) Ω := φ.toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPowerSeries I ℂ) Ω :=
    IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  obtain ⟨⟨w₀, hw₀⟩, hw₀0, -⟩ := finrank_eq_one_iff'.1
    (finrank_weightSpace_highest hC hind hq (isTensorOfSimples_of_isSimpleModule S hS) htop)
  have hw0 : w₀ ≠ 0 := fun h0 => hw₀0 (Subtype.ext h0)
  -- polynomiality
  choose t ht0 _ ht1 _ _ _ using fun i => exists_top hC hind hq (hL i 1)
  have hP : ∀ i, ∃ P : Polynomial Ω,
      θ i = (baxterSeries C q top i).map (algebraMap ℂ Ω) * (P : PowerSeries Ω) := fun i => by
    obtain ⟨P, hP⟩ := exists_polynomial_eigen_prefundamental hC hind hq hΘ h (hL i 1) (ht0 i)
      (ht1 i) htop hw0 hw₀ (f := baxterSeries C q top i)
      (by rw [constantCoeff_baxterSeries]; exact one_ne_zero)
      (fun m => by simpa using
        thetaMode_prefundamental_top hC hind hgcd hq hh hΘ htop hw0 hw₀ (hL i 1) (ht1 i) m)
      b hw (hθ i)
    exact ⟨P, (PowerSeries.ext fun m => by rw [PowerSeries.coeff_mk]).trans hP⟩
  choose P hP using hP
  have hθ0 : ∀ i, PowerSeries.constantCoeff (θ i) ≠ 0 := fun i =>
    eigenvalue_ne_zero hC hind hq hΘ h (hL i 1) b φ.toRingHom hw
      ((hθ i 0).trans (by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]))
  have hP0 : ∀ i, (P i).coeff 0 = PowerSeries.constantCoeff (θ i) := fun i => by
    rw [hP, map_mul, Polynomial.constantCoeff_coe, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_baxterSeries, map_one, one_mul]
  -- the degree, from the fundamental module at the node
  have hdeg : ∀ l, (P l).natDegree = ht l := fun l => by
    obtain ⟨V, hV⟩ := exists_fundamental hq hC l 1
    obtain ⟨u, hu, hueig⟩ := hbl
    refine natDegree_eq_height hC hind hgcd hq hh hΘ hV hS htop hvinj hht bz hu (hueig V)
      (fun i h0 => hθ0 i (by rw [← hP0, h0, Polynomial.coeff_zero])) ?_
    rw [spectrumSeries_eq_sum hC hh top hht v (fun j => (hP j).trans (mul_comm _ _)) V]
    exact tq_eigen hC hind hq
      ((isNodeSystem_of_isNodeZeroPair hC hind hq (rMatrix_nodePair hΘ)).detectsLowering hq)
        hΘ _ L hL φ hv hw hz hθ
      V (hμ V) hθ0
  refine ⟨fun i => Polynomial.C (PowerSeries.constantCoeff (θ i))⁻¹ * P i, fun i => ⟨⟨?_, ?_⟩,
    _, hθ0 i, ?_⟩⟩
  · rw [Polynomial.coeff_C_mul, hP0, inv_mul_cancel₀ (hθ0 i)]
  · rw [Polynomial.natDegree_C_mul (inv_ne_zero (hθ0 i)), hdeg]
  · rw [Polynomial.coe_mul, Polynomial.coe_C, ← mul_assoc, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ (hθ0 i), map_one, one_mul, mul_comm, ← hP]

end GarsideBaxter.Transfer
