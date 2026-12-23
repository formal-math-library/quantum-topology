/-
The normalised transfer matrices of prefundamental modules are polynomial on simple modules.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.EigenPolynomial
import Canon.Lemmas.GarsideBaxter.Transfer.ModeTrace
import Canon.Lemmas.GarsideBaxter.Transfer.HighestMonomial
import Canon.Lemmas.GarsideBaxter.Transfer.Polynomiality

/-!
# The eigenvalues of `t_{L⁺}` on a simple module are a series times polynomials

For `L = L⁺_{i,a}` and a simple `S` with highest weight vector `w₀` the tensor `v ⊗ w₀` generates
`L ⊗ S` at every spectral point, so the modes divided by their eigenvalue series on `v ⊗ w₀`
vanish from some degree on; then so do the matrices of the transfer matrix divided by the same
series, and every eigenvalue series is this series times a polynomial.

## Main statements

* `GarsideBaxter.Transfer.exists_sum_smul_thetaMode_eq_zero`.
* `GarsideBaxter.Transfer.exists_polynomial_eigen_prefundamental`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open scoped ModuleCat

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
variable {e₀ : borel C q} {f₀ : QuantumLoop C q}
  {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q}
variable {L : ModuleCat.{0} (borel C q)} {i : I} {a : ℂˣ}

/-- **The modes divided by their series on the top tensor are polynomial** on `L⁺_{i,a} ⊗ S`. -/
theorem exists_sum_smul_thetaMode_eq_zero (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ)
    (hL : Borel.IsSimpleOfLWeight C q L (Borel.prefundamentalLWeight i a 1))
    {v : L} (hv0 : v ≠ 0) (hv : v ∈ Borel.weightSpace C q L 1) {S : TypeOneModule C q}
    [IsSimpleModule (QuantumAffine C q) S] {ω : I → ℤ} {top : I × ℂˣ →₀ ℤ}
    (hm : IsHighestMonomial C q S ω top) {w₀ : S} (hw0 : w₀ ≠ 0)
    (hw₀ : w₀ ∈ QuantumAffine.weightSpace C q S ω) {f : PowerSeries ℂ}
    (hf : PowerSeries.constantCoeff f ≠ 0)
    (hθ : ∀ m, thetaMode L S Θ m (v ⊗ₜ w₀) = PowerSeries.coeff m f • (v ⊗ₜ w₀)) :
    ∃ N : ℕ, ∀ m, N < m → ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
      PowerSeries.coeff p.1 f⁻¹ • thetaMode L S Θ p.2 = 0 := by
  have hline := (weightSpace_highest_eq_span hC hind hq hm hw0 hw₀).le
  have hbelow : ∀ y, QuantumAffine.weightSpace C q S y ≠ ⊥ →
      ∃ n : I → ℕ, ω - y = C.toWeight fun i => (n i : ℤ) := fun y hy => by
    obtain ⟨n, hn⟩ := hm.2.1 y hy
    exact ⟨n, funext fun j => by simp [hn, CartanDatum.toWeight, CartanDatum.simpleRoot, mul_comm]⟩
  obtain ⟨g, N, X, -, hg, hX, hθX⟩ :=
    exists_polynomialMode_prefundamental hC hind hq hΘ hL hv0 hv hw0 hw₀ hline hbelow
  obtain ⟨φ, hφ⟩ := (not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℂ v).1 hv0))
  obtain ⟨ψ, hψ⟩ := (not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℂ w₀).1 hw0))
  have hvw : v ⊗ₜ[ℂ] w₀ ≠ 0 := fun h => by
    simpa [hφ, hψ] using congrArg ((TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ TensorProduct.map φ ψ) h
  have hgf : PowerSeries.mk g = f := PowerSeries.ext fun m => by
    rw [PowerSeries.coeff_mk]
    exact smul_left_injective ℂ hvw ((hg m).symm.trans (hθ m))
  refine ⟨N, fun m hm => ?_⟩
  let φ := algebraMap ℂ (End ℂ (L ⊗[ℂ] S))
  have hmk : PowerSeries.mk (thetaMode L S Θ) = f.map φ * PowerSeries.mk X :=
    PowerSeries.ext fun k => by
      simp [PowerSeries.coeff_mul, hθX, ← hgf, φ, ← Algebra.smul_def]
  have h : PowerSeries.coeff m (f⁻¹.map φ * PowerSeries.mk (thetaMode L S Θ)) = X m := by
    rw [hmk, ← mul_assoc, ← map_mul, PowerSeries.inv_mul_cancel f hf, map_one, one_mul,
      PowerSeries.coeff_mk]
  rw [hX m hm] at h
  simpa [PowerSeries.coeff_mul, φ, ← Algebra.smul_def] using h

/-- **Polynomiality on a simple module**: every eigenvalue series of `t_{L⁺_{i,a}}` on `S` is the
series of `v ⊗ w₀` times a polynomial. -/
theorem exists_polynomial_eigen_prefundamental (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) (h : ℂ)
    (hL : Borel.IsSimpleOfLWeight C q L (Borel.prefundamentalLWeight i a 1))
    {v : L} (hv0 : v ≠ 0) (hv : v ∈ Borel.weightSpace C q L 1) {S : TypeOneModule C q}
    [IsSimpleModule (QuantumAffine C q) S] {ω : I → ℤ} {top : I × ℂˣ →₀ ℤ}
    (hm : IsHighestMonomial C q S ω top) {w₀ : S} (hw0 : w₀ ≠ 0)
    (hw₀ : w₀ ∈ QuantumAffine.weightSpace C q S ω) {f : PowerSeries ℂ}
    (hf : PowerSeries.constantCoeff f ≠ 0)
    (hθ : ∀ m, thetaMode L S Θ m (v ⊗ₜ w₀) = PowerSeries.coeff m f • (v ⊗ₜ w₀))
    {D : ℕ} (b : Basis (Fin D) ℂ S) {Ω : Type*} [Field Ω] [Algebra (MvPowerSeries I ℂ) Ω]
    [Algebra ℂ Ω] [IsScalarTower ℂ (MvPowerSeries I ℂ) Ω] {w : Fin D → Ω} (hw : w ≠ 0)
    {μ : ℕ → Ω} (hμ : ∀ m, ((loweringSeries C b (twistedTrace C q Θ h L S m)).map
      (algebraMap (MvPowerSeries I ℂ) Ω)).mulVec w = μ m • w) :
    ∃ Q : Polynomial Ω,
      PowerSeries.mk μ = f.map (algebraMap ℂ Ω) * (Q : PowerSeries Ω) := by
  obtain ⟨N, hN⟩ := exists_sum_smul_thetaMode_eq_zero hC hind hq hΘ hL hv0 hv hm hw0 hw₀ hf hθ
  have htop : (⨆ μ, Borel.weightSpace C q L μ) = ⊤ := (Borel.IsSimpleOfLWeight.isCategoryO hC hind
    hq (Baxter.isRationalLWeight_prefundamentalLWeight i a) hL).1
  exact exists_polynomial_of_mulVec (fun m => (loweringSeries C b (twistedTrace C q Θ h L S m)))
    (PowerSeries.mul_inv_cancel f hf)
    (fun m hm => sum_smul_transferSeriesMatrix_eq_zero hC hq hΘ h htop S b _ _ _ (hN m hm)) hw hμ

end GarsideBaxter.Transfer
