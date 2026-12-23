import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Surface
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Matrix.PosDef

/-!
# Holomorphic functions with skew-Hermitian periods

On a closed Riemann surface a holomorphic matrix function on the universal cover whose periods,
twisted by unitary matrices, are skew-Hermitian is constant: the norm of its Hermitian part descends
to the surface and has a maximum there.

## Main results

* `QuantumRep.SUn.exists_eq_of_skewHermitian_periods`
-/

open Complex FlatConnection LowDimensionalTopology.TwistedHodge Matrix Set UpperHalfPlane
open scoped ComplexConjugate ComplexOrder MatrixGroups

noncomputable section

namespace QuantumRep.SUn

/-- A holomorphic function with a maximum of its real part has constant real part. -/
private theorem re_eq_of_isMaxOn {U : Set ℂ} (hU : IsOpen U) (hU' : IsPreconnected U) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ U) {w : ℂ} (hw : w ∈ U) (hm : ∀ z ∈ U, (φ z).re ≤ (φ w).re) {z : ℂ}
    (hz : z ∈ U) : (φ z).re = (φ w).re := by
  have h := norm_eqOn_of_isPreconnected_of_isMaxOn (f := fun z => exp (φ z)) hU' hU hφ.cexp hw
    (fun z hz => by simpa [norm_exp] using hm z hz) hz
  simpa [norm_exp] using h

/-- A holomorphic matrix function with constant Hermitian part is constant. -/
private theorem eq_of_add_star_eq {U : Set ℂ} (hU : IsOpen U) (hU' : IsPreconnected U) {n : ℕ}
    {α : ℂ → Matrix (Fin n) (Fin n) ℂ} (hα : ∀ i j, DifferentiableOn ℂ (fun z => α z i j) U)
    {A : Matrix (Fin n) (Fin n) ℂ} (h : ∀ z ∈ U, α z + star (α z) = A) {z w : ℂ} (hz : z ∈ U)
    (hw : w ∈ U) : α z = α w := by
  ext i j
  refine hU.is_const_of_deriv_eq_zero hU' (hα i j) (fun y hy => ?_) hz hw
  have h1 := ((hα i j y hy).differentiableAt (hU.mem_nhds hy)).hasDerivAt
  have h2 := ((hα j i y hy).differentiableAt (hU.mem_nhds hy)).hasDerivAt
  have h3 := (h1.hasFDerivAt.restrictScalars ℝ).add
    ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp y (h2.hasFDerivAt.restrictScalars ℝ))
  have h4 : HasFDerivAt (fun w => α w i j + conj (α w j i)) (0 : ℂ →L[ℝ] ℂ) y :=
    (hasFDerivAt_const (A i j) y).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hy) fun w hw => congrFun (congrFun (h w hw) i) j)
  have h5 := h3.unique h4
  have h6 := congrArg (fun T : ℂ →L[ℝ] ℂ => T 1) h5
  have h7 := congrArg (fun T : ℂ →L[ℝ] ℂ => T Complex.I) h5
  simp only [_root_.add_apply, ContinuousLinearMap.coe_restrictScalars', conjCLE_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul,
    _root_.zero_apply, map_mul, ContinuousLinearEquiv.coe_coe, conj_I] at h6 h7
  simp only [Pi.zero_apply]
  linear_combination (1 / 2 : ℂ) * h6 - Complex.I / 2 * h7 + (deriv (fun z => α z i j) y -
    conj (deriv (fun z => α z j i) y)) / 2 * I_mul_I

/-- **Real periods.**  A holomorphic matrix function whose periods, twisted by unitary matrices, are
skew-Hermitian is constant. -/
theorem exists_eq_of_skewHermitian_periods {g n : ℕ} (hg : 2 ≤ g)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    {R c : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ} (hR : ∀ x, R x ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hc : ∀ x, star (c x) = -c x) {α : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hα : ∀ i j, DifferentiableOn ℂ (fun z => α z i j) {z | 0 < z.im})
    (hp : ∀ (x : Fin g × Fin 2) (z : ℍ),
      α ((markedGenerator h x • z : ℍ) : ℂ) = c x + R x * α z * star (R x)) :
    ∃ a, ∀ z : ℍ, α z = a := by
  let U := upperHalfPlaneSet
  have hU : IsOpen U := isOpen_upperHalfPlaneSet
  have hU' : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  let β : ℂ → Matrix (Fin n) (Fin n) ℂ := fun z => α z + star (α z)
  let N : ℂ → ℝ := fun z => (Matrix.trace (β z * β z)).re
  -- the norm of the Hermitian part is a function on the surface
  obtain ⟨ι, hι, hpc⟩ := exists_surfaceHom hg hh
  have hN : ∀ γ, ∀ z ∈ U, N (moebius (ι γ) z) = N z := fun γ => by
    have hγ : γ ∈ Subgroup.closure (range PresentedGroup.of) := by
      rw [PresentedGroup.closure_range_of]
      trivial
    induction hγ using Subgroup.closure_induction with
    | mem γ hγ =>
      obtain ⟨x, rfl⟩ := hγ
      intro z hz
      lift z to ℍ using hz
      have h1 := mem_unitaryGroup_iff'.1 (hR x)
      have h2 : β ((markedGenerator h x • z : ℍ) : ℂ) = R x * β z * star (R x) := by
        simp only [β, hp, star_add, star_mul, star_star, hc]
        noncomm_ring
      simp only [N]
      rw [hι, moebius_coe, h2, show R x * β z * star (R x) * (R x * β z * star (R x)) =
        R x * (β z * (star (R x) * R x) * β z * star (R x)) by noncomm_ring, h1, trace_mul_comm,
        mul_assoc, h1, mul_one, mul_one]
    | one => exact fun z hz => by rw [map_one, moebius_one hz]
    | mul γ δ _ _ h1 h2 =>
      exact fun z hz => by rw [map_mul, moebius_mul _ _ hz, h1 _ (moebius_mem _ hz), h2 z hz]
    | inv γ _ h1 =>
      exact fun z hz => by
        rw [map_inv, ← h1 _ (moebius_mem _ hz), moebius_moebius_inv _ hz]
  have hcont : ContinuousOn N U := by
    have h1 : ContinuousOn α U := continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
      (hα i j).continuousOn
    have h2 : ContinuousOn β U := h1.add h1.star
    exact continuous_re.comp_continuousOn (continuous_id.matrix_trace.comp_continuousOn (h2.mul h2))
  -- so it has a maximum
  obtain ⟨w, hw, hm⟩ : ∃ w ∈ U, ∀ z ∈ U, N z ≤ N w := by
    obtain ⟨K, hK, hKU, hcov⟩ := hpc.2
    obtain ⟨w, hw, hm⟩ := hK.exists_isMaxOn
      ((hcov _ UpperHalfPlane.I.im_pos).elim fun _ h => ⟨_, h⟩) (hcont.mono hKU)
    refine ⟨w, hKU hw, fun z hz => ?_⟩
    obtain ⟨γ, hγ⟩ := hcov z hz
    rw [← hN γ z hz]
    exact hm hγ
  -- the Hermitian part is constant, by the maximum principle for its part along the largest value
  have hβ : ∀ z, star (β z) = β z := fun z => by simp only [β, star_add, star_star, add_comm]
  let φ : ℂ → ℂ := fun z => Matrix.trace (β w * α z)
  have hφ : DifferentiableOn ℂ φ U := by
    simp only [φ, Matrix.trace, diag, mul_apply]
    exact .fun_sum fun i _ => .fun_sum fun j _ => (hα j i).const_mul _
  have h1 : ∀ z, (Matrix.trace (β w * β z)).re = 2 * (φ z).re := fun z => by
    have h2 : Matrix.trace (β w * star (α z)) = star (φ z) := by
      simp only [φ]
      rw [← trace_conjTranspose, ← star_eq_conjTranspose, star_mul, hβ, trace_mul_comm]
    rw [show Matrix.trace (β w * β z) = φ z + star (φ z) by rw [← h2, ← trace_add, ← mul_add]]
    simp [two_mul]
  have h2 : ∀ z, 0 ≤ N z - 4 * (φ z).re + N w ∧ (N z - 4 * (φ z).re + N w = 0 → β z = β w) :=
    fun z => by
      let D := β z - β w
      have h3 : Dᴴ = D := by rw [← star_eq_conjTranspose, star_sub, hβ, hβ]
      have h4 : (Matrix.trace (Dᴴ * D)).re = N z - 4 * (φ z).re + N w := by
        rw [h3, mul_sub, sub_mul, sub_mul, trace_sub, trace_sub, trace_sub,
          trace_mul_comm (β z) (β w)]
        simp only [sub_re, h1, N]
        ring
      have h5 := Complex.nonneg_iff.1 (posSemidef_conjTranspose_mul_self D).trace_nonneg
      rw [← h4]
      exact ⟨h5.1, fun h6 => sub_eq_zero.1 (trace_conjTranspose_mul_self_eq_zero_iff.1
        (Complex.ext h6 h5.2.symm))⟩
  have h3 : N w = 2 * (φ w).re := h1 w
  have h4 : ∀ z ∈ U, β z = β w := fun z hz => by
    have h5 := re_eq_of_isMaxOn hU hU' hφ hw (fun y hy => by linarith [(h2 y).1, hm y hy]) hz
    exact (h2 z).2 (le_antisymm (by linarith [hm z hz]) (h2 z).1)
  exact ⟨α w, fun z => eq_of_add_star_eq hU hU' hα h4 z.im_pos hw⟩

end QuantumRep.SUn
