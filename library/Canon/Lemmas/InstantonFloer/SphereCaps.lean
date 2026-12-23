/-
Caps in the sphere of unit quaternions.
-/
import Canon.Lemmas.InstantonFloer.CylinderData

/-!
# Two caps

The caps of the 3-sphere around its two poles are embedded closed balls.

## Main result

* `exists_embedding_cap`
-/

open SingularInstanton
open scoped Quaternion ContDiff

namespace Supplements.InstantonFamilies

/-- **Caps.**  The unit quaternions whose real part is at least one half, and those where it is at
most minus one half, are the images of the closed unit ball of `ℝ³` under smooth maps into the
sphere that embed it. -/
theorem exists_embedding_cap (i : Fin 2) : ∃ φ : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ],
    (ContDiff ℝ ∞ φ ∧ ∀ p, ‖φ p‖ = 1) ∧
      (∀ p ∈ Metric.closedBall 0 1, Function.Injective (fderiv ℝ φ p)) ∧
      (Metric.closedBall 0 1).InjOn φ ∧
      {x : ℍ[ℝ] | ‖x‖ = 1 ∧ 1 / 2 ≤ (![1, -1] : Fin 2 → ℝ) i * x.re} =
        φ '' Metric.closedBall 0 1 := by
  set e : ℝ := (![1, -1] : Fin 2 → ℝ) i
  have he : e * e = 1 := by fin_cases i <;> simp [e]
  have he' (r : ℝ) : e * (e * r) = r := by rw [← mul_assoc, he, one_mul]
  let q (p : EuclideanSpace ℝ (Fin 3)) : ℝ := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2
  have hq0 (p) : 0 < 3 + q p := by positivity
  have hqn (p) : ‖p‖ ^ 2 = q p := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, q]
  let a (p : EuclideanSpace ℝ (Fin 3)) : ℝ := 2 * √3 / (3 + q p)
  let φ (p : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] :=
    toQuaternion (WithLp.toLp 2 ![e * ((3 - q p) / (3 + q p)), a p * p 0, a p * p 1, a p * p 2])
  -- the inverse stereographic projection `φ` has a smooth left inverse
  let ψ (x : ℍ[ℝ]) : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![√3 / (1 + e * x.re) * x.imI, √3 / (1 + e * x.re) * x.imJ,
      √3 / (1 + e * x.re) * x.imK]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hre (p) : e * (φ p).re = (3 - q p) / (3 + q p) := he' _
  have hre' (p) : 1 + e * (φ p).re = 6 / (3 + q p) := by
    have := (hq0 p).ne'
    rw [hre]
    field_simp
    ring
  have hL (L : ℍ[ℝ] →ₗ[ℝ] ℝ) : Differentiable ℝ L := L.toContinuousLinearMap.differentiable
  have hψ (x : ℍ[ℝ]) (hx : 1 + e * x.re ≠ 0) : DifferentiableAt ℝ ψ x := by
    have h1 : DifferentiableAt ℝ (fun x : ℍ[ℝ] => x.re) x :=
      hL ⟨⟨fun x => x.re, fun _ _ => rfl⟩, fun _ _ => rfl⟩ x
    have h0 : DifferentiableAt ℝ (fun x : ℍ[ℝ] => √3 / (1 + e * x.re)) x := by
      fun_prop (disch := exact hx)
    refine differentiableAt_euclidean.2 fun k => ?_
    fin_cases k
    exacts [h0.mul (hL ⟨⟨fun x => x.imI, fun _ _ => rfl⟩, fun _ _ => rfl⟩ x),
      h0.mul (hL ⟨⟨fun x => x.imJ, fun _ _ => rfl⟩, fun _ _ => rfl⟩ x),
      h0.mul (hL ⟨⟨fun x => x.imK, fun _ _ => rfl⟩, fun _ _ => rfl⟩ x)]
  have hφψ (p) : ψ (φ p) = p := by
    have h1 := (hq0 p).ne'
    have h2 : √3 / (1 + e * (φ p).re) * a p = 1 := by
      rw [hre']
      simp only [a]
      field_simp
      rw [h3]
      norm_num
    refine PiLp.ext fun k => ?_
    have h4 (r : ℝ) : √3 / (1 + e * (φ p).re) * (a p * r) = r := by rw [← mul_assoc, h2, one_mul]
    fin_cases k
    exacts [h4 _, h4 _, h4 _]
  have hφ : ContDiff ℝ ∞ φ := by
    have hp (k : Fin 3) : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p k := by fun_prop
    have h1 : ContDiff ℝ ∞ q := (((hp 0).pow 2).add ((hp 1).pow 2)).add ((hp 2).pow 2)
    have h2 : ContDiff ℝ ∞ a :=
      contDiff_const.div (contDiff_const.add h1) fun p => (hq0 p).ne'
    refine contDiff_toQuaternion.comp (contDiff_euclidean.2 fun k => ?_)
    fin_cases k
    exacts [contDiff_const.mul ((contDiff_const.sub h1).div (contDiff_const.add h1) fun p =>
      (hq0 p).ne'), h2.mul (hp 0), h2.mul (hp 1), h2.mul (hp 2)]
  have hn (p) : ‖φ p‖ = 1 := by
    have h1 := (hq0 p).ne'
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_toQuaternion, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    change (e * ((3 - q p) / (3 + q p))) ^ 2 + (a p * p 0) ^ 2 + (a p * p 1) ^ 2 +
      (a p * p 2) ^ 2 = 1 ^ 2
    have h2 : a p ^ 2 = 12 / (3 + q p) ^ 2 := by
      simp only [a, div_pow, mul_pow, h3]
      norm_num
    have h4 : (e * ((3 - q p) / (3 + q p))) ^ 2 = (3 - q p) ^ 2 / (3 + q p) ^ 2 := by
      rw [mul_pow, sq e, he, one_mul, div_pow]
    rw [h4, mul_pow, mul_pow, mul_pow, h2]
    have h5 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = q p := rfl
    field_simp
    linear_combination 12 * h5
  refine ⟨φ, ⟨hφ, hn⟩, fun p _ => ?_, fun p _ p' _ h => ?_, ?_⟩
  · have h1 := (hψ (φ p) (by rw [hre']; have := hq0 p; positivity)).hasFDerivAt.comp p
      (hφ.differentiable (by simp) p).hasFDerivAt
    have h2 : ψ ∘ φ = id := funext hφψ
    rw [h2] at h1
    have h3 := h1.unique (hasFDerivAt_id p)
    exact Function.LeftInverse.injective (g := fderiv ℝ ψ (φ p)) fun v => congrArg (· v) h3
  · rw [← hφψ p, h, hφψ]
  · ext x
    constructor
    · rintro ⟨hx, hx'⟩
      have h0 : x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 = 1 := by
        rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hx, one_mul]
      have h1 : 0 < 1 + e * x.re := by linarith
      have h2 : (e * x.re) ^ 2 = x.re ^ 2 := by rw [mul_pow, sq e, he, one_mul]
      have h4 : q (ψ x) = 3 * (1 - e * x.re) / (1 + e * x.re) := by
        change (√3 / (1 + e * x.re) * x.imI) ^ 2 + (√3 / (1 + e * x.re) * x.imJ) ^ 2 +
          (√3 / (1 + e * x.re) * x.imK) ^ 2 = _
        simp only [mul_pow, div_pow, h3]
        field_simp
        linear_combination h0 + h2
      have h5 : 3 + q (ψ x) = 6 / (1 + e * x.re) := by
        rw [h4]
        field_simp
        ring
      have h6 : a (ψ x) * (√3 / (1 + e * x.re)) = 1 := by
        simp only [a, h5]
        field_simp
        rw [h3]
        norm_num
      have h7 (r : ℝ) : a (ψ x) * (√3 / (1 + e * x.re) * r) = r := by
        rw [← mul_assoc, h6, one_mul]
      refine ⟨ψ x, ?_, QuaternionAlgebra.ext ?_ (h7 _) (h7 _) (h7 _)⟩
      · rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), hqn, h4, div_le_one h1]
        linarith
      · change e * ((3 - q (ψ x)) / (3 + q (ψ x))) = x.re
        rw [← he' x.re, h5, h4]
        congr 1
        field_simp
        ring
    · rintro ⟨p, hp, rfl⟩
      refine ⟨hn p, ?_⟩
      rw [hre, div_le_div_iff₀ two_pos (hq0 p)]
      rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), hqn] at hp
      linarith

end Supplements.InstantonFamilies
