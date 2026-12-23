/-
The map from the upper half-space to the hyperboloid.
-/
import Canon.Geometry.SpaceForm.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The upper half-space and the hyperboloid

The map `x ↦ (x₀, …, xₙ₋₁, (|x|² - 1) / 2, (|x|² + 1) / 2) / xₙ` sends the upper half-space of
`ℝⁿ⁺¹` onto the upper sheet of the hyperboloid in `ℝⁿ⁺²`. It pulls the Lorentz form back to the
Euclidean inner product divided by `xₙ²`.

* `Hyperbolic.toSheet`: the map.
* `Hyperbolic.bijOn_toSheet`: it is a bijection from the upper half-space to the upper sheet.
* `Hyperbolic.lorentzForm_fderiv_toSheet`: the Lorentz form on the images of two tangent vectors.
-/

noncomputable section

namespace Hyperbolic

variable {n : ℕ}

/-- The map `x ↦ (x₀, …, xₙ₋₁, (|x|² - 1) / 2, (|x|² + 1) / 2) / xₙ` from `ℝⁿ⁺¹` to `ℝⁿ⁺²`. -/
def toSheet (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1 + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ)
    (fun i : Fin n => x i.castSucc / x (Fin.last n)) ((‖x‖ ^ 2 - 1) / (2 * x (Fin.last n))))
      ((‖x‖ ^ 2 + 1) / (2 * x (Fin.last n))))

/-- The last coordinate of the image is `(|x|² + 1) / (2 xₙ)`. -/
theorem toSheet_last (x : EuclideanSpace ℝ (Fin (n + 1))) :
    toSheet x (Fin.last (n + 1)) = (‖x‖ ^ 2 + 1) / (2 * x (Fin.last n)) := by
  simp [toSheet]

/-- The last coordinate but one of the image is `(|x|² - 1) / (2 xₙ)`. -/
theorem toSheet_castSucc_last (x : EuclideanSpace ℝ (Fin (n + 1))) :
    toSheet x (Fin.last n).castSucc = (‖x‖ ^ 2 - 1) / (2 * x (Fin.last n)) := by
  simp [toSheet]

/-- The other coordinates of the image are the quotients `xᵢ / xₙ`. -/
theorem toSheet_castSucc_castSucc (x : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    toSheet x i.castSucc.castSucc = x i.castSucc / x (Fin.last n) := by
  simp [toSheet]

/-- The squared norm is the sum of the squares of the horizontal coordinates and of the height. -/
theorem norm_sq_eq_sum_add_last_sq (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖x‖ ^ 2 = ∑ i : Fin n, x i.castSucc ^ 2 + x (Fin.last n) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]

/-- The map is a bijection from the upper half-space to the upper sheet of the hyperboloid. -/
theorem bijOn_toSheet :
    Set.BijOn toSheet {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 < x (Fin.last n)}
      (SpaceForm.upperSheet (n + 1)) := by
  refine ⟨fun x hx => ?_, fun x hx y hy h => ?_, fun y hy => ?_⟩
  · have hx' : 0 < x (Fin.last n) := hx
    refine ⟨?_, ?_⟩
    · rw [SpaceForm.lorentzForm_apply, Fin.sum_univ_castSucc, toSheet_last, toSheet_castSucc_last]
      simp only [toSheet_castSucc_castSucc, ← sq, div_pow, ← Finset.sum_div]
      have h := norm_sq_eq_sum_add_last_sq x
      field_simp
      nlinarith
    · rw [toSheet_last]
      positivity
  · have hx' : 0 < x (Fin.last n) := hx
    have hy' : 0 < y (Fin.last n) := hy
    have h1 : (x (Fin.last n))⁻¹ = (y (Fin.last n))⁻¹ := by
      have h2 : ∀ z : EuclideanSpace ℝ (Fin (n + 1)), 0 < z (Fin.last n) →
          (z (Fin.last n))⁻¹ = toSheet z (Fin.last (n + 1)) - toSheet z (Fin.last n).castSucc := by
        intro z hz
        rw [toSheet_last, toSheet_castSucc_last]
        field_simp
        ring
      rw [h2 x hx', h2 y hy', h]
    have h3 := inv_injective h1
    ext i
    induction i using Fin.lastCases with
    | last => exact h3
    | cast i =>
      have h4 := congrArg (fun z => z i.castSucc.castSucc) h
      simp only [toSheet_castSucc_castSucc, h3] at h4
      field_simp at h4
      exact h4
  · have hl : 0 < y (Fin.last (n + 1)) := hy.2
    have hs := hy.1
    rw [SpaceForm.lorentzForm_apply, Fin.sum_univ_castSucc] at hs
    simp only [← sq] at hs
    have h0 : 0 ≤ ∑ i : Fin n, y i.castSucc.castSucc ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hlt : 0 < y (Fin.last (n + 1)) - y (Fin.last n).castSucc := by nlinarith
    obtain ⟨h, hp, hh⟩ : ∃ h : ℝ, 0 < h ∧
        h * (y (Fin.last (n + 1)) - y (Fin.last n).castSucc) = 1 :=
      ⟨_, inv_pos.2 hlt, inv_mul_cancel₀ hlt.ne'⟩
    obtain ⟨x, hx, hx'⟩ : ∃ x : EuclideanSpace ℝ (Fin (n + 1)), x (Fin.last n) = h ∧
        ∀ i : Fin n, x i.castSucc = h * y i.castSucc.castSucc :=
      ⟨WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin n => h * y i.castSucc.castSucc) h),
        by simp, by simp⟩
    have hn : ‖x‖ ^ 2 = h * (y (Fin.last (n + 1)) + y (Fin.last n).castSucc) := by
      rw [norm_sq_eq_sum_add_last_sq, hx]
      simp only [hx', mul_pow, ← Finset.mul_sum]
      linear_combination h ^ 2 * hs + h * (y (Fin.last (n + 1)) + y (Fin.last n).castSucc) * hh
    refine ⟨x, hp.trans_eq hx.symm, ?_⟩
    ext i
    induction i using Fin.lastCases with
    | last =>
      rw [toSheet_last, hn, hx]
      field_simp
      linear_combination -hh
    | cast i =>
      induction i using Fin.lastCases with
      | last =>
        rw [toSheet_castSucc_last, hn, hx]
        field_simp
        linear_combination hh
      | cast i =>
        rw [toSheet_castSucc_castSucc, hx, hx']
        field_simp

/-- The map is differentiable off the boundary hyperplane. -/
theorem differentiableAt_toSheet {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x (Fin.last n) ≠ 0) :
    DifferentiableAt ℝ toSheet x := by
  have h0 : ∀ i, ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y i) x := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin (n + 1)) => ‖y‖ ^ 2) x :=
    (contDiff_norm_sq ℝ).contDiffAt
  refine ContDiffAt.differentiableAt (n := 1) (contDiffAt_euclidean.2 fun i => ?_) one_ne_zero
  induction i using Fin.lastCases with
  | last =>
    simp only [toSheet_last]
    exact (h1.add contDiffAt_const).div (contDiffAt_const.mul (h0 _)) (by simpa using hx)
  | cast i =>
    induction i using Fin.lastCases with
    | last =>
      simp only [toSheet_castSucc_last]
      exact (h1.sub contDiffAt_const).div (contDiffAt_const.mul (h0 _)) (by simpa using hx)
    | cast i =>
      simp only [toSheet_castSucc_castSucc]
      exact (h0 _).div (h0 _) hx

/-- The Lorentz form on the images of two tangent vectors at `x` is their Euclidean inner product,
divided by the square of the last coordinate of `x`. -/
theorem lorentzForm_fderiv_toSheet {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x (Fin.last n) ≠ 0)
    (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    SpaceForm.lorentzForm (n + 1) (fderiv ℝ toSheet x u) (fderiv ℝ toSheet x v) =
      inner ℝ u v / x (Fin.last n) ^ 2 := by
  have hf := differentiableAt_toSheet hx
  have hl : ∀ w : EuclideanSpace ℝ (Fin (n + 1)), HasDerivAt (fun t : ℝ => x + t • w) w 0 :=
    fun w => by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have hi : ∀ (w : EuclideanSpace ℝ (Fin (n + 1))) i,
      HasDerivAt (fun t : ℝ => (x + t • w) i) (w i) 0 := fun w i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 (hl w)
  have hn : ∀ w : EuclideanSpace ℝ (Fin (n + 1)),
      HasDerivAt (fun t : ℝ => ‖x + t • w‖ ^ 2) (2 * inner ℝ x w) 0 := fun w => by
    simpa using (hl w).norm_sq
  have key : ∀ (w : EuclideanSpace ℝ (Fin (n + 1))) i,
      HasDerivAt (fun t : ℝ => toSheet (x + t • w) i) ((fderiv ℝ toSheet x w) i) 0 := by
    intro w i
    have h : HasFDerivAt toSheet (fderiv ℝ toSheet x) (x + (0 : ℝ) • w) := by
      simpa using hf.hasFDerivAt
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0
      (h.comp_hasDerivAt 0 (hl w))
  have h1 : ∀ (w : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n),
      (fderiv ℝ toSheet x w) i.castSucc.castSucc =
        (w i.castSucc * x (Fin.last n) - x i.castSucc * w (Fin.last n)) /
          x (Fin.last n) ^ 2 := by
    intro w i
    have h := key w i.castSucc.castSucc
    simp only [toSheet_castSucc_castSucc] at h
    refine h.unique ?_
    simpa using (hi w i.castSucc).fun_div (hi w (Fin.last n)) (by simpa using hx)
  have h2 : ∀ w : EuclideanSpace ℝ (Fin (n + 1)), (fderiv ℝ toSheet x w) (Fin.last n).castSucc =
      (2 * inner ℝ x w * (2 * x (Fin.last n)) - (‖x‖ ^ 2 - 1) * (2 * w (Fin.last n))) /
        (2 * x (Fin.last n)) ^ 2 := by
    intro w
    have h := key w (Fin.last n).castSucc
    simp only [toSheet_castSucc_last] at h
    refine h.unique ?_
    simpa using ((hn w).sub_const 1).fun_div ((hi w (Fin.last n)).const_mul 2)
      (by simpa using hx)
  have h3 : ∀ w : EuclideanSpace ℝ (Fin (n + 1)), (fderiv ℝ toSheet x w) (Fin.last (n + 1)) =
      (2 * inner ℝ x w * (2 * x (Fin.last n)) - (‖x‖ ^ 2 + 1) * (2 * w (Fin.last n))) /
        (2 * x (Fin.last n)) ^ 2 := by
    intro w
    have h := key w (Fin.last (n + 1))
    simp only [toSheet_last] at h
    refine h.unique ?_
    simpa using ((hn w).add_const 1).fun_div ((hi w (Fin.last n)).const_mul 2)
      (by simpa using hx)
  rw [SpaceForm.lorentzForm_apply, Fin.sum_univ_castSucc]
  simp only [h1, h2, h3, norm_sq_eq_sum_add_last_sq, PiLp.inner_apply, Fin.sum_univ_castSucc,
    RCLike.inner_apply, conj_trivial]
  have hs : ∑ i : Fin n,
      (u i.castSucc * x (Fin.last n) - x i.castSucc * u (Fin.last n)) / x (Fin.last n) ^ 2 *
        ((v i.castSucc * x (Fin.last n) - x i.castSucc * v (Fin.last n)) /
          x (Fin.last n) ^ 2) =
      (x (Fin.last n) ^ 2 * ∑ i : Fin n, v i.castSucc * u i.castSucc -
        x (Fin.last n) * v (Fin.last n) * ∑ i : Fin n, u i.castSucc * x i.castSucc -
        x (Fin.last n) * u (Fin.last n) * ∑ i : Fin n, v i.castSucc * x i.castSucc +
        u (Fin.last n) * v (Fin.last n) * ∑ i : Fin n, x i.castSucc ^ 2) /
          x (Fin.last n) ^ 4 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by
      field_simp
      ring
  rw [hs]
  field_simp
  ring

end Hyperbolic

end
