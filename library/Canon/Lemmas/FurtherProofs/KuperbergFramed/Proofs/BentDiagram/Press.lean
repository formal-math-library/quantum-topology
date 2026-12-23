/-
Space pressed into a ball which keeps the two sides of the flat surface of a bend.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Compressor
import Canon.Bridge.Proofs.Heegaard.Stable.TubeModel

/-!
# Space pressed into a ball

The surface which is bent is flat in the coordinates of a bend: it is the zero set of
`x³ / 3 + x + y² - w²`. Space is pressed into a ball along rays in coordinates of which this
function is one. So the ball about which the bend happens stays fixed, and each side of the surface
goes into itself.

## Main results

* `FurtherProofs.KuperbergFramed.exists_press`.
-/

open Set Function Canon.BirthModel
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- Coordinates in which the function of the flat surface is one, up to a constant. -/
def pressCoord : Space ≃ₘ⟮𝓡 3, 𝓡 3⟯ Space where
  toFun p := !₂[flat 1 (-1) p / 2200, p 1 / 4, p 2 / 4]
  invFun q := !₂[cubicRoot (2200 * q 0 - (4 * q 1) ^ 2 + (4 * q 2) ^ 2), 4 * q 1, 4 * q 2]
  left_inv p := by
    have h : 2200 * (flat 1 (-1) p / 2200) - (4 * (p 1 / 4)) ^ 2 + (4 * (p 2 / 4)) ^ 2 =
        p 0 ^ 3 / 3 + p 0 := by
      simp only [flat]
      ring
    refine PiLp.ext fun i => ?_
    fin_cases i
    · exact (congrArg cubicRoot h).trans (cubicRoot_eq (p 0))
    · exact mul_div_cancel₀ _ (by norm_num)
    · exact mul_div_cancel₀ _ (by norm_num)
  right_inv q := by
    refine PiLp.ext fun i => ?_
    fin_cases i
    · simp [flat, cubicRoot_spec]
      ring
    · exact mul_div_cancel_left₀ _ (by norm_num)
    · exact mul_div_cancel_left₀ _ (by norm_num)
  contMDiff_toFun := by
    refine ContDiff.contMDiff (contDiff_piLp' 2 fun i => ?_)
    have := contDiff_flat 1 (-1)
    fin_cases i <;> simp <;> fun_prop
  contMDiff_invFun := by
    refine ContDiff.contMDiff (contDiff_piLp' 2 fun i => ?_)
    have := contDiff_cubicRoot
    fin_cases i <;> simp <;> fun_prop

theorem pressCoord_apply (p : Space) :
    pressCoord p = !₂[flat 1 (-1) p / 2200, p 1 / 4, p 2 / 4] :=
  rfl

private theorem norm_sq (p : Space) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

theorem norm_pressCoord_sq (p : Space) :
    ‖pressCoord p‖ ^ 2 = (flat 1 (-1) p / 2200) ^ 2 + (p 1 / 4) ^ 2 + (p 2 / 4) ^ 2 := by
  rw [norm_sq, pressCoord_apply]
  rfl

/-- The coordinates carry the ball of the bend into a ball. -/
theorem norm_pressCoord_le {p : Space} (hp : ‖p‖ ≤ 46) : ‖pressCoord p‖ ≤ 20 := by
  have h2 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≤ 2116 := by
    rw [← norm_sq]
    nlinarith [norm_nonneg p]
  have h0 : |p 0| ≤ 46 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)])
    (by norm_num)
  have h3 : |flat 1 (-1) p| ≤ 34610 := by
    have h : |p 0 ^ 3| ≤ 97336 := by
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) h0 3).trans (by norm_num)
    rw [abs_le] at h h0 ⊢
    simp only [flat]
    constructor <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
  have h4 : (flat 1 (-1) p / 2200) ^ 2 ≤ 248 := by
    rw [div_pow, ← sq_abs, div_le_iff₀ (by norm_num)]
    exact (pow_le_pow_left₀ (abs_nonneg _) h3 2).trans (by norm_num)
  refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
  rw [norm_pressCoord_sq]
  nlinarith [sq_nonneg (p 0)]

/-- A ball of the coordinates lies in the ball of the chart. -/
theorem norm_le_of_norm_pressCoord_lt {p : Space} (hp : ‖pressCoord p‖ < 21) : ‖p‖ ≤ 128 := by
  have h2 : (flat 1 (-1) p / 2200) ^ 2 + (p 1 / 4) ^ 2 + (p 2 / 4) ^ 2 < 441 := by
    rw [← norm_pressCoord_sq]
    nlinarith [norm_nonneg (pressCoord p)]
  have h12 : p 1 ^ 2 + p 2 ^ 2 < 7056 := by nlinarith [sq_nonneg (flat 1 (-1) p / 2200)]
  have h3 : |flat 1 (-1) p / 2200| < 21 :=
    abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (p 1 / 4), sq_nonneg (p 2 / 4)]) (by norm_num)
  have h0 : |p 0| < 60 := by
    rw [abs_lt] at h3 ⊢
    simp only [flat] at h3
    constructor <;> by_contra! hge
    · have := strictMono_cubic.monotone hge
      norm_num at this
      nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
    · have := strictMono_cubic.monotone hge
      norm_num at this
      nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
  have : p 0 ^ 2 < 3600 := by nlinarith [sq_abs (p 0), abs_nonneg (p 0)]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
  rw [norm_sq]
  linarith

/-- **Space is pressed into a ball**: the ball of the bend is fixed, and each side of the flat
surface goes into itself. -/
theorem exists_press : ∃ Ψ : Space → Space, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Ψ ∧ Injective Ψ ∧
    (∀ p, ‖Ψ p‖ ≤ 128) ∧ (∀ p, ‖p‖ ≤ 46 → Ψ p = p) ∧
    ∀ p, SignType.sign (flat 1 (-1) (Ψ p)) = SignType.sign (flat 1 (-1) p) := by
  obtain ⟨C, hCi, hC, hC21, hCk, hC20⟩ := Bridge.Stable.exists_compressor (V := Space)
  refine ⟨fun p => pressCoord.symm (C (pressCoord p)), fun p => ?_,
    pressCoord.symm.injective.comp (hCi.comp pressCoord.injective), fun p => ?_, fun p hp => ?_,
    fun p => ?_⟩
  · exact IsLocalDiffeomorphAt.comp (𝓡 3) Space
      (IsLocalDiffeomorphAt.comp (𝓡 3) Space (pressCoord.isLocalDiffeomorph p) (hC _))
      (pressCoord.symm.isLocalDiffeomorph _)
  · refine norm_le_of_norm_pressCoord_lt ?_
    rw [pressCoord.apply_symm_apply]
    exact hC21 _
  · show pressCoord.symm (C (pressCoord p)) = p
    rw [hC20 _ (norm_pressCoord_le hp), pressCoord.symm_apply_apply]
  · obtain ⟨k, hk, hkp⟩ := hCk (pressCoord p)
    set q := pressCoord.symm (C (pressCoord p)) with hq
    have h1 : pressCoord q = k • pressCoord p := by rw [hq, pressCoord.apply_symm_apply, hkp]
    have h2 : flat 1 (-1) q / 2200 = k * (flat 1 (-1) p / 2200) := congrArg (· 0) h1
    have h3 : flat 1 (-1) q = k * flat 1 (-1) p := by linarith
    show SignType.sign (flat 1 (-1) q) = _
    rw [h3, sign_mul, sign_pos hk, one_mul]

end FurtherProofs.KuperbergFramed

end
