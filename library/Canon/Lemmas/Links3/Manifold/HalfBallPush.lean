/-
An embedding of the half-space onto the complement of the unit half-ball.
-/
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Pushing the half-space out of the unit half-ball

## Main definitions and results

* `Published3.HalfSpace.pushUp`: the half-space is pushed up over the unit half-ball.
* `Published3.HalfSpace.range_pushUp`: its image is the complement of the open half-ball.
-/

open Function Metric Set

noncomputable section

namespace Published3.HalfSpace

/-- The height of the unit hemisphere over a point, which is zero outside the unit disc. -/
def capHeight (x : EuclideanSpace ℝ (Fin 3)) : ℝ := √(1 - (x 1 ^ 2 + x 2 ^ 2))

theorem capHeight_nonneg (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ capHeight x := Real.sqrt_nonneg _

theorem capHeight_le_one (x : EuclideanSpace ℝ (Fin 3)) : capHeight x ≤ 1 :=
  Real.sqrt_le_one.2 (sub_le_self _ (by positivity))

/-- The points outside the open half-ball are those above the hemisphere. -/
theorem one_le_norm_iff (x : EuclideanHalfSpace 3) : 1 ≤ ‖x.1‖ ↔ capHeight x.1 ≤ x.1 0 := by
  rw [capHeight, Real.sqrt_le_left x.2, EuclideanSpace.norm_eq, Real.one_le_sqrt,
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  constructor <;> intro h <;> linarith

/-- The half-space is pushed up over the unit half-ball.  Points of height at least three stay where
they are. -/
def pushUp (x : EuclideanHalfSpace 3) : EuclideanHalfSpace 3 :=
  ⟨!₂[x.1 0 + capHeight x.1 * max 0 (1 - x.1 0 / 3), x.1 1, x.1 2],
    add_nonneg x.2 (mul_nonneg (capHeight_nonneg _) (le_max_left _ _))⟩

theorem continuous_pushUp : Continuous pushUp := by
  refine Continuous.subtype_mk ?_ _
  unfold capHeight
  fun_prop

/-- The new height grows with the old one. -/
theorem strictMono_add_mul_max {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    StrictMono fun s : ℝ => s + c * max 0 (1 - s / 3) := fun a b hab => by
  have h2 : max 0 (1 - a / 3) ≤ max 0 (1 - b / 3) + (b - a) / 3 :=
    max_le (add_nonneg (le_max_left _ _) (by linarith))
      (by linarith [le_max_right 0 (1 - b / 3)])
  have h3 := mul_le_mul_of_nonneg_left h2 h0
  have h4 := mul_le_of_le_one_left (sub_nonneg.2 hab.le) h1
  change a + c * max 0 (1 - a / 3) < b + c * max 0 (1 - b / 3)
  linarith

theorem pushUp_injective : Injective pushUp := by
  intro x y h
  have h1 : x.1 1 = y.1 1 := show (pushUp x).1 1 = (pushUp y).1 1 by rw [h]
  have h2 : x.1 2 = y.1 2 := show (pushUp x).1 2 = (pushUp y).1 2 by rw [h]
  have h0 : x.1 0 + capHeight x.1 * max 0 (1 - x.1 0 / 3) =
      y.1 0 + capHeight y.1 * max 0 (1 - y.1 0 / 3) :=
    show (pushUp x).1 0 = (pushUp y).1 0 by rw [h]
  rw [show capHeight x.1 = capHeight y.1 by rw [capHeight, capHeight, h1, h2]] at h0
  have h3 := (strictMono_add_mul_max (capHeight_nonneg y.1) (capHeight_le_one y.1)).injective h0
  ext i
  fin_cases i
  exacts [h3, h1, h2]

/-- The half-space is pushed onto the complement of the open half-ball. -/
theorem range_pushUp : range pushUp = {x | 1 ≤ ‖x.1‖} := by
  ext y
  rw [mem_ofPred_eq, one_le_norm_iff]
  constructor
  · rintro ⟨x, rfl⟩
    change capHeight x.1 ≤ x.1 0 + capHeight x.1 * max 0 (1 - x.1 0 / 3)
    have h1 := mul_le_mul_of_nonneg_left (le_max_right 0 (1 - x.1 0 / 3)) (capHeight_nonneg x.1)
    have h2 := mul_le_of_le_one_left x.2 (capHeight_le_one x.1)
    have h3 := x.2
    linarith
  · intro h
    have h1 := capHeight_le_one y.1
    have h2 : 0 < 1 - capHeight y.1 / 3 := by linarith
    rcases le_total 3 (y.1 0) with h3 | h3
    · refine ⟨y, Subtype.ext ?_⟩
      ext i
      fin_cases i
      · change y.1 0 + capHeight y.1 * max 0 (1 - y.1 0 / 3) = y.1 0
        rw [max_eq_left (by linarith), mul_zero, add_zero]
      · rfl
      · rfl
    · refine ⟨⟨!₂[(y.1 0 - capHeight y.1) / (1 - capHeight y.1 / 3), y.1 1, y.1 2],
        div_nonneg (sub_nonneg.2 h) h2.le⟩, Subtype.ext ?_⟩
      ext i
      fin_cases i
      · change (y.1 0 - capHeight y.1) / (1 - capHeight y.1 / 3) + capHeight y.1 *
          max 0 (1 - (y.1 0 - capHeight y.1) / (1 - capHeight y.1 / 3) / 3) = y.1 0
        have h4 : (y.1 0 - capHeight y.1) / (1 - capHeight y.1 / 3) ≤ 3 := by
          rw [div_le_iff₀ h2]
          linarith
        rw [max_eq_right (by linarith)]
        linear_combination div_mul_cancel₀ (y.1 0 - capHeight y.1) h2.ne'
      · rfl
      · rfl

/-- Off a compact set nothing is moved. -/
theorem exists_isCompact_pushUp : ∃ L : Set (EuclideanHalfSpace 3), IsCompact L ∧
    ∀ x ∉ L, pushUp x = x := by
  have h : Topology.IsClosedEmbedding
      (Subtype.val : EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3)) :=
    (isClosed_le continuous_const
      (EuclideanSpace.proj (0 : Fin 3)).continuous).isClosedEmbedding_subtypeVal
  refine ⟨_, h.isCompact_preimage (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4),
    fun x hx => Subtype.ext ?_⟩
  have h1 : capHeight x.1 * max 0 (1 - x.1 0 / 3) = 0 := by
    rw [mul_eq_zero]
    by_contra! hne
    refine hx (mem_closedBall_zero_iff.2 ?_)
    have h2 : 0 < 1 - (x.1 1 ^ 2 + x.1 2 ^ 2) := Real.sqrt_ne_zero'.1 hne.1
    have h3 : 0 < 1 - x.1 0 / 3 := by
      by_contra! h3
      exact hne.2 (max_eq_left h3)
    have h4 : x.1 0 ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ x.2 (by linarith) 2
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num), Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith
  ext i
  fin_cases i
  · change x.1 0 + capHeight x.1 * max 0 (1 - x.1 0 / 3) = x.1 0
    rw [h1, add_zero]
  · rfl
  · rfl

end Published3.HalfSpace
