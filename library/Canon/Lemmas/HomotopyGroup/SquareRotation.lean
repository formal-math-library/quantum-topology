import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Analysis.Normed.Module.Basic

/-!
# A quarter turn of the square is homotopic to the identity

`unitInterval.squareRotation` is a homotopy of the square `I × I` from the identity to the quarter
turn `(a, v) ↦ (v, 1 - a)`, through maps that preserve the boundary of the square.  It is used to
compare the two ways of suspending a loop in a space of loops.
-/

open scoped unitInterval Topology

noncomputable section

namespace unitInterval

/-- The linear map `w ↦ ((1 - s) w₁ + s w₂, -s w₁ + (1 - s) w₂)` of the plane: the identity at
`s = 0` and the quarter turn `(w₁, w₂) ↦ (w₂, -w₁)` at `s = 1`. -/
def shear (s : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - s) * w.1 + s * w.2, -s * w.1 + (1 - s) * w.2)

/-- The shear is jointly continuous in its parameter and its argument. -/
theorem continuous_shear : Continuous fun q : ℝ × (ℝ × ℝ) => shear q.1 q.2 := by
  unfold shear
  fun_prop

/-- The shear is injective: its determinant `(1 - s)² + s²` is positive. -/
theorem shear_eq_zero_iff (s : ℝ) (w : ℝ × ℝ) : shear s w = 0 ↔ w = 0 := by
  constructor
  · intro h
    have h1 : (1 - s) * w.1 + s * w.2 = 0 := congrArg Prod.fst h
    have h2 : -s * w.1 + (1 - s) * w.2 = 0 := congrArg Prod.snd h
    have hd : 0 < (1 - s) ^ 2 + s ^ 2 := by nlinarith [sq_nonneg (1 - s), sq_nonneg s, sq_nonneg (1 - 2 * s)]
    have e1 : ((1 - s) ^ 2 + s ^ 2) * w.1 = 0 := by linear_combination (1 - s) * h1 - s * h2
    have e2 : ((1 - s) ^ 2 + s ^ 2) * w.2 = 0 := by linear_combination s * h1 + (1 - s) * h2
    exact Prod.ext ((mul_eq_zero.1 e1).resolve_left hd.ne') ((mul_eq_zero.1 e2).resolve_left hd.ne')
  · rintro rfl
    simp [shear]

/-- The sheared vector rescaled to the sup-norm of the original one. -/
def turn (s : ℝ) (w : ℝ × ℝ) : ℝ × ℝ := (‖w‖ / ‖shear s w‖) • shear s w

/-- The rescaled shear preserves the sup-norm. -/
theorem norm_turn (s : ℝ) (w : ℝ × ℝ) : ‖turn s w‖ = ‖w‖ := by
  unfold turn
  by_cases h : w = 0
  · subst h; simp
  · have : ‖shear s w‖ ≠ 0 := fun h' => h ((shear_eq_zero_iff s w).1 (norm_eq_zero.1 h'))
    rw [norm_smul, norm_div, norm_norm, norm_norm, div_mul_cancel₀ _ this]

/-- At `s = 0` the rescaled shear is the identity. -/
theorem turn_zero (w : ℝ × ℝ) : turn 0 w = w := by
  unfold turn
  have : shear 0 w = w := by simp [shear]
  rw [this]
  by_cases h : w = 0
  · subst h; simp
  · rw [div_self (norm_ne_zero_iff.2 h), one_smul]

/-- At `s = 1` the rescaled shear is the quarter turn `(w₁, w₂) ↦ (w₂, -w₁)`. -/
theorem turn_one (w : ℝ × ℝ) : turn 1 w = (w.2, -w.1) := by
  unfold turn
  have : shear 1 w = (w.2, -w.1) := by simp [shear]
  rw [this]
  have hn : ‖(w.2, -w.1)‖ = ‖w‖ := by
    simp only [Prod.norm_def, norm_neg]
    exact max_comm _ _
  rw [hn]
  by_cases h : w = 0
  · subst h; simp; rfl
  · rw [div_self (norm_ne_zero_iff.2 h), one_smul]

/-- The rescaled shear is jointly continuous, also at the origin, where the rescaling factor is
not. -/
theorem continuous_turn : Continuous fun q : ℝ × (ℝ × ℝ) => turn q.1 q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s, w⟩
  by_cases h : w = 0
  · subst h
    have h0 : turn s 0 = 0 := by simp [turn]
    show ContinuousAt (fun q : ℝ × (ℝ × ℝ) => turn q.1 q.2) (s, 0)
    unfold ContinuousAt
    show Filter.Tendsto (fun q : ℝ × (ℝ × ℝ) => turn q.1 q.2) (𝓝 (s, 0)) (𝓝 (turn s 0))
    rw [h0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_turn]
    have : Continuous fun q : ℝ × (ℝ × ℝ) => ‖q.2‖ := by fun_prop
    have := this.tendsto (s, 0)
    simpa using this
  · have hne : ‖shear s w‖ ≠ 0 := fun h' => h ((shear_eq_zero_iff s w).1 (norm_eq_zero.1 h'))
    have hc := continuous_shear.continuousAt (x := (s, w))
    exact ((continuous_snd.norm.continuousAt).div hc.norm hne).smul hc


/-- The centred coordinates `(2a - 1, 2v - 1)` of a point of the square. -/
def centre (p : I × I) : ℝ × ℝ := (2 * (p.1 : ℝ) - 1, 2 * (p.2 : ℝ) - 1)

/-- The centred coordinates depend continuously on the point. -/
theorem continuous_centre : Continuous centre := by
  unfold centre
  fun_prop

/-- The centred coordinates of a point of the square have sup-norm at most one. -/
theorem norm_centre_le (p : I × I) : ‖centre p‖ ≤ 1 := by
  rw [Prod.norm_def, max_le_iff]
  constructor
  · rw [Real.norm_eq_abs, abs_le]
    show -1 ≤ 2 * (p.1 : ℝ) - 1 ∧ 2 * (p.1 : ℝ) - 1 ≤ 1
    constructor <;> [linarith [p.1.2.1]; linarith [p.1.2.2]]
  · rw [Real.norm_eq_abs, abs_le]
    show -1 ≤ 2 * (p.2 : ℝ) - 1 ∧ 2 * (p.2 : ℝ) - 1 ≤ 1
    constructor <;> [linarith [p.2.2.1]; linarith [p.2.2.2]]

/-- The boundary of the square: the points with a coordinate equal to `0` or `1`. -/
def squareBoundary : Set (I × I) := {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1}

/-- The boundary of the square consists of the points whose centred coordinates have sup-norm
one. -/
theorem norm_centre_eq_one_iff (p : I × I) : ‖centre p‖ = 1 ↔ p ∈ squareBoundary := by
  have h1 : ‖(centre p).1‖ ≤ 1 := (norm_fst_le _).trans (norm_centre_le p)
  have h2 : ‖(centre p).2‖ ≤ 1 := (norm_snd_le _).trans (norm_centre_le p)
  have e1 : ‖(centre p).1‖ = 1 ↔ p.1 = 0 ∨ p.1 = 1 := by
    rw [Real.norm_eq_abs, abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
    simp only [centre, Subtype.ext_iff, Set.Icc.coe_zero, Set.Icc.coe_one]
    constructor
    · rintro (h | h)
      · right; linarith
      · left; linarith
    · rintro (h | h)
      · right; linarith
      · left; linarith
  have e2 : ‖(centre p).2‖ = 1 ↔ p.2 = 0 ∨ p.2 = 1 := by
    rw [Real.norm_eq_abs, abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
    simp only [centre, Subtype.ext_iff, Set.Icc.coe_zero, Set.Icc.coe_one]
    constructor
    · rintro (h | h)
      · right; linarith
      · left; linarith
    · rintro (h | h)
      · right; linarith
      · left; linarith
  show _ ↔ (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1)
  rw [← or_assoc, ← e1, ← e2, Prod.norm_def]
  constructor
  · intro h
    rcases max_choice ‖(centre p).1‖ ‖(centre p).2‖ with h' | h'
    · left; rw [← h']; exact h
    · right; rw [← h']; exact h
  · rintro (h | h)
    · exact le_antisymm (max_le h1 h2) (h ▸ le_max_left _ _)
    · exact le_antisymm (max_le h1 h2) (h ▸ le_max_right _ _)

/-- The point of the square with centred coordinates `w`, for `‖w‖ ≤ 1`. -/
def uncentre (w : ℝ × ℝ) (hw : ‖w‖ ≤ 1) : I × I :=
  (⟨(w.1 + 1) / 2, by
      have := abs_le.1 ((Real.norm_eq_abs _ ▸ norm_fst_le w).trans hw)
      constructor <;> linarith [this.1, this.2]⟩,
   ⟨(w.2 + 1) / 2, by
      have := abs_le.1 ((Real.norm_eq_abs _ ▸ norm_snd_le w).trans hw)
      constructor <;> linarith [this.1, this.2]⟩)

/-- `uncentre` is a right inverse of `centre`. -/
theorem centre_uncentre (w : ℝ × ℝ) (hw : ‖w‖ ≤ 1) : centre (uncentre w hw) = w := by
  ext <;> simp [centre, uncentre] <;> ring

/-- `uncentre` is a left inverse of `centre`. -/
theorem uncentre_centre (p : I × I) : uncentre (centre p) (norm_centre_le p) = p := by
  ext <;> simp [centre, uncentre]

/-- A homotopy of the square `I × I`, from the identity (at `s = 0`) to the quarter turn
`(a, v) ↦ (v, 1 - a)` (at `s = 1`), through maps that preserve the boundary of the square:
the centred coordinates are sheared by `shear s` and rescaled to their original sup-norm. -/
def squareRotation : C(I × (I × I), I × I) where
  toFun q := uncentre (turn q.1 (centre q.2)) ((norm_turn _ _).le.trans (norm_centre_le q.2))
  continuous_toFun := by
    have h : Continuous fun q : I × (I × I) => turn q.1 (centre q.2) :=
      continuous_turn.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_centre.comp continuous_snd))
    unfold uncentre
    refine Continuous.prodMk ?_ ?_
    · exact Continuous.subtype_mk (((continuous_fst.comp h).add continuous_const).div_const _) _
    · exact Continuous.subtype_mk (((continuous_snd.comp h).add continuous_const).div_const _) _

/-- In centred coordinates the homotopy is the rescaled shear. -/
theorem centre_squareRotation (s : I) (p : I × I) :
    centre (squareRotation (s, p)) = turn s (centre p) :=
  centre_uncentre _ ((norm_turn _ _).le.trans (norm_centre_le p))

/-- A point of the square is determined by its centred coordinates. -/
theorem centre_injective : Function.Injective centre := fun p q h => by
  rw [← uncentre_centre p, ← uncentre_centre q]
  congr 1

/-- The homotopy starts at the identity. -/
@[simp]
theorem squareRotation_zero (p : I × I) : squareRotation (0, p) = p :=
  centre_injective (by rw [centre_squareRotation, Set.Icc.coe_zero, turn_zero])

/-- The homotopy ends at the quarter turn `(a, v) ↦ (v, 1 - a)`. -/
@[simp]
theorem squareRotation_one (a v : I) : squareRotation (1, (a, v)) = (v, σ a) :=
  centre_injective (by
    rw [centre_squareRotation, Set.Icc.coe_one, turn_one]
    ext <;> simp [centre]
    ring)

/-- Every stage of the homotopy maps the boundary of the square into itself. -/
theorem squareRotation_mem_boundary (s : I) {p : I × I} (hp : p ∈ squareBoundary) :
    squareRotation (s, p) ∈ squareBoundary := by
  rw [← norm_centre_eq_one_iff] at hp ⊢
  rw [centre_squareRotation, norm_turn, hp]

end unitInterval
