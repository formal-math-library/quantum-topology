/-
Lifting the drawing of a framed link above the feet of standard handles.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.RadialPush
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardCable

/-!
# The lift

The drawing of a framed link ends on small balls, the feet, which stand on the floor or hang above
it. Near a foot it is a fan of rays which leave the foot upwards. The lift is an isotopy of space
which rests on the balls of the feet: it bends each fan into a bundle of legs which rise to height
`1`, and it moves the rest of the drawing above this height.

## Main definitions

* `FurtherNotions.RelativeHandlebody.IsRadial`, `IsFanned`: a compact set of points which is a fan near
  every foot, and in the second case has nothing below the feet.
* `FurtherNotions.RelativeHandlebody.liftMap`: the lift of such a set.

## Main results

* `FurtherNotions.RelativeHandlebody.IsFanned.exists_isSupportedFamily`: an isotopy of space carries
  the set to its lift.
-/

open Set Function Metric Topology Filter Manifold
open scoped ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-! ### Changes of height -/

/-- An increasing change of height which carries the heights from `ε` on above `6 / 5` and fixes
the heights from `3 / 2` on. -/
structure IsLift (ε : ℝ) (σ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ σ
  deriv_pos : ∀ z, 0 < deriv σ z
  le_apply : ∀ z, ε ≤ z → 6 / 5 ≤ σ z
  apply_eq : ∀ z, 3 / 2 ≤ z → σ z = z

/-- There is such a change of height. -/
theorem exists_isLift {ε : ℝ} (hε : 0 < ε) : ∃ σ, IsLift ε σ := by
  have h0 : 0 < min ε 1 := lt_min hε one_pos
  have h1 : min ε 1 ≤ 1 := min_le_right _ _
  obtain ⟨μ, hμ, hμd, -, hμ2, hμa⟩ := exists_pushProfile (x₀ := min ε 1 / 4) (x₁ := min ε 1 / 2)
    (a := 3 / 5) (x₂ := 3 / 4) (by linarith) (by linarith) (by norm_num) (by norm_num) (by linarith)
  refine ⟨fun z => 2 * μ (z / 2), ?_, fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · exact contDiff_const.mul (hμ.comp (contDiff_id.div_const 2))
  · have h := (hμ.differentiable (by simp) (z / 2)).hasDerivAt
    have h2 := ((h.comp z ((hasDerivAt_id z).div_const 2)).const_mul 2).deriv
    simp only [comp_def, id] at h2
    rw [h2]
    have := hμd (z / 2)
    linarith
  · have := hμa (z / 2) (by linarith [min_le_left ε 1])
    linarith
  · rw [hμ2 (z / 2) (by linarith)]
    ring

namespace IsLift

variable {ε : ℝ} {σ : ℝ → ℝ} (h : IsLift ε σ)
include h

/-- A change of height is strictly increasing. -/
theorem strictMono : StrictMono σ :=
  strictMono_of_deriv_pos h.deriv_pos

/-- Heights between `ε` and `6 / 5` are not lowered. -/
theorem le_apply_self {z : ℝ} (hz : ε ≤ z) (hz' : z ≤ 6 / 5) : z ≤ σ z :=
  hz'.trans (h.le_apply z hz)

end IsLift

/-! ### The change of height over a foot -/

/-- The change of height over a foot at the height `c`: it fixes the heights up to `c + 1 / 4`
and agrees with `σ` from `c + 3 / 10` on. -/
def rise (σ : ℝ → ℝ) (c z : ℝ) : ℝ :=
  z + Real.smoothTransition (20 * (z - c) - 5) * (σ z - z)

/-- Near the foot the height does not change. -/
theorem rise_of_le (σ : ℝ → ℝ) {c z : ℝ} (h : z ≤ c + 1 / 4) : rise σ c z = z := by
  rw [rise, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- From the height `3 / 10` above the foot on the change of height is `σ`. -/
theorem rise_of_ge (σ : ℝ → ℝ) {c z : ℝ} (h : c + 3 / 10 ≤ z) : rise σ c z = σ z := by
  rw [rise, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The distance of the leg of slope `1` from the middle of the foot, at the place to which the
height `z` is carried. -/
def breadth (σ : ℝ → ℝ) (c z : ℝ) : ℝ :=
  3 / 8 * spread (rise σ c z - c) +
    Real.smoothTransition (10 * rise σ c z - 11) * (z - c - 3 / 8 * spread (rise σ c z - c))

/-- Near the foot the leg of slope `1` is the ray of the fan. -/
theorem breadth_of_le (σ : ℝ → ℝ) {c z : ℝ} (h : z ≤ c + 1 / 4) :
    breadth σ c z = z - c := by
  rw [breadth, rise_of_le σ h, spread_of_le (by linarith)]
  ring

/-- Up to the new height `11 / 10` the leg has the spread of the standard legs. -/
theorem breadth_of_rise_le (σ : ℝ → ℝ) {c z : ℝ} (h : rise σ c z ≤ 11 / 10) :
    breadth σ c z = 3 / 8 * spread (rise σ c z - c) := by
  rw [breadth, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

namespace IsLift

variable {ε : ℝ} {σ : ℝ → ℝ} (h : IsLift ε σ) {c z : ℝ}
include h

/-- The change of height over a foot is smooth. -/
theorem contDiff_rise (c : ℝ) : ContDiff ℝ ∞ (rise σ c) :=
  contDiff_id.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const)).mul
      (h.contDiff.sub contDiff_id))

/-- The distance of the leg from the middle of the foot is a smooth function of the height. -/
theorem contDiff_breadth (c : ℝ) : ContDiff ℝ ∞ (breadth σ c) := by
  have h1 := h.contDiff_rise c
  have h2 : ContDiff ℝ ∞ fun z => 3 / 8 * spread (rise σ c z - c) :=
    contDiff_const.mul (contDiff_spread.comp (h1.sub contDiff_const))
  exact h2.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul h1).sub contDiff_const)).mul ((contDiff_id.sub contDiff_const).sub h2))

/-- From the height `3 / 10` above the foot on the leg of slope `1` has the distance of the ray of
the fan. -/
theorem breadth_of_ge (hz : ε ≤ z) (h' : c + 3 / 10 ≤ z) : breadth σ c z = z - c := by
  have h1 := h.le_apply z hz
  rw [breadth, rise_of_ge σ h', Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- Over a foot heights between `ε` and `6 / 5` are not lowered. -/
theorem le_rise (hz : ε ≤ z) (hz' : z ≤ 6 / 5) : z ≤ rise σ c z :=
  le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _)
    (sub_nonneg.2 (h.le_apply_self hz hz')))

/-- Over a foot no height between `ε` and `6 / 5` is raised more than by `σ`. -/
theorem rise_le (hz : ε ≤ z) (hz' : z ≤ 6 / 5) : rise σ c z ≤ σ z := by
  have h1 := h.le_apply_self hz hz'
  have h2 := Real.smoothTransition.le_one (20 * (z - c) - 5)
  rw [rise]
  nlinarith

/-- Over a foot the change of height has a positive derivative between `ε` and `6 / 5`. -/
theorem deriv_rise_pos (hz : ε ≤ z) (hz' : z ≤ 6 / 5) : 0 < deriv (rise σ c) z := by
  have h1 := h.le_apply_self hz hz'
  have h2 := Real.smoothTransition.le_one (20 * (z - c) - 5)
  have h3 := Real.smoothTransition.nonneg (20 * (z - c) - 5)
  have h4 : 0 ≤ deriv Real.smoothTransition (20 * (z - c) - 5) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have h5 := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (20 * (z - c) - 5)).hasDerivAt
  have h6 : HasDerivAt (fun z : ℝ => 20 * (z - c) - 5) 20 z := by
    simpa using (((hasDerivAt_id z).sub_const c).const_mul 20).sub_const 5
  have h7 := (h.contDiff.differentiable (by simp) z).hasDerivAt
  have h8 := (hasDerivAt_id z).add ((h5.comp z h6).mul (h7.sub (hasDerivAt_id z)))
  have h9 : deriv (rise σ c) z = _ := h8.deriv
  rw [h9]
  have h10 := h.deriv_pos z
  simp only [comp_def, Pi.sub_apply, id]
  have h11 : 0 ≤ deriv Real.smoothTransition (20 * (z - c) - 5) * 20 * (σ z - z) :=
    mul_nonneg (mul_nonneg h4 (by norm_num)) (sub_nonneg.2 h1)
  rcases h3.eq_or_lt with h12 | h12
  · rw [← h12]
    linarith
  · nlinarith [mul_pos h12 h10]

/-- Above the middle of the foot the leg of slope `1` is at a positive distance from the axis. -/
theorem breadth_pos (hz : ε ≤ z) (hz' : z ≤ 6 / 5) (hc : c < z) : 0 < breadth σ c z := by
  have h1 : 0 < rise σ c z - c := by linarith [h.le_rise (c := c) hz hz']
  have h2 := spread_pos h1
  have h3 := Real.smoothTransition.le_one (10 * rise σ c z - 11)
  have h4 := Real.smoothTransition.nonneg (10 * rise σ c z - 11)
  rw [breadth]
  rcases h4.eq_or_lt with h5 | h5
  · rw [← h5]
    linarith
  · nlinarith [mul_pos h5 (sub_pos.2 hc), mul_nonneg (sub_nonneg.2 h3) h2.le]

omit h in
/-- Up to the height `3 / 8` above the foot the leg of slope `1` is at most at the distance `3 / 8`.
-/
theorem _root_.FurtherNotions.RelativeHandlebody.breadth_le (hz : z ≤ c + 3 / 8) :
    breadth σ c z ≤ 3 / 8 := by
  have h2 := spread_le_one (rise σ c z - c)
  have h3 := Real.smoothTransition.le_one (10 * rise σ c z - 11)
  have h4 := Real.smoothTransition.nonneg (10 * rise σ c z - 11)
  rw [breadth]
  nlinarith [mul_nonneg h4 (by linarith : 0 ≤ c + 3 / 8 - z),
    mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h2)]

end IsLift

/-- The feet have disjoint shadows on the first axis. -/
theorem eq_of_abs_sub_middle_lt {i j : ℕ} {x : ℝ} (hi : |x - (i + 1 / 2)| < 1 / 2)
    (hj : |x - (j + 1 / 2)| < 1 / 2) : i = j := by
  rw [abs_lt] at hi hj
  have h2 : (i : ℝ) < j + 1 := by linarith
  have h3 : (j : ℝ) < i + 1 := by linarith
  have h2' : i < j + 1 := by exact_mod_cast h2
  have h3' : j < i + 1 := by exact_mod_cast h3
  omega

/-! ### The displacement -/

/-- A box over the foot number `j` at the height `c`. -/
def footColumn (j : ℕ) (c : ℝ) : Set Space :=
  {p | |p 0 - (j + 1 / 2)| < 1 / 5 ∧ |p 1| < 1 / 10 ∧ c + 1 / 5 < p 2 ∧ p 2 < c + 33 / 100}

/-- The box over a foot is open. -/
theorem isOpen_footColumn (j : ℕ) (c : ℝ) : IsOpen (footColumn j c) := by
  have h : ∀ i : Fin 3, Continuous fun p : Space => p i := fun i => by fun_prop
  exact (isOpen_lt ((h 0).sub continuous_const).abs continuous_const).inter
    ((isOpen_lt (h 1).abs continuous_const).inter ((isOpen_lt continuous_const (h 2)).inter
      (isOpen_lt (h 2) continuous_const)))

/-- The number of a foot can be read off the points of the box over it. -/
theorem floor_eq_of_mem_footColumn {j : ℕ} {c : ℝ} {p : Space} (hp : p ∈ footColumn j c) :
    ⌊p 0⌋₊ = j := by
  have h := abs_lt.1 hp.1
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  exact (Nat.floor_eq_iff (by linarith)).2 ⟨by linarith, by linarith⟩

/-- The displacement over the foot number `j` at the height `c`. -/
def columnShift (σ : ℝ → ℝ) (j : ℕ) (c : ℝ) (p : Space) : Space :=
  !₂[(breadth σ c (p 2) / (p 2 - c) - 1) * (p 0 - (j + 1 / 2)),
    (breadth σ c (p 2) / (p 2 - c) - 1) * p 1, rise σ c (p 2) - p 2]

/-- The displacement vanishes up to the top of the foot. -/
theorem columnShift_of_le {σ : ℝ → ℝ} {j : ℕ} {c : ℝ} {p : Space} (h : c < p 2)
    (h' : p 2 ≤ c + 1 / 4) : columnShift σ j c p = 0 := by
  rw [columnShift, rise_of_le σ h', breadth_of_le σ h', div_self (by linarith), sub_self]
  ext i
  fin_cases i <;> simp

/-- The boxes over the feet with the numbers less than `N`, at the heights `c`. -/
def columns (N : ℕ) (c : ℕ → ℝ) : Set Space :=
  {p | ∃ j < N, p ∈ footColumn j (c j)}

open Classical in
/-- The displacement of the lift. -/
def liftShift (N : ℕ) (c : ℕ → ℝ) (σ : ℝ → ℝ) (p : Space) : Space :=
  if p ∈ columns N c then columnShift σ ⌊p 0⌋₊ (c ⌊p 0⌋₊) p
  else EuclideanSpace.single 2 (σ (p 2) - p 2)

variable {N : ℕ} {c : ℕ → ℝ} {σ : ℝ → ℝ} {ε : ℝ}

/-- Over a foot the displacement is that of the foot. -/
theorem liftShift_of_mem {j : ℕ} (hj : j < N) {p : Space} (hp : p ∈ footColumn j (c j)) :
    liftShift N c σ p = columnShift σ j (c j) p := by
  rw [liftShift, if_pos ⟨j, hj, hp⟩, floor_eq_of_mem_footColumn hp]

/-- Off the boxes over the feet the displacement is vertical. -/
theorem liftShift_of_notMem {p : Space} (hp : p ∉ columns N c) :
    liftShift N c σ p = EuclideanSpace.single 2 (σ (p 2) - p 2) :=
  if_neg hp

/-- The displacement over a foot is smooth in the box. -/
theorem IsLift.contDiffOn_columnShift (h : IsLift ε σ) (j : ℕ) (z : ℝ) :
    ContDiffOn ℝ ∞ (columnShift σ j z) (footColumn j z) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : Space => p i := fun i => by fun_prop
  have h1 : ContDiffOn ℝ ∞ (fun p : Space => breadth σ z (p 2) / (p 2 - z) - 1) (footColumn j z) :=
    (((h.contDiff_breadth z).comp (hc 2)).contDiffOn.div ((hc 2).sub contDiff_const).contDiffOn
      fun p hp => by linarith [hp.2.2.1]).sub contDiffOn_const
  have h2 : ContDiff ℝ ∞ fun p : Space => rise σ z (p 2) - p 2 :=
    ((h.contDiff_rise z).comp (hc 2)).sub (hc 2)
  refine contDiffOn_euclidean.2 fun i => ?_
  fin_cases i
  · exact h1.mul ((hc 0).sub contDiff_const).contDiffOn
  · exact h1.mul (hc 1).contDiffOn
  · exact h2.contDiffOn

/-! ### Drawings that run in fans near the feet -/

/-- The square of the distance from the middle of the foot number `j` at the height `c`. -/
def distSq (j : ℕ) (c : ℝ) (p : Space) : ℝ :=
  (p 0 - (j + 1 / 2)) ^ 2 + p 1 ^ 2 + (p 2 - c) ^ 2

/-- The square distance from the middle of a foot is continuous. -/
theorem continuous_distSq (j : ℕ) (c : ℝ) : Continuous (distSq j c) := by
  unfold distSq
  fun_prop

/-- The compact set `K` lies above the floor and outside the feet with the numbers less than `N` at
the heights `c`.  Up to the distance `√r` from the middle of a foot it runs steeply upwards. -/
structure IsRadial (r : ℝ) (N : ℕ) (c : ℕ → ℝ) (K : Set Space) : Prop where
  isCompact : IsCompact K
  pos : ∀ p ∈ K, 0 < p 2
  outside : ∀ p ∈ K, ∀ j < N, 1 / 16 ≤ distSq j (c j) p
  fan : ∀ p ∈ K, ∀ j < N, distSq j (c j) p < r →
    |p 0 - (j + 1 / 2)| ≤ (p 2 - c j) / 2 ∧ |p 1| ≤ (p 2 - c j) / 20

/-- Moreover the compact set `K` has no points below the feet. -/
structure IsFanned (N : ℕ) (c : ℕ → ℝ) (K : Set Space) : Prop extends
    IsRadial (17 / 100) N c K where
  above : ∀ p ∈ K, ∀ j < N, (p 0 - (j + 1 / 2)) ^ 2 + p 1 ^ 2 ≤ 1 / 16 → c j < p 2

/-- The points outside the feet which do not lie low over a foot. -/
def free (N : ℕ) (c : ℕ → ℝ) : Set Space :=
  {p | ∀ j < N, 1 / 16 < distSq j (c j) p ∧
    ¬(|p 0 - (j + 1 / 2)| ≤ 1 / 5 ∧ |p 1| ≤ 1 / 10 ∧ p 2 ≤ c j + 31 / 100)}

/-- The set of points outside the feet which do not lie low over a foot is open. -/
theorem isOpen_free (N : ℕ) (c : ℕ → ℝ) : IsOpen (free N c) := by
  have h : free N c = ⋂ j ∈ Iio N, {p | 1 / 16 < distSq j (c j) p ∧
      ¬(|p 0 - (j + 1 / 2)| ≤ 1 / 5 ∧ |p 1| ≤ 1 / 10 ∧ p 2 ≤ c j + 31 / 100)} := by
    ext p
    simp [free]
  have hc : ∀ i : Fin 3, Continuous fun p : Space => p i := fun i => by fun_prop
  rw [h]
  refine (finite_Iio N).isOpen_biInter fun j _ =>
    (isOpen_lt continuous_const (continuous_distSq j (c j))).inter (isOpen_compl_iff.2 ?_)
  exact (isClosed_le ((hc 0).sub continuous_const).abs continuous_const).inter
    ((isClosed_le (hc 1).abs continuous_const).inter (isClosed_le (hc 2) continuous_const))

/-- The union of the boxes over the feet is open. -/
theorem isOpen_columns (N : ℕ) (c : ℕ → ℝ) : IsOpen (columns N c) := by
  have h : columns N c = ⋃ j ∈ Iio N, footColumn j (c j) := by
    ext p
    simp [columns]
  rw [h]
  exact isOpen_biUnion fun j _ => isOpen_footColumn j (c j)

namespace IsFanned

variable {K : Set Space} (hK : IsFanned N c K)
include hK

/-- Near a foot the points lie in the box over the foot. -/
theorem mem_footColumn {p : Space} (hp : p ∈ K) {j : ℕ} (hj : j < N)
    (h : distSq j (c j) p < 17 / 100) (h' : p 2 ≤ c j + 31 / 100) : p ∈ footColumn j (c j) := by
  obtain ⟨h0, h1⟩ := hK.fan p hp j hj h
  have h2 := hK.outside p hp j hj
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h0 2
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at h3 h4
  have h5 : 1 / 5 < p 2 - c j := by
    have h6 : 0 ≤ p 2 - c j := by linarith [abs_nonneg (p 1)]
    rw [distSq] at h2
    nlinarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The points of a fanned set off the boxes do not lie low over a foot. -/
theorem mem_free {p : Space} (hp : p ∈ K) (h : p ∉ columns N c) : p ∈ free N c := by
  intro j hj
  refine ⟨lt_of_le_of_ne (hK.outside p hp j hj) fun h1 => h ⟨j, hj, ?_⟩, ?_⟩
  · refine hK.mem_footColumn hp hj (by rw [← h1]; norm_num) ?_
    rw [distSq] at h1
    nlinarith [sq_nonneg (p 0 - (j + 1 / 2)), sq_nonneg (p 1)]
  · rintro ⟨h0, h1, h2⟩
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h0 2
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h3 h4
    have h5 := hK.above p hp j hj (by linarith)
    refine h ⟨j, hj, hK.mem_footColumn hp hj ?_ h2⟩
    rw [distSq]
    nlinarith

end IsFanned

/-- At the points which do not lie low over a foot the displacement is vertical. -/
theorem IsLift.liftShift_of_mem_free (h : IsLift ε σ) (hε : ε ≤ 1 / 5) (hc : ∀ j, 0 ≤ c j)
    {p : Space} (hp : p ∈ free N c) :
    liftShift N c σ p = EuclideanSpace.single 2 (σ (p 2) - p 2) := by
  by_cases hp' : p ∈ columns N c
  · obtain ⟨j, hj, hpj⟩ := hp'
    have h1 : c j + 31 / 100 < p 2 := not_le.1 fun h1 => (hp j hj).2 ⟨hpj.1.le, hpj.2.1.le, h1⟩
    have h2 := hc j
    rw [liftShift_of_mem hj hpj, columnShift, rise_of_ge σ (by linarith),
      h.breadth_of_ge (by linarith) (by linarith), div_self (by linarith), sub_self]
    ext i
    fin_cases i <;> simp
  · exact liftShift_of_notMem hp'

/-- The displacement is smooth on the boxes and at the points which do not lie low over a foot. -/
theorem IsLift.contDiffOn_liftShift (h : IsLift ε σ) (hε : ε ≤ 1 / 5) (hc : ∀ j, 0 ≤ c j) :
    ContDiffOn ℝ ∞ (liftShift N c σ) (columns N c ∪ free N c) := by
  rintro p (⟨j, hj, hp⟩ | hp)
  · have h1 := (h.contDiffOn_columnShift j (c j)).contDiffAt
      ((isOpen_footColumn j (c j)).mem_nhds hp)
    refine (h1.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(isOpen_footColumn j (c j)).mem_nhds hp] with q hq
    exact liftShift_of_mem hj hq
  · have h1 : ContDiff ℝ ∞ fun p : Space =>
        (EuclideanSpace.single 2 (σ (p 2) - p 2) : Space) := by
      refine contDiff_euclidean.2 fun i => ?_
      have h2 : ContDiff ℝ ∞ fun p : Space => p 2 := by fun_prop
      fin_cases i
      · simpa using contDiff_const
      · simpa using contDiff_const
      · simpa using (h.contDiff.comp h2).sub h2
    refine (h1.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(isOpen_free N c).mem_nhds hp] with q hq
    exact h.liftShift_of_mem_free hε hc hq

/-! ### The lift as a motion -/

/-- The motion of the lift. -/
def liftMap (N : ℕ) (c : ℕ → ℝ) (σ : ℝ → ℝ) (u : ℝ) (p : Space) : Space :=
  p + u • liftShift N c σ p

/-- The factor of the horizontal distances over a foot. -/
def liftFactor (σ : ℝ → ℝ) (c u z : ℝ) : ℝ :=
  1 + u * (breadth σ c z / (z - c) - 1)

/-- The motion over a foot: the horizontal distances are multiplied by a factor. -/
theorem liftMap_of_mem {j : ℕ} (hj : j < N) {p : Space} (hp : p ∈ footColumn j (c j)) (u : ℝ) :
    liftMap N c σ u p = !₂[j + 1 / 2 + liftFactor σ (c j) u (p 2) * (p 0 - (j + 1 / 2)),
      liftFactor σ (c j) u (p 2) * p 1, p 2 + u * (rise σ (c j) (p 2) - p 2)] := by
  rw [liftMap, liftShift_of_mem hj hp, columnShift]
  ext i
  fin_cases i <;> simp [liftFactor] <;> ring

/-- The motion off the boxes over the feet is vertical. -/
theorem liftMap_of_notMem {p : Space} (hp : p ∉ columns N c) (u : ℝ) :
    liftMap N c σ u p = !₂[p 0, p 1, p 2 + u * (σ (p 2) - p 2)] := by
  rw [liftMap, liftShift_of_notMem hp]
  ext i
  fin_cases i <;> simp

namespace IsLift

variable (h : IsLift ε σ) {u : ℝ}
include h

/-- The factor of the horizontal distances is positive. -/
theorem liftFactor_pos {z z' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hz : ε ≤ z) (hz' : z ≤ 6 / 5)
    (hc : z' < z) : 0 < liftFactor σ z' u z := by
  have h1 := div_pos (h.breadth_pos hz hz' hc) (sub_pos.2 hc)
  rw [liftFactor]
  rcases hu.1.eq_or_lt with h2 | h2
  · rw [← h2]
    norm_num
  · nlinarith [hu.2, mul_pos h2 h1]

end IsLift

/-- The factor takes a ray of slope `1` to a distance of at most `3 / 8`. -/
theorem liftFactor_mul_le {z z' u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hc : z' < z)
    (hz : z ≤ z' + 3 / 8) : liftFactor σ z' u z * (z - z') ≤ 3 / 8 := by
  have h1 := breadth_le (σ := σ) hz
  have h2 : liftFactor σ z' u z * (z - z') = (1 - u) * (z - z') + u * breadth σ z' z := by
    have : z - z' ≠ 0 := (sub_pos.2 hc).ne'
    rw [liftFactor]
    field_simp
    ring
  rw [h2]
  nlinarith [hu.1, hu.2, mul_nonneg hu.1 (sub_nonneg.2 h1),
    mul_nonneg (sub_nonneg.2 hu.2) (by linarith : 0 ≤ z' + 3 / 8 - z)]

/-- A motion along straight lines keeps the order of two numbers when their ends have the same
order. -/
theorem add_mul_sub_lt {u x y a b : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hxy : x < y) (hab : a < b) :
    x + u * (a - x) < y + u * (b - y) := by
  rcases hu.2.eq_or_lt with rfl | h
  · linarith
  · nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 hxy), mul_nonneg hu.1 (sub_pos.2 hab).le]

/-- Over a foot the change of height is strictly increasing from `ε` to `6 / 5`. -/
theorem IsLift.strictMonoOn_rise (h : IsLift ε σ) (z : ℝ) :
    StrictMonoOn (rise σ z) (Icc ε (6 / 5)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) (h.contDiff_rise z).continuous.continuousOn
    fun x hx => by
      rw [interior_Icc] at hx
      exact h.deriv_rise_pos hx.1.le hx.2.le

/-- In the box over a foot a fanned set runs steeply upwards. -/
theorem IsFanned.fan_of_mem_footColumn {K : Set Space} (hK : IsFanned N c K) {p : Space}
    (hp : p ∈ K) {j : ℕ} (hj : j < N) (hpj : p ∈ footColumn j (c j)) :
    |p 0 - (j + 1 / 2)| ≤ (p 2 - c j) / 2 ∧ |p 1| ≤ (p 2 - c j) / 20 := by
  refine hK.fan p hp j hj ?_
  obtain ⟨h0, h1, h2, h3⟩ := hpj
  have h4 := pow_lt_pow_left₀ h0 (abs_nonneg _) two_ne_zero
  have h5 := pow_lt_pow_left₀ h1 (abs_nonneg _) two_ne_zero
  rw [sq_abs] at h4 h5
  rw [distSq]
  nlinarith

/-- Over a foot the motion of the lift stays in the footColumn. -/
theorem IsFanned.abs_liftMap_le {K : Set Space} (hK : IsFanned N c K) (h : IsLift ε σ)
    (hε : ∀ p ∈ K, ε ≤ p 2) (hc : ∀ j, c j ≤ 1 / 2) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {p : Space}
    (hp : p ∈ K) {j : ℕ} (hj : j < N) (hpj : p ∈ footColumn j (c j)) :
    |liftMap N c σ u p 0 - (j + 1 / 2)| ≤ 3 / 16 ∧ |liftMap N c σ u p 1| ≤ 3 / 160 := by
  obtain ⟨h0, h1⟩ := hK.fan_of_mem_footColumn hp hj hpj
  have h2 := hpj.2.2.1
  have h3 := hpj.2.2.2
  have h4 := h.liftFactor_pos hu (hε p hp) (by linarith [hc j]) (by linarith : c j < p 2)
  have h5 := liftFactor_mul_le (σ := σ) hu (by linarith : c j < p 2) (by linarith)
  rw [liftMap_of_mem hj hpj]
  have e0 : |liftFactor σ (c j) u (p 2) * (p 0 - (j + 1 / 2))| ≤ 3 / 16 := by
    rw [abs_mul, abs_of_pos h4]
    nlinarith [mul_le_mul_of_nonneg_left h0 h4.le]
  have e1 : |liftFactor σ (c j) u (p 2) * p 1| ≤ 3 / 160 := by
    rw [abs_mul, abs_of_pos h4]
    nlinarith [mul_le_mul_of_nonneg_left h1 h4.le]
  refine ⟨?_, e1⟩
  simpa only [PiLp.toLp_apply, Matrix.cons_val_zero, add_sub_cancel_left] using e0

/-- The motion of the lift is injective. -/
theorem IsFanned.injOn_liftMap {K : Set Space} (hK : IsFanned N c K) (h : IsLift ε σ)
    (hε : ∀ p ∈ K, ε ≤ p 2) (hc : ∀ j, c j ≤ 1 / 2) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : InjOn (liftMap N c σ u) K := by
  -- a point over a foot and a point elsewhere
  have key : ∀ p ∈ K, ∀ q ∈ K, p ∈ columns N c → q ∉ columns N c →
      liftMap N c σ u p ≠ liftMap N c σ u q := by
    rintro p hp q hq ⟨j, hj, hpj⟩ hqn e
    obtain ⟨h0, h1⟩ := hK.abs_liftMap_le h hε hc hu hp hj hpj
    have e2 := congrArg (fun x : Space => x 2) e
    rw [e, liftMap_of_notMem hqn] at h0 h1
    rw [liftMap_of_mem hj hpj, liftMap_of_notMem hqn] at e2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 e2
    have h2 : c j + 31 / 100 < q 2 := not_le.1 fun h2 =>
      (hK.mem_free hq hqn j hj).2 ⟨by linarith, by linarith, h2⟩
    have h3 : c j + 33 / 100 ≤ q 2 := not_lt.1 fun h3 =>
      hqn ⟨j, hj, by linarith, by linarith, by linarith, h3⟩
    have h4 := hpj.2.2.2
    have h5 := h.rise_le (c := c j) (hε p hp) (by linarith [hc j])
    have h6 := add_mul_sub_lt hu (by linarith : p 2 < q 2) (h.strictMono (by linarith : p 2 < q 2))
    nlinarith [mul_le_mul_of_nonneg_left h5 hu.1]
  intro p hp q hq e
  by_cases hpn : p ∈ columns N c
  · by_cases hqn : q ∈ columns N c
    · obtain ⟨i, hi, hpi⟩ := hpn
      obtain ⟨j, hj, hqj⟩ := hqn
      have h0 := (hK.abs_liftMap_le h hε hc hu hp hi hpi).1
      have h1 := (hK.abs_liftMap_le h hε hc hu hq hj hqj).1
      obtain rfl : i = j := by
        rw [e] at h0
        exact eq_of_abs_sub_middle_lt (h0.trans_lt (by norm_num)) (h1.trans_lt (by norm_num))
      rw [liftMap_of_mem hi hpi, liftMap_of_mem hi hqj] at e
      have e0 := congrArg (fun x : Space => x 0) e
      have e1 := congrArg (fun x : Space => x 1) e
      have e2 := congrArg (fun x : Space => x 2) e
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2
      have hp2 : p 2 ∈ Icc ε (6 / 5) := ⟨hε p hp, by linarith [hpi.2.2.2, hc i]⟩
      have hq2 : q 2 ∈ Icc ε (6 / 5) := ⟨hε q hq, by linarith [hqj.2.2.2, hc i]⟩
      have h2 : p 2 = q 2 := by
        rcases lt_trichotomy (p 2) (q 2) with hlt | heq | hlt
        · exact absurd e2 (add_mul_sub_lt hu hlt (h.strictMonoOn_rise (c i) hp2 hq2 hlt)).ne
        · exact heq
        · exact absurd e2 (add_mul_sub_lt hu hlt (h.strictMonoOn_rise (c i) hq2 hp2 hlt)).ne'
      have h4 := h.liftFactor_pos hu hp2.1 hp2.2 (by linarith [hpi.2.2.1] : c i < p 2)
      rw [← h2] at e0 e1
      have h5 : p 0 = q 0 := by
        have := mul_left_cancel₀ h4.ne' (add_left_cancel e0)
        linarith
      have h6 : p 1 = q 1 := mul_left_cancel₀ h4.ne' e1
      ext k
      fin_cases k
      exacts [h5, h6, h2]
    · exact (key p hp q hq hpn hqn e).elim
  · by_cases hqn : q ∈ columns N c
    · exact (key q hq p hp hqn hpn e.symm).elim
    · rw [liftMap_of_notMem hpn, liftMap_of_notMem hqn] at e
      have e0 := congrArg (fun x : Space => x 0) e
      have e1 := congrArg (fun x : Space => x 1) e
      have e2 := congrArg (fun x : Space => x 2) e
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2
      have h2 : p 2 = q 2 := by
        rcases lt_trichotomy (p 2) (q 2) with hlt | heq | hlt
        · exact absurd e2 (add_mul_sub_lt hu hlt (h.strictMono hlt)).ne
        · exact heq
        · exact absurd e2 (add_mul_sub_lt hu hlt (h.strictMono hlt)).ne'
      ext k
      fin_cases k
      exacts [e0, e1, h2]

/-- A map which scales the horizontal distances from a vertical line and changes the heights, both
depending on the height only, has a bijective differential. -/
theorem bijective_fderiv_of_scaling {F : Space → Space} {a b : ℝ → ℝ} {ξ : ℝ} {p : Space}
    (hF : DifferentiableAt ℝ F p) (hb : DifferentiableAt ℝ b (p 2)) (ha0 : a (p 2) ≠ 0)
    (hb0 : deriv b (p 2) ≠ 0)
    (h : ∀ᶠ q in 𝓝 p, F q = !₂[ξ + a (q 2) * (q 0 - ξ), a (q 2) * q 1, b (q 2)]) :
    Bijective (fderiv ℝ F p) := by
  have hinj : Injective (fderiv ℝ F p) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hl : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    have hp : p + (0 : ℝ) • v = p := by simp
    have hd : HasDerivAt (fun t : ℝ => F (p + t • v)) 0 0 := by
      rw [← hp] at hF
      have := hF.hasFDerivAt.comp_hasDerivAt 0 hl
      rwa [hp, hv] at this
    have hi : ∀ i, HasDerivAt (fun t : ℝ => F (p + t • v) i) 0 0 := fun i => by
      simpa [comp_def] using ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hd)
    have he : ∀ᶠ t in 𝓝 (0 : ℝ), F (p + t • v) = !₂[ξ + a ((p + t • v) 2) * ((p + t • v) 0 - ξ),
        a ((p + t • v) 2) * (p + t • v) 1, b ((p + t • v) 2)] := by
      have hc : Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝 p) := by
        simpa using hl.continuousAt.tendsto
      exact hc.eventually h
    have h2 : v 2 = 0 := by
      have h1 : HasDerivAt (fun t : ℝ => b (p 2 + t * v 2)) (deriv b (p 2) * v 2) 0 := by
        have h3 : HasDerivAt (fun t : ℝ => p 2 + t * v 2) (v 2) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 2)).const_add (p 2)
        have h4 : HasDerivAt b (deriv b (p 2)) (p 2 + 0 * v 2) := by simpa using hb.hasDerivAt
        exact h4.comp 0 h3
      have h5 := (hi 2).unique (h1.congr_of_eventuallyEq (he.mono fun t ht => by simp [ht]))
      exact (mul_eq_zero.1 h5.symm).resolve_left hb0
    have h1 : v 1 = 0 := by
      have h1 : HasDerivAt (fun t : ℝ => a (p 2) * (p 1 + t * v 1)) (a (p 2) * v 1) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (p 1)).const_mul (a (p 2))
      have h5 := (hi 1).unique (h1.congr_of_eventuallyEq (he.mono fun t ht => by simp [ht, h2]))
      exact (mul_eq_zero.1 h5.symm).resolve_left ha0
    have h0 : v 0 = 0 := by
      have h1 : HasDerivAt (fun t : ℝ => ξ + a (p 2) * (p 0 + t * v 0 - ξ)) (a (p 2) * v 0) 0 := by
        simpa using (((((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (p 0)).sub_const
          ξ).const_mul (a (p 2))).const_add ξ
      have h5 := (hi 0).unique (h1.congr_of_eventuallyEq (he.mono fun t ht => by simp [ht, h2]))
      exact (mul_eq_zero.1 h5.symm).resolve_left ha0
    ext i
    fin_cases i
    exacts [h0, h1, h2]
  exact ⟨hinj,
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ F p : Space →ₗ[ℝ] Space))).1 hinj⟩

/-- The union of the feet. -/
def footBalls (N : ℕ) (c : ℕ → ℝ) : Set Space :=
  {p | ∃ j < N, distSq j (c j) p ≤ 1 / 16}

/-- The union of the feet is closed. -/
theorem isClosed_footBalls (N : ℕ) (c : ℕ → ℝ) : IsClosed (footBalls N c) := by
  have h : footBalls N c = ⋃ j ∈ Iio N, {p | distSq j (c j) p ≤ 1 / 16} := by
    ext p
    simp [footBalls]
  rw [h]
  exact (finite_Iio N).isClosed_biUnion fun j _ =>
    isClosed_le (continuous_distSq j (c j)) continuous_const

namespace IsFanned

variable {K : Set Space} (hK : IsFanned N c K) (h : IsLift ε σ) (hε' : ε ≤ 1 / 5)
  (hε : ∀ p ∈ K, ε ≤ p 2) (hc0 : ∀ j, 0 ≤ c j) (hc : ∀ j, c j ≤ 1 / 2)

include hK h hε' hε hc0 hc in
/-- The differential of the motion of the lift is bijective. -/
theorem bijective_fderiv_liftMap {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {p : Space} (hp : p ∈ K) :
    Bijective (fderiv ℝ (liftMap N c σ u) p) := by
  have hd : DifferentiableAt ℝ (liftMap N c σ u) p := by
    have h1 : columns N c ∪ free N c ∈ 𝓝 p :=
      ((isOpen_columns N c).union (isOpen_free N c)).mem_nhds <| by
        by_cases hpn : p ∈ columns N c
        exacts [Or.inl hpn, Or.inr (hK.mem_free hp hpn)]
    exact differentiableAt_id.add
      ((((h.contDiffOn_liftShift hε' hc0).contDiffAt h1).differentiableAt (by simp)).const_smul u)
  by_cases hpn : p ∈ columns N c
  · obtain ⟨j, hj, hpj⟩ := hpn
    have h1 : p 2 ≤ 6 / 5 := by linarith [hpj.2.2.2, hc j]
    have h2 : c j < p 2 := by linarith [hpj.2.2.1]
    have h3 := ((h.contDiff_rise (c j)).differentiable (by simp) (p 2)).hasDerivAt
    have h4 := (hasDerivAt_id (p 2)).add ((h3.sub (hasDerivAt_id (p 2))).const_mul u)
    refine bijective_fderiv_of_scaling (ξ := j + 1 / 2) (a := liftFactor σ (c j) u)
      (b := fun z => z + u * (rise σ (c j) z - z)) hd h4.differentiableAt
      (h.liftFactor_pos hu (hε p hp) h1 h2).ne' ?_ ?_
    · have h5 : deriv (fun z => z + u * (rise σ (c j) z - z)) (p 2) = _ := h4.deriv
      rw [h5]
      have h6 := h.deriv_rise_pos (c := c j) (hε p hp) h1
      refine ne_of_gt ?_
      rcases hu.2.eq_or_lt with rfl | h7
      · linarith
      · nlinarith [mul_nonneg hu.1 h6.le]
    · filter_upwards [(isOpen_footColumn j (c j)).mem_nhds hpj] with q hq
      exact liftMap_of_mem hj hq u
  · have h3 := (h.contDiff.differentiable (by simp) (p 2)).hasDerivAt
    have h4 := (hasDerivAt_id (p 2)).add ((h3.sub (hasDerivAt_id (p 2))).const_mul u)
    refine bijective_fderiv_of_scaling (ξ := 0) (a := fun _ => 1)
      (b := fun z => z + u * (σ z - z)) hd h4.differentiableAt one_ne_zero ?_ ?_
    · have h5 : deriv (fun z => z + u * (σ z - z)) (p 2) = _ := h4.deriv
      rw [h5]
      have h6 := h.deriv_pos (p 2)
      refine ne_of_gt ?_
      rcases hu.2.eq_or_lt with rfl | h7
      · linarith
      · nlinarith [mul_nonneg hu.1 h6.le]
    · filter_upwards [(isOpen_free N c).mem_nhds (hK.mem_free hp hpn)] with q hq
      rw [liftMap, h.liftShift_of_mem_free hε' hc0 hq]
      ext i
      fin_cases i <;> simp

include hK h hε hc in
/-- The motion of the lift carries no point into a foot. -/
theorem mem_footBalls_of_liftMap {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {p : Space} (hp : p ∈ K)
    (hpu : liftMap N c σ u p ∈ footBalls N c) : p ∈ footBalls N c := by
  obtain ⟨j, hj, hpj⟩ := hpu
  by_cases hpn : p ∈ columns N c
  · obtain ⟨i, hi, hpi⟩ := hpn
    have h0 := (hK.abs_liftMap_le h hε hc hu hp hi hpi).1
    have h1 : |liftMap N c σ u p 0 - (j + 1 / 2)| ≤ 1 / 4 := abs_le_of_sq_le_sq (by
      rw [distSq] at hpj
      nlinarith [sq_nonneg (liftMap N c σ u p 1), sq_nonneg (liftMap N c σ u p 2 - c j)])
      (by norm_num)
    obtain rfl : i = j :=
      eq_of_abs_sub_middle_lt (h0.trans_lt (by norm_num)) (h1.trans_lt (by norm_num))
    have h2 : liftMap N c σ u p 2 - c i ≤ 1 / 4 := (abs_le.1 (abs_le_of_sq_le_sq (by
      rw [distSq] at hpj
      nlinarith [sq_nonneg (liftMap N c σ u p 1), sq_nonneg (liftMap N c σ u p 0 - (i + 1 / 2))])
      (by norm_num : (0 : ℝ) ≤ 1 / 4))).2
    have h3 := h.le_rise (c := c i) (hε p hp) (by linarith [hpi.2.2.2, hc i])
    have h4 : p 2 ≤ c i + 1 / 4 := by
      rw [liftMap_of_mem hi hpi] at h2
      simp only [Matrix.cons_val] at h2
      nlinarith [mul_nonneg hu.1 (sub_nonneg.2 h3)]
    refine ⟨i, hi, ?_⟩
    have h5 : liftMap N c σ u p = p := by
      rw [liftMap, liftShift_of_mem hi hpi, columnShift_of_le (by linarith [hpi.2.2.1]) h4,
        smul_zero, add_zero]
    rwa [h5] at hpj
  · rw [liftMap_of_notMem hpn, distSq] at hpj
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hpj
    have h1 := hK.above p hp j hj (by nlinarith [sq_nonneg (p 2 + u * (σ (p 2) - p 2) - c j)])
    have h2 : c j + 31 / 100 < p 2 := not_le.1 fun h2 => hpn ⟨j, hj, hK.mem_footColumn hp hj (by
      rw [distSq]
      nlinarith [sq_nonneg (p 2 + u * (σ (p 2) - p 2) - c j)]) h2⟩
    have h3 : c j + 31 / 100 < p 2 + u * (σ (p 2) - p 2) := by
      rcases le_total (p 2) (6 / 5) with h4 | h4
      · nlinarith [mul_nonneg hu.1 (sub_nonneg.2 (h.le_apply_self (hε p hp) h4))]
      · nlinarith [mul_nonneg hu.1 (sub_nonneg.2 (h.le_apply (p 2) (hε p hp))),
          mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 h4), hc j]
    nlinarith [sq_nonneg (p 0 - (j + 1 / 2)), sq_nonneg (p 1)]

include hK h hε' hε hc0 hc in
/-- **The lift.** -/
theorem exists_isSupportedFamily : ∃ Θ : ℝ → Space → Space,
    IsSupportedFamily {p | 0 < p 2 ∧ p 2 < 2} Θ ∧ (∀ t, ∀ p ∈ footBalls N c, Θ t p = p) ∧
      ∀ᶠ p in 𝓝ˢ K, Θ 1 p = liftMap N c σ 1 p := by
  have hpi : Continuous fun p : Space => p 2 := by fun_prop
  have hKW : K ⊆ columns N c ∪ free N c := fun p hp => by
    by_cases hpn : p ∈ columns N c
    exacts [Or.inl hpn, Or.inr (hK.mem_free hp hpn)]
  have hf : ContDiffOn ℝ ∞ (uncurry (liftMap N c σ)) (univ ×ˢ (columns N c ∪ free N c)) :=
    contDiff_snd.contDiffOn.add (contDiff_fst.contDiffOn.smul
      ((h.contDiffOn_liftShift hε' hc0).comp contDiff_snd.contDiffOn fun q hq => hq.2))
  have hhigh : ∀ s, ∀ y ∈ {p : Space | 3 / 2 < p 2} ∩ (columns N c ∪ free N c),
      liftMap N c σ s y = y := by
    rintro s y ⟨hy, -⟩
    rw [liftMap_of_notMem, h.apply_eq _ (le_of_lt hy)]
    · ext i
      fin_cases i <;> simp
    · rintro ⟨j, -, hj⟩
      linarith [hj.2.2.2, hc j, show 3 / 2 < y 2 from hy]
  have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K,
      liftMap N c σ s y ∈ {p : Space | 0 < p 2 ∧ p 2 < 2} ∨ y ∈ {p : Space | 3 / 2 < p 2} := by
    intro s hs y hy
    rcases lt_or_ge (3 / 2) (y 2) with h1 | h1
    · exact Or.inr h1
    have h2 := hK.pos y hy
    have h3 : σ (y 2) ≤ 3 / 2 := (h.strictMono.monotone h1).trans_eq (h.apply_eq _ le_rfl)
    have h4 := h.le_apply (y 2) (hε y hy)
    have key : ∀ g, 0 < g → g ≤ 3 / 2 → 0 < y 2 + s * (g - y 2) ∧ y 2 + s * (g - y 2) < 2 := by
      intro g hg hg'
      have h6 := mul_nonneg hs.1 (sub_nonneg.2 hg')
      have h7 := mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 h1)
      refine ⟨?_, by linarith⟩
      rcases hs.1.eq_or_lt with h5 | h5
      · rw [← h5]
        linarith
      · nlinarith [mul_pos h5 hg, mul_nonneg (sub_nonneg.2 hs.2) h2.le]
    left
    by_cases hyn : y ∈ columns N c
    · obtain ⟨j, hj, hyj⟩ := hyn
      have h5 : y 2 ≤ 6 / 5 := by linarith [hyj.2.2.2, hc j]
      have h6 := h.le_rise (c := c j) (hε y hy) h5
      have h7 := h.rise_le (c := c j) (hε y hy) h5
      rw [liftMap_of_mem hj hyj]
      exact key _ (h2.trans_le h6) (h7.trans h3)
    · rw [liftMap_of_notMem hyn]
      exact key _ (by linarith) h3
  have hfix : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ footBalls N c ∩ (columns N c ∪ free N c),
      liftMap N c σ s y = y := by
    rintro s - y ⟨⟨j, hj, hyj⟩, ⟨i, hi, hyi⟩ | hy⟩
    · rw [distSq] at hyj
      have h1 : |y 0 - (j + 1 / 2)| ≤ 1 / 4 := abs_le_of_sq_le_sq
        (by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2 - c j)]) (by norm_num)
      have h2 : |y 2 - c j| ≤ 1 / 4 := abs_le_of_sq_le_sq
        (by nlinarith [sq_nonneg (y 1), sq_nonneg (y 0 - (j + 1 / 2))]) (by norm_num)
      obtain rfl : i = j :=
        eq_of_abs_sub_middle_lt (hyi.1.trans (by norm_num)) (h1.trans_lt (by norm_num))
      rw [liftMap, liftShift_of_mem hi hyi, columnShift_of_le (by linarith [hyi.2.2.1])
        (by linarith [(abs_le.1 h2).2]), smul_zero, add_zero]
    · exact absurd hyj (not_le.2 (hy j hj).1)
  obtain ⟨Θ, τ, hΘ, -, -, hΘfix, -, -, hτ, -, hev⟩ := exists_supportedFamily_extending_fixing
    hK.isCompact ((isOpen_columns N c).union (isOpen_free N c)) hKW hf
    (fun y _ => by simp [liftMap]) ((isOpen_lt continuous_const hpi).inter
      (isOpen_lt hpi continuous_const)) (isOpen_lt continuous_const hpi) hhigh
    (fun s hs => hK.injOn_liftMap h hε hc hs)
    (fun s hs y hy => hK.bijective_fderiv_liftMap h hε' hε hc0 hc hs hy)
    hmaps (isClosed_footBalls N c) hfix
    (fun s hs y hy hys => hK.mem_footBalls_of_liftMap h hε hc hs hy hys)
  refine ⟨Θ, hΘ, hΘfix, hev.mono fun p hp => ?_⟩
  rw [hp 1, hτ]

end IsFanned

end FurtherNotions.RelativeHandlebody

end
