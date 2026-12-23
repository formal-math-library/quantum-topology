/-
A twist of space off a circle that carries the standard crossing to its mirror image.
-/
import Canon.Knot.SkeinTriple
import Canon.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The twist of the standard crossing

The two strands of the standard crossing are exchanged by the half turn about the line `x + y = 0`
of the plane `z = 0`, along which they run in opposite directions.  In the coordinates
`s = x - y` along this line and `w = (x + y) + z i` across it, the upper strand is
`w = s + hill s i` and the lower one is `w = -(s + hill s i)`; the mirror images are their
conjugates.  The map `(s, w) ↦ (s, ω w)`, with `ω` the phase `conj v / v` of `v = s + hill s i`
for small `|w|`, the constant `1` for large `|w|` and the direction of the mean of the two in
between, is a diffeomorphism of the complement of the circle `s = 0`, `|w| = 9/4`, the identity
off a compact set of the open cube of half-side `3`, and carries the crossing to its mirror image.

## Main definitions

* `Knot.CrossingTwist.twistMap`, `Knot.CrossingTwist.untwistMap`: the twist and its inverse.
* `Knot.CrossingTwist.tubeMap`: coordinates around the circle.

## Main results

* `Knot.CrossingTwist.twistMap_overArc`, `Knot.CrossingTwist.twistMap_underArc`: the strands.
* `Knot.CrossingTwist.exists_lift_twistMap_tubeMap`: along a small meridian of the circle the
  twist turns once around the circle.
-/

open Set Function
open scoped ContDiff ComplexConjugate

noncomputable section

namespace Knot.CrossingTwist

/-- The coordinate along the axis of the twist. -/
def axisCoord (p : EuclideanSpace ℝ (Fin 3)) : ℝ := p 0 - p 1

/-- The coordinate across the axis of the twist. -/
def planeCoord (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((p 0 + p 1 : ℝ) : ℂ) + (p 2 : ℂ) * Complex.I

/-- The point with given coordinates along and across the axis. -/
def axisPoint (s : ℝ) (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(s + w.re) / 2, (w.re - s) / 2, w.im]

/-- The axis coordinate of `axisPoint s w` is `s`. -/
@[simp] theorem axisCoord_axisPoint (s : ℝ) (w : ℂ) : axisCoord (axisPoint s w) = s := by
  simp [axisCoord, axisPoint]
  ring

/-- The plane coordinate of `axisPoint s w` is `w`. -/
@[simp] theorem planeCoord_axisPoint (s : ℝ) (w : ℂ) : planeCoord (axisPoint s w) = w := by
  simp [planeCoord, axisPoint, Complex.ext_iff]
  ring

/-- A point is rebuilt from its axis and plane coordinates. -/
@[simp] theorem axisPoint_coords (p : EuclideanSpace ℝ (Fin 3)) :
    axisPoint (axisCoord p) (planeCoord p) = p := by
  ext i
  fin_cases i <;> simp [axisPoint, axisCoord, planeCoord]

/-! ### The multiplier -/

/-- The point `s + hill s i` of the upper strand. -/
def strand (s : ℝ) : ℂ := (s : ℂ) + (Skein.hill s : ℂ) * Complex.I

/-- The hill vanishes where `1 ≤ s²`. -/
theorem hill_eq_zero {s : ℝ} (hs : 1 ≤ s * s) : Skein.hill s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The upper strand avoids the axis. -/
theorem strand_ne_zero (s : ℝ) : strand s ≠ 0 := by
  intro h
  have hs : s = 0 := by simpa [strand] using congrArg Complex.re h
  have hh : Skein.hill s = 0 := by simpa [strand] using congrArg Complex.im h
  rw [hs] at hh
  simp [Skein.hill, Real.smoothTransition.one] at hh

/-- The phase that carries the strand to its mirror image. -/
def phase (s : ℝ) : ℂ := conj (strand s) / strand s

/-- The phase carries the strand point to its complex conjugate. -/
theorem phase_mul_strand (s : ℝ) : phase s * strand s = conj (strand s) :=
  div_mul_cancel₀ _ (strand_ne_zero s)

/-- The phase has modulus one. -/
theorem normSq_phase (s : ℝ) : Complex.normSq (phase s) = 1 := by
  rw [phase, map_div₀, Complex.normSq_conj, div_self]
  exact (map_ne_zero Complex.normSq).2 (strand_ne_zero s)

/-- Away from the crossing the phase is one. -/
theorem phase_eq_one {s : ℝ} (hs : 1 ≤ s * s) : phase s = 1 := by
  have h : conj (strand s) = strand s := by
    apply Complex.ext <;> simp [strand, hill_eq_zero hs]
  rw [phase, h, div_self (strand_ne_zero s)]

/-- The weight of the phase, as a function of the square of the distance from the axis. -/
def weight (q : ℝ) : ℝ := Real.smoothTransition ((100 - 16 * q) / 38)

/-- The weight lies between `0` and `1`. -/
theorem weight_mem (q : ℝ) : weight q ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The weight is `1` for squared distances at most `31/8`. -/
theorem weight_eq_one {q : ℝ} (hq : q ≤ 31 / 8) : weight q = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The weight is `0` for squared distances at least `25/4`. -/
theorem weight_eq_zero {q : ℝ} (hq : 25 / 4 ≤ q) : weight q = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The weight is `1/2` exactly at squared distance `81/16`. -/
theorem weight_eq_half_iff {q : ℝ} : weight q = 1 / 2 ↔ q = 81 / 16 := by
  rw [weight, Real.smoothTransition_eq_half_iff]
  constructor <;> intro h <;> linarith

/-- The weight is at least `1/2` inside the circle of squared radius `81/16`. -/
theorem half_le_weight {q : ℝ} (hq : q ≤ 81 / 16) : 1 / 2 ≤ weight q := by
  rcases hq.eq_or_lt with h | h
  · exact (weight_eq_half_iff.2 h).ge
  · exact (Real.half_lt_smoothTransition (by linarith)).le

/-- The weight is at most `1/2` outside the circle of squared radius `81/16`. -/
theorem weight_le_half {q : ℝ} (hq : 81 / 16 ≤ q) : weight q ≤ 1 / 2 := by
  rcases hq.eq_or_lt with h | h
  · exact (weight_eq_half_iff.2 h.symm).le
  · exact (Real.smoothTransition_lt_half (by linarith)).le

/-- The mean of the phase and of `1`. -/
def blend (s q : ℝ) : ℂ := (weight q : ℂ) * (phase s - 1) + 1

/-- The mean vanishes exactly on the circle. -/
theorem blend_eq_zero_iff {s q : ℝ} : blend s q = 0 ↔ s = 0 ∧ q = 81 / 16 := by
  constructor
  · intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [blend] at hre him
    have hn := normSq_phase s
    rw [Complex.normSq_apply] at hn
    rcases him with hw | hi
    · rw [hw] at hre
      simp at hre
    have hsq : ((phase s).re - 1) * ((phase s).re + 1) = 0 := by
      rw [hi] at hn
      nlinarith
    rcases mul_eq_zero.1 hsq with h1 | h1
    · rw [h1] at hre
      simp at hre
    have hw : weight q = 1 / 2 := by nlinarith
    have hm : phase s = -1 := Complex.ext (by simp; linarith) (by simp [hi])
    have h2 := phase_mul_strand s
    rw [hm] at h2
    exact ⟨by simpa [strand, self_eq_neg, eq_comm] using congrArg Complex.re h2,
      weight_eq_half_iff.1 hw⟩
  · rintro ⟨rfl, rfl⟩
    have h1 : phase 0 = -1 := by
      have h : Skein.hill 0 = 1 := by simp [Skein.hill, Real.smoothTransition.one]
      have h' : strand 0 = Complex.I := by simp [strand, h]
      rw [phase, h', Complex.conj_I, neg_div, div_self Complex.I_ne_zero]
    rw [blend, h1, weight_eq_half_iff.2 rfl]
    norm_num

/-- The multiplier of the twist. -/
def multiplier (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  blend (axisCoord p) (Complex.normSq (planeCoord p)) /
    (‖blend (axisCoord p) (Complex.normSq (planeCoord p))‖ : ℂ)

/-- The points of the circle that the twist leaves out. -/
def coreSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | axisCoord p = 0 ∧ Complex.normSq (planeCoord p) = 81 / 16}

/-- Off the core circle the mean of phase and `1` does not vanish. -/
theorem blend_ne_zero {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ coreSet) :
    blend (axisCoord p) (Complex.normSq (planeCoord p)) ≠ 0 :=
  fun h => hp (blend_eq_zero_iff.1 h)

/-- Off the core circle the multiplier has modulus one. -/
theorem normSq_multiplier {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ coreSet) :
    Complex.normSq (multiplier p) = 1 := by
  rw [multiplier, map_div₀, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, sq,
    div_self (mul_ne_zero (norm_ne_zero_iff.2 (blend_ne_zero hp))
      (norm_ne_zero_iff.2 (blend_ne_zero hp)))]

/-- The twist. -/
def twistMap (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  axisPoint (axisCoord p) (multiplier p * planeCoord p)

/-- The inverse twist. -/
def untwistMap (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  axisPoint (axisCoord p) (conj (multiplier p) * planeCoord p)

/-- The twist keeps the squared distance from the axis. -/
theorem normSq_twistMap {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ coreSet) :
    Complex.normSq (planeCoord (twistMap p)) = Complex.normSq (planeCoord p) := by
  rw [twistMap, planeCoord_axisPoint, map_mul, normSq_multiplier hp, one_mul]

/-- The inverse twist keeps the squared distance from the axis. -/
theorem normSq_untwistMap {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ coreSet) :
    Complex.normSq (planeCoord (untwistMap p)) = Complex.normSq (planeCoord p) := by
  rw [untwistMap, planeCoord_axisPoint, map_mul, Complex.normSq_conj, normSq_multiplier hp,
    one_mul]

/-- The twist sends points off the core circle to points off it. -/
theorem twistMap_notMem_coreSet {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ coreSet) :
    twistMap p ∉ coreSet := fun h => hp ⟨by simpa [twistMap] using h.1,
  by rw [← normSq_twistMap hp]; exact h.2⟩

/-- The inverse twist sends points off the core circle to points off it. -/
theorem untwistMap_notMem_coreSet {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ coreSet) :
    untwistMap p ∉ coreSet := fun h => hp ⟨by simpa [untwistMap] using h.1,
  by rw [← normSq_untwistMap hp]; exact h.2⟩

/-- The multiplier takes the same value at a point and at its twisted image. -/
theorem multiplier_twistMap {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ coreSet) :
    multiplier (twistMap p) = multiplier p := by
  unfold multiplier
  rw [normSq_twistMap hp]
  simp [twistMap]

/-- The multiplier takes the same value at a point and at its untwisted image. -/
theorem multiplier_untwistMap {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ coreSet) :
    multiplier (untwistMap p) = multiplier p := by
  unfold multiplier
  rw [normSq_untwistMap hp]
  simp [untwistMap]

/-- Off the core circle the inverse twist undoes the twist. -/
theorem untwistMap_twistMap {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ coreSet) :
    untwistMap (twistMap p) = p := by
  rw [untwistMap, multiplier_twistMap hp]
  simp only [twistMap, axisCoord_axisPoint, planeCoord_axisPoint]
  rw [← mul_assoc, ← Complex.normSq_eq_conj_mul_self, normSq_multiplier hp, Complex.ofReal_one,
    one_mul, axisPoint_coords]

/-- Off the core circle the twist undoes the inverse twist. -/
theorem twistMap_untwistMap {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ coreSet) :
    twistMap (untwistMap p) = p := by
  rw [twistMap, multiplier_untwistMap hp]
  simp only [untwistMap, axisCoord_axisPoint, planeCoord_axisPoint]
  rw [← mul_assoc, Complex.mul_conj, normSq_multiplier hp, Complex.ofReal_one, one_mul,
    axisPoint_coords]

/-! ### The support -/

/-- A compact set of the open cube outside which the twist is the identity. -/
def supportSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | axisCoord p * axisCoord p ≤ 1 ∧ Complex.normSq (planeCoord p) ≤ 25 / 4}

/-- The core circle lies in the support of the twist. -/
theorem coreSet_subset_supportSet : coreSet ⊆ supportSet := fun p hp =>
  ⟨by rw [hp.1]; norm_num, by rw [hp.2]; norm_num⟩

/-- The support lies in the open cube of half-side `3`. -/
theorem abs_lt_of_mem_supportSet {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ supportSet) (k : Fin 3) :
    |p k| < 3 := by
  obtain ⟨h1, h2⟩ := hp
  simp [axisCoord, planeCoord, Complex.normSq_apply] at h1 h2
  have hs : -1 ≤ p 0 - p 1 ∧ p 0 - p 1 ≤ 1 := by constructor <;> nlinarith
  have hP : -(5 / 2) ≤ p 0 + p 1 ∧ p 0 + p 1 ≤ 5 / 2 := by
    constructor <;> nlinarith [mul_self_nonneg (p 2)]
  have hz : -(5 / 2) ≤ p 2 ∧ p 2 ≤ 5 / 2 := by
    constructor <;> nlinarith [mul_self_nonneg (p 0 + p 1)]
  rw [abs_lt]
  fin_cases k <;> constructor <;> simp <;>
    nlinarith

/-- The support of the twist is closed. -/
theorem isClosed_supportSet : IsClosed supportSet := by
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => axisCoord p := by
    unfold axisCoord; fun_prop
  have h2 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => planeCoord p := by
    unfold planeCoord; fun_prop
  exact (isClosed_le (h1.mul h1) continuous_const).inter
    (isClosed_le (Complex.continuous_normSq.comp h2) continuous_const)

/-- Outside the support the multiplier is `1`. -/
theorem multiplier_eq_one {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ supportSet) :
    multiplier p = 1 := by
  have h : blend (axisCoord p) (Complex.normSq (planeCoord p)) = 1 := by
    by_cases h1 : axisCoord p * axisCoord p ≤ 1
    · have h2 : 25 / 4 < Complex.normSq (planeCoord p) := not_le.1 fun h2 => hp ⟨h1, h2⟩
      simp [blend, weight_eq_zero h2.le]
    · simp [blend, phase_eq_one (not_le.1 h1).le]
  rw [multiplier, h, norm_one, Complex.ofReal_one, div_one]

/-- Outside the support the twist is the identity. -/
theorem twistMap_eq_self {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ supportSet) :
    twistMap p = p := by
  rw [twistMap, multiplier_eq_one hp, one_mul, axisPoint_coords]

/-- Outside the support the inverse twist is the identity. -/
theorem untwistMap_eq_self {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ supportSet) :
    untwistMap p = p := by
  rw [untwistMap, multiplier_eq_one hp, map_one, one_mul, axisPoint_coords]

/-- The twist keeps the support away from the core circle inside itself. -/
theorem twistMap_mem_supportSet {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ supportSet)
    (hc : p ∉ coreSet) : twistMap p ∈ supportSet :=
  ⟨by simpa [twistMap] using hp.1, by rw [normSq_twistMap hc]; exact hp.2⟩

/-- Points on the axis are fixed. -/
theorem twistMap_of_planeCoord_eq_zero {p : EuclideanSpace ℝ (Fin 3)} (hp : planeCoord p = 0) :
    twistMap p = p := by
  rw [twistMap, hp, mul_zero, ← hp, axisPoint_coords]

/-! ### Smoothness -/

/-- The upper strand point depends smoothly on its parameter. -/
theorem contDiff_strand : ContDiff ℝ ∞ strand :=
  Complex.ofRealCLM.contDiff.add
    ((Complex.ofRealCLM.contDiff.comp
      (Real.smoothTransition.contDiff.comp
        (contDiff_const.sub (contDiff_id.mul contDiff_id)))).mul contDiff_const)

/-- The phase depends smoothly on its parameter. -/
theorem contDiff_phase : ContDiff ℝ ∞ phase :=
  (Complex.conjCLE.contDiff.comp contDiff_strand).mul (contDiff_strand.inv strand_ne_zero)

/-- The axis coordinate is smooth. -/
theorem contDiff_axisCoord : ContDiff ℝ ∞ axisCoord := by
  unfold axisCoord; fun_prop

/-- The plane coordinate is smooth. -/
theorem contDiff_planeCoord : ContDiff ℝ ∞ planeCoord :=
  (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞
    fun p : EuclideanSpace ℝ (Fin 3) => p 0 + p 1)).add
    ((Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞
      fun p : EuclideanSpace ℝ (Fin 3) => p 2)).mul contDiff_const)

/-- The point with given coordinates depends smoothly on them. -/
theorem contDiff_axisPoint : ContDiff ℝ ∞ fun x : ℝ × ℂ => axisPoint x.1 x.2 := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℂ => x.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℂ => x.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simpa [axisPoint] using (contDiff_fst.add h1).div_const 2
  · simpa [axisPoint] using (h1.sub contDiff_fst).div_const 2
  · simpa [axisPoint] using h2

/-- The multiplier is smooth off the circle. -/
theorem contDiffAt_multiplier {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ coreSet) :
    ContDiffAt ℝ ∞ multiplier p := by
  have hq : ContDiff ℝ ∞ fun p => Complex.normSq (planeCoord p) := by
    simpa only [Complex.normSq_eq_norm_sq] using contDiff_planeCoord.norm_sq ℝ
  have hb : ContDiff ℝ ∞ fun p => blend (axisCoord p) (Complex.normSq (planeCoord p)) :=
    ((Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_const.mul hq)).div_const 38))).mul
        ((contDiff_phase.comp contDiff_axisCoord).sub contDiff_const)).add contDiff_const
  exact hb.contDiffAt.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp p
    (hb.contDiffAt.norm ℝ (blend_ne_zero hp))).inv
      (by simpa using blend_ne_zero hp))

/-- The twist is smooth off the circle. -/
theorem contDiffAt_twistMap {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ coreSet) :
    ContDiffAt ℝ ∞ twistMap p :=
  contDiff_axisPoint.contDiffAt.comp p
    (contDiff_axisCoord.contDiffAt.prodMk
      ((contDiffAt_multiplier hp).mul contDiff_planeCoord.contDiffAt))

/-- The inverse twist is smooth off the circle. -/
theorem contDiffAt_untwistMap {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ coreSet) :
    ContDiffAt ℝ ∞ untwistMap p :=
  contDiff_axisPoint.contDiffAt.comp p
    (contDiff_axisCoord.contDiffAt.prodMk
      ((Complex.conjCLE.contDiff.contDiffAt.comp p (contDiffAt_multiplier hp)).mul
        contDiff_planeCoord.contDiffAt))

/-! ### The strands -/

/-- The coordinates of the upper arc at time `t` are `t` and `strand t`. -/
theorem coords_overArc (t : ℝ) :
    axisCoord (overArc t) = t ∧ planeCoord (overArc t) = strand t := by
  simp [axisCoord, planeCoord, overArc, strand]

/-- The coordinates of the lower arc at time `t` are `-t` and `-strand (-t)`. -/
theorem coords_underArc (t : ℝ) :
    axisCoord (underArc t) = -t ∧ planeCoord (underArc t) = -strand (-t) := by
  refine ⟨by simp [axisCoord, underArc], ?_⟩
  simp [planeCoord, underArc, strand, Skein.hill]
  ring

/-- The mirror keeps the axis coordinate and conjugates the plane coordinate. -/
theorem coords_mirrorMap (p : EuclideanSpace ℝ (Fin 3)) :
    axisCoord (mirrorMap p) = axisCoord p ∧ planeCoord (mirrorMap p) = conj (planeCoord p) := by
  simp [axisCoord, planeCoord, mirrorMap_apply]

/-- Near the crossing the multiplier is the phase. -/
theorem multiplier_eq_phase_of_normSq_le {p : EuclideanSpace ℝ (Fin 3)}
    (hp : Complex.normSq (planeCoord p) ≤ 31 / 8) : multiplier p = phase (axisCoord p) := by
  have h : blend (axisCoord p) (Complex.normSq (planeCoord p)) = phase (axisCoord p) := by
    simp [blend, weight_eq_one hp]
  have hn : ‖phase (axisCoord p)‖ = 1 := by
    rw [Complex.norm_def, normSq_phase, Real.sqrt_one]
  rw [multiplier, h, hn, Complex.ofReal_one, div_one]

/-- For `s² ≤ 1` the strand point has squared modulus at most `2`. -/
theorem normSq_strand_le {s : ℝ} (hs : s * s ≤ 1) : Complex.normSq (strand s) ≤ 2 := by
  have h0 : 0 ≤ Skein.hill s := Real.smoothTransition.nonneg _
  have h1 : Skein.hill s ≤ 1 := Real.smoothTransition.le_one _
  simp [strand, Complex.normSq_apply]
  nlinarith

/-- The strands miss the circle and the twist carries them to their mirror images. -/
theorem twistMap_of_strand {p : EuclideanSpace ℝ (Fin 3)}
    (hp : planeCoord p = strand (axisCoord p) ∨ planeCoord p = -strand (axisCoord p)) :
    p ∉ coreSet ∧ twistMap p = mirrorMap p := by
  set s := axisCoord p with hs
  have hn : Complex.normSq (planeCoord p) = Complex.normSq (strand s) := by
    rcases hp with h | h <;> simp [h]
  have hmirror : mirrorMap p = axisPoint s (conj (planeCoord p)) := by
    rw [← axisPoint_coords (mirrorMap p), (coords_mirrorMap p).1, (coords_mirrorMap p).2]
  have hconj : phase s * planeCoord p = conj (planeCoord p) := by
    rcases hp with h | h <;> rw [h] <;> simp [phase_mul_strand]
  by_cases hs1 : s * s ≤ 1
  · have hle := normSq_strand_le hs1
    refine ⟨fun hc => ?_, ?_⟩
    · rw [hc.2] at hn
      linarith
    · rw [twistMap, multiplier_eq_phase_of_normSq_le (by linarith), hconj, hmirror]
  · have hns : p ∉ supportSet := fun h => hs1 h.1
    refine ⟨fun hc => hns (coreSet_subset_supportSet hc), ?_⟩
    rw [twistMap_eq_self hns, hmirror, ← hconj, phase_eq_one (not_le.1 hs1).le, one_mul,
      axisPoint_coords]

/-- The upper arc misses the core circle and the twist carries it to its mirror image. -/
theorem twistMap_overArc (t : ℝ) :
    overArc t ∉ coreSet ∧ twistMap (overArc t) = mirrorMap (overArc t) :=
  twistMap_of_strand (Or.inl (by rw [(coords_overArc t).1, (coords_overArc t).2]))

/-- The lower arc misses the core circle and the twist carries it to its mirror image. -/
theorem twistMap_underArc (t : ℝ) :
    underArc t ∉ coreSet ∧ twistMap (underArc t) = mirrorMap (underArc t) :=
  twistMap_of_strand (Or.inr (by rw [(coords_underArc t).1, (coords_underArc t).2]))

/-! ### Coordinates around the circle -/

/-- Coordinates around the circle: `t` runs along it and `w` across it. -/
def tubeMap (x : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  axisPoint x.2.re (((9 / 4 + x.2.im / 4 : ℝ) : ℂ) * Complex.exp (x.1 * Complex.I))

/-- The coordinates around the circle are smooth. -/
theorem contDiff_tubeMap : ContDiff ℝ ∞ tubeMap := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℂ => x.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℂ => x.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  exact contDiff_axisPoint.comp (h1.prodMk
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add (h2.div_const 4))).mul
      (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
        contDiff_const))))

/-- The axis coordinate of a point in tube coordinates is the real part of the normal coordinate. -/
@[simp] theorem axisCoord_tubeMap (x : ℝ × ℂ) : axisCoord (tubeMap x) = x.2.re :=
  axisCoord_axisPoint _ _

/-- The squared distance from the axis of a point in tube coordinates is `(9/4 + Im w / 4)²`. -/
theorem normSq_tubeMap (x : ℝ × ℂ) :
    Complex.normSq (planeCoord (tubeMap x)) = (9 / 4 + x.2.im / 4) ^ 2 := by
  rw [tubeMap, planeCoord_axisPoint, map_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq
    (Complex.exp _), Complex.norm_exp_ofReal_mul_I]
  ring

/-- The tube coordinates have period `2π` along the circle. -/
theorem tubeMap_periodic (t : ℝ) (w : ℂ) : tubeMap (t + 2 * Real.pi, w) = tubeMap (t, w) := by
  simp only [tubeMap]
  congr 2
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- In tube coordinates with `‖w‖ < 9` the core circle is exactly `w = 0`. -/
theorem tubeMap_mem_coreSet_iff {x : ℝ × ℂ} (hx : ‖x.2‖ < 9) :
    tubeMap x ∈ coreSet ↔ x.2 = 0 := by
  have hi := (Complex.abs_im_le_norm x.2).trans_lt hx
  rw [abs_lt] at hi
  simp only [coreSet, mem_ofPred_eq, axisCoord_tubeMap, normSq_tubeMap, Complex.ext_iff,
    Complex.zero_re, Complex.zero_im]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => by rw [h]; norm_num⟩
  nlinarith

/-- The coordinates are injective up to the period. -/
theorem tubeMap_injective {s t : ℝ} {w w' : ℂ} (hw : ‖w‖ < 9) (hw' : ‖w'‖ < 9)
    (h : tubeMap (s, w) = tubeMap (t, w')) :
    w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h1 := congrArg axisCoord h
  have h2 := congrArg planeCoord h
  simp only [axisCoord_tubeMap] at h1
  simp only [tubeMap, planeCoord_axisPoint] at h2
  have hi := (Complex.abs_im_le_norm w).trans_lt hw
  have hi' := (Complex.abs_im_le_norm w').trans_lt hw'
  rw [abs_lt] at hi hi'
  have h3 := congrArg (fun z : ℂ => ‖z‖) h2
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs] at h3
  rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at h3
  have him : w.im = w'.im := by linarith
  refine ⟨Complex.ext h1 him, ?_⟩
  rw [him] at h2
  have h4 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith)) h2
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
  exact ⟨k, by
    have := congrArg Complex.im hk
    simp at this
    linarith⟩

/-- A point `hill s - s i` in the closed right half-plane, the strand turned by a quarter. -/
def turnedStrand (s : ℝ) : ℂ := (Skein.hill s : ℂ) - (s : ℂ) * Complex.I

/-- The phase is `exp (i (π - 2 arg (turnedStrand s)))`. -/
theorem phase_eq_exp (s : ℝ) :
    phase s = Complex.exp ((Real.pi - 2 * Complex.arg (turnedStrand s) : ℝ) * Complex.I) := by
  set v := turnedStrand s with hv
  have hI : strand s = Complex.I * v := by
    simp [hv, turnedStrand, strand, Complex.ext_iff]
  have hv0 : v ≠ 0 := fun h => strand_ne_zero s (by rw [hI, h, mul_zero])
  have hpol := Complex.norm_mul_exp_arg_mul_I v
  have hc : conj v = (‖v‖ : ℂ) * Complex.exp (-(Complex.arg v : ℂ) * Complex.I) := by
    conv_lhs => rw [← hpol]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, neg_mul, mul_neg]
  rw [phase, hI, map_mul, Complex.conj_I, div_eq_iff (mul_ne_zero Complex.I_ne_zero hv0), hc]
  push_cast
  conv_rhs => enter [2, 2]; rw [← hpol]
  rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, neg_mul (Complex.arg v : ℂ),
    Complex.exp_neg, mul_assoc 2, two_mul, Complex.exp_add]
  field_simp [Complex.exp_ne_zero, Complex.I_ne_zero]

/-- **Along a small meridian of the circle the twist turns once around it.** -/
theorem exists_lift_twistMap_tubeMap {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℝ → ℝ, Continuous L ∧ L (2 * Real.pi) = L 0 + 2 * Real.pi ∧
      ∀ t ∈ Icc 0 (2 * Real.pi), ∀ a : ℝ,
        twistMap (tubeMap (a, δ * Complex.exp (t * Complex.I))) =
          tubeMap (a + L t, δ * Complex.exp (t * Complex.I)) := by
  let sT : ℝ → ℝ := fun t => δ * Real.cos t
  let qU : ℝ → ℝ := fun t => (9 / 4 + δ * |Real.sin t| / 4) ^ 2
  let qD : ℝ → ℝ := fun t => (9 / 4 - δ * |Real.sin t| / 4) ^ 2
  let g : ℝ → ℂ := fun t =>
    (weight (qD t) : ℂ) + ((1 - weight (qD t) : ℝ) : ℂ) * conj (phase (sT t))
  let top : ℝ → ℝ := fun t => Complex.arg (blend (sT t) (qU t))
  let bot : ℝ → ℝ := fun t =>
    Real.pi - 2 * Complex.arg (turnedStrand (sT t)) + Complex.arg (g t)
  have hsin : ∀ t, |Real.sin t| ≤ 1 := Real.abs_sin_le_one
  have hqU : ∀ t, 81 / 16 ≤ qU t := fun t => by
    have := abs_nonneg (Real.sin t)
    show _ ≤ (_ : ℝ) ^ 2
    nlinarith [mul_nonneg hδ.le this]
  have hqD : ∀ t, qD t ≤ 81 / 16 := fun t => by
    have := mul_nonneg hδ.le (abs_nonneg (Real.sin t))
    have := mul_le_mul hδ1 (hsin t) (abs_nonneg _) zero_le_one
    show (_ : ℝ) ^ 2 ≤ _
    nlinarith
  have hne : ∀ t, ∀ q, (q = qU t ∨ q = qD t) → blend (sT t) q ≠ 0 := by
    intro t q hq h
    obtain ⟨hc, hq'⟩ := blend_eq_zero_iff.1 h
    have hcos : Real.cos t = 0 := by
      rcases mul_eq_zero.1 hc with h | h
      · linarith
      · exact h
    have hs : |Real.sin t| = 1 := by
      have := Real.sin_sq_add_cos_sq t
      rw [hcos] at this
      have h1 : |Real.sin t| ^ 2 = 1 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg (Real.sin t)]
    rcases hq with rfl | rfl <;> simp only [qU, qD, hs] at hq' <;> nlinarith
  have hmg : ∀ t, blend (sT t) (qD t) = phase (sT t) * g t := by
    intro t
    have h := Complex.mul_conj (phase (sT t))
    rw [normSq_phase, Complex.ofReal_one] at h
    simp only [blend, g]
    push_cast
    linear_combination (-(1 - (weight (qD t) : ℂ))) * h
  have hg0 : ∀ t, g t ≠ 0 := fun t h => hne t _ (Or.inr rfl) (by rw [hmg, h, mul_zero])
  have hre : ∀ s, -1 ≤ (phase s).re := fun s => by
    have h := normSq_phase s
    rw [Complex.normSq_apply] at h
    nlinarith [mul_self_nonneg (phase s).im]
  have hUre : ∀ t, 0 ≤ (blend (sT t) (qU t)).re := fun t => by
    have := weight_le_half (hqU t)
    have := (weight_mem (qU t)).1
    have := hre (sT t)
    simp [blend]
    nlinarith
  have hgre : ∀ t, 0 ≤ (g t).re := fun t => by
    have := half_le_weight (hqD t)
    have := (weight_mem (qD t)).2
    have := hre (sT t)
    simp [g]
    nlinarith
  have hVre : ∀ s, 0 ≤ (turnedStrand s).re := fun s => by
    simp [turnedStrand, Real.smoothTransition.nonneg, Skein.hill]
  have hslit : ∀ z : ℂ, 0 ≤ z.re → z ≠ 0 → z ∈ Complex.slitPlane := fun z hz h0 => by
    rw [Complex.mem_slitPlane_iff]
    by_contra hc
    push Not at hc
    exact h0 (Complex.ext (le_antisymm hc.1 hz) hc.2)
  have hV0 : ∀ s, turnedStrand s ≠ 0 := fun s h => strand_ne_zero s (by
    simp [turnedStrand, strand, Complex.ext_iff] at h ⊢
    exact ⟨h.2, h.1⟩)
  have hcm : Continuous fun t => phase (sT t) :=
    contDiff_phase.continuous.comp (continuous_const.mul Real.continuous_cos)
  have hcw : ∀ q : ℝ → ℝ, Continuous q → Continuous fun t => weight (q t) := fun q hq =>
    Real.smoothTransition.continuous.comp
      ((continuous_const.sub (continuous_const.mul hq)).div_const _)
  have hqUc : Continuous qU := by fun_prop
  have hqDc : Continuous qD := by fun_prop
  have htopc : Continuous top := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have hc : Continuous fun t => blend (sT t) (qU t) :=
      ((Complex.continuous_ofReal.comp (hcw _ hqUc)).mul (hcm.sub continuous_const)).add
        continuous_const
    exact (Complex.continuousAt_arg (hslit _ (hUre t) (hne t _ (Or.inl rfl)))).comp
      (f := fun t => blend (sT t) (qU t)) hc.continuousAt
  have hbotc : Continuous bot := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have hc : Continuous g :=
      (Complex.continuous_ofReal.comp (hcw _ hqDc)).add ((Complex.continuous_ofReal.comp
        (continuous_const.sub (hcw _ hqDc))).mul (Complex.continuous_conj.comp hcm))
    have hv : Continuous fun t => turnedStrand (sT t) := by
      unfold turnedStrand Skein.hill
      fun_prop
    exact (continuousAt_const.sub (continuousAt_const.mul
      ((Complex.continuousAt_arg (hslit _ (hVre _) (hV0 _))).comp
        (f := fun t => turnedStrand (sT t)) hv.continuousAt))).add
      ((Complex.continuousAt_arg (hslit _ (hgre t) (hg0 t))).comp (f := g) hc.continuousAt)
  have htop : ∀ t, Complex.exp (top t * Complex.I) =
      blend (sT t) (qU t) / (‖blend (sT t) (qU t)‖ : ℂ) := fun t => by
    rw [eq_div_iff (by simpa using hne t _ (Or.inl rfl)), mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I _
  have hbot : ∀ t, Complex.exp (bot t * Complex.I) =
      blend (sT t) (qD t) / (‖blend (sT t) (qD t)‖ : ℂ) := fun t => by
    have hn : ‖phase (sT t)‖ = 1 := by rw [Complex.norm_def, normSq_phase, Real.sqrt_one]
    rw [hmg, norm_mul, hn, one_mul, eq_div_iff (by simpa using hg0 t)]
    simp only [bot, Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [← phase_eq_exp, mul_assoc, mul_comm _ (‖g t‖ : ℂ), Complex.norm_mul_exp_arg_mul_I]
  have hjunction : ∀ t, Real.sin t = 0 → ∃ k : ℤ, top t - bot t = k * (2 * Real.pi) := by
    intro t ht
    have hq : qU t = qD t := by simp [qU, qD, ht]
    have h := (htop t).trans (by rw [hq, ← hbot t])
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simp at this
    linarith
  have hb : ∀ z : ℂ, 0 ≤ z.re → |Complex.arg z| ≤ Real.pi / 2 := fun z hz =>
    Complex.abs_arg_le_pi_div_two_iff.2 hz
  have hpi := Real.pi_pos
  -- the junction at `π`
  have hπ : top Real.pi = bot Real.pi := by
    obtain ⟨k, hk⟩ := hjunction Real.pi Real.sin_pi
    have hv : 0 < Complex.arg (turnedStrand (sT Real.pi)) := by
      have him : 0 < (turnedStrand (sT Real.pi)).im := by simp [turnedStrand, sT, hδ]
      refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 him.le) fun h => ?_
      have := (Complex.arg_eq_zero_iff.1 h.symm).2
      linarith
    have hv' := abs_le.1 (hb _ (hVre (sT Real.pi)))
    have hg' := abs_le.1 (hb _ (hgre Real.pi))
    have hu := abs_le.1 (hb _ (hUre Real.pi))
    have h1 : -(2 * Real.pi) < top Real.pi - bot Real.pi := by
      simp only [top, bot]; linarith
    have h2 : top Real.pi - bot Real.pi < 2 * Real.pi := by
      simp only [top, bot]; linarith
    rw [hk] at h1 h2
    have hk1 : (-1 : ℝ) < k := by nlinarith
    have hk2 : (k : ℝ) < 1 := by nlinarith
    have hk0 : k = 0 := by
      have a : (-1 : ℤ) < k := by exact_mod_cast hk1
      have b : k < (1 : ℤ) := by exact_mod_cast hk2
      omega
    rw [hk0, Int.cast_zero, zero_mul] at hk
    linarith
  -- the junction at `2π`
  have h2π : bot (2 * Real.pi) = top 0 + 2 * Real.pi := by
    have e : top (2 * Real.pi) = top 0 := by simp [top, sT, qU]
    obtain ⟨k, hk⟩ := hjunction (2 * Real.pi) Real.sin_two_pi
    have hv : Complex.arg (turnedStrand (sT (2 * Real.pi))) < 0 :=
      Complex.arg_neg_iff.2 (by simp [turnedStrand, sT, hδ])
    have hv' := abs_le.1 (hb _ (hVre (sT (2 * Real.pi))))
    have hg' := abs_le.1 (hb _ (hgre (2 * Real.pi)))
    have hu := abs_le.1 (hb _ (hUre (2 * Real.pi)))
    have h1 : top (2 * Real.pi) - bot (2 * Real.pi) < 0 := by
      simp only [top, bot]; linarith
    have h2 : -(4 * Real.pi) < top (2 * Real.pi) - bot (2 * Real.pi) := by
      simp only [top, bot]; linarith
    rw [hk] at h1 h2
    have hk1 : (-2 : ℝ) < k := by nlinarith
    have hk2 : (k : ℝ) < 0 := by nlinarith
    have hk0 : k = -1 := by
      have a : (-2 : ℤ) < k := by exact_mod_cast hk1
      have b : k < (0 : ℤ) := by exact_mod_cast hk2
      omega
    rw [hk0, e] at hk
    push_cast at hk
    linarith
  refine ⟨fun t => if t ≤ Real.pi then top t else bot t,
    continuous_if_le continuous_id continuous_const htopc.continuousOn hbotc.continuousOn
      (fun t ht => by rw [show t = Real.pi from ht]; exact hπ), ?_, ?_⟩
  · simp only
    rw [if_neg (by linarith), if_pos hpi.le, h2π]
  intro t ht a
  have hwre : ((δ : ℂ) * Complex.exp (t * Complex.I)).re = sT t := by
    simp [sT, Complex.exp_ofReal_mul_I_re]
  have hwim : ((δ : ℂ) * Complex.exp (t * Complex.I)).im = δ * Real.sin t := by
    simp [Complex.exp_ofReal_mul_I_im]
  have hmul : multiplier (tubeMap (a, δ * Complex.exp (t * Complex.I))) =
      Complex.exp (((if t ≤ Real.pi then top t else bot t : ℝ) : ℂ) * Complex.I) := by
    unfold multiplier
    rw [axisCoord_tubeMap, normSq_tubeMap]
    simp only [hwre, hwim]
    split_ifs with h
    · rw [htop]
      have : qU t = (9 / 4 + δ * Real.sin t / 4) ^ 2 := by
        simp [qU, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 h)]
      rw [this]
    · rw [hbot]
      have hs : Real.sin t ≤ 0 := by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (x := t - Real.pi) (by linarith)
          (by linarith [ht.2])
        rw [Real.sin_sub_pi] at this
        linarith
      have : qD t = (9 / 4 + δ * Real.sin t / 4) ^ 2 := by
        simp [qD, abs_of_nonpos hs]
        ring
      rw [this]
  rw [twistMap, hmul, axisCoord_tubeMap]
  simp only [tubeMap, planeCoord_axisPoint]
  rw [Complex.ofReal_add a, add_mul (a : ℂ), Complex.exp_add]
  congr 1
  ring

end Knot.CrossingTwist
