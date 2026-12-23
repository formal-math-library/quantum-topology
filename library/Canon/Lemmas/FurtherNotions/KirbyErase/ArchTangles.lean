/-
The framed tangles of the nested cups above a standing 1-handle and of the cap between its innermost
legs.
-/
import Canon.Lemmas.FurtherNotions.KirbyErase.CupGraph
import Canon.Lemmas.FurtherNotions.KirbyErase.NestedWord
import Canon.Lemmas.Tangle.FramedEnds

/-!
# The tangles of the cups and of the cap

Arches that do not meet form a framed tangle with the blackboard framing.  The nested cups above a
standing 1-handle are drawn by nested minima, and the cap between its innermost legs by a maximum.

## Main definitions

* `FurtherNotions.KirbyErase.archCurve`: an arch as a curve in space.
* `FurtherNotions.KirbyErase.IsArches.tangle`: the framed tangle of some arches.

## Main results

* `FurtherNotions.KirbyErase.exists_cupTangle`: the framed tangle of the nested cups.
* `FurtherNotions.KirbyErase.exists_capTangle`: the framed tangle of the cap.
-/

open Set TangleB
open FurtherNotions.KirbyHandles FurtherNotions.KirbyHandles.Undotted
open scoped ContDiff

noncomputable section

namespace FurtherNotions.KirbyErase

variable {b h c v v' x₀ w r : ℝ} {n : ℕ}

/-- An arch of nonzero width that turns passes through no point twice. -/
theorem arch_injective (hb : b ≠ 0) (hc : c ≠ 0) : Function.Injective (arch b h c) := by
  intro v v' e
  have h1 : v ^ 2 = v' ^ 2 := by
    have := congrArg Prod.snd e
    simpa [arch, hc] using this
  have h2 := congrArg Prod.fst e
  have h3 := (Real.sqrt_pos.2 (flare_pos (v' ^ 2))).ne'
  simp only [arch, h1] at h2
  field_simp at h2
  exact h2

/-- An arch is on the right of its middle line after its turning point. -/
theorem fst_arch_pos_iff (hb : 0 < b) : 0 < (arch b h c v).1 ↔ 0 < v := by
  have h3 := Real.sqrt_pos.2 (flare_pos (v ^ 2))
  rw [arch, mul_pos_iff_of_pos_left hb, div_pos_iff_of_pos_right h3]

/-- An arch is on the left of its middle line before its turning point. -/
theorem fst_arch_neg_iff (hb : 0 < b) : (arch b h c v).1 < 0 ↔ v < 0 := by
  rw [← neg_pos, ← neg_pos (a := v), ← fst_arch_pos_iff (v := -v) (h := h) (c := c) hb, arch_neg]

/-- An arch of half width `b` stays within the distance `b` of its middle line. -/
theorem abs_fst_arch_le (hb : 0 < b) : |(arch b h c v).1| ≤ b := by
  have h3 := Real.sqrt_pos.2 (flare_pos (v ^ 2))
  rw [arch, abs_mul, abs_of_pos hb, abs_div, abs_of_pos h3]
  exact mul_le_of_le_one_right hb.le
    (div_le_one_of_le₀ (Real.abs_le_sqrt (le_flare (v ^ 2))) h3.le)

/-- At its turning point an arch moves sideways with the speed `b`. -/
theorem hasDerivAt_fst_arch_zero (b h c : ℝ) : HasDerivAt (fun v => (arch b h c v).1) b 0 := by
  have h1 : ContDiff ℝ ∞ fun v : ℝ => √(flare (v ^ 2)) :=
    (contDiff_flare.comp (contDiff_id.pow 2)).sqrt fun v => (flare_pos _).ne'
  have h2 : √(flare 0) = 1 := by rw [flare_of_nonpos le_rfl, Real.sqrt_one]
  have h3 := ((hasDerivAt_id (0 : ℝ)).div (h1.differentiable (by simp) 0).hasDerivAt
    (by simp [h2])).const_mul b
  refine h3.congr_deriv ?_
  simp [h2]

/-- The legs of an arch are vertical. -/
theorem hasDerivAt_fst_arch_of_one_lt (hv : 1 < |v|) :
    HasDerivAt (fun v => (arch b h c v).1) 0 v := by
  obtain hv | hv := lt_abs.1 hv
  · refine (hasDerivAt_const v b).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hv] with v hv using by rw [arch_of_one_le hv.le]
  · refine (hasDerivAt_const v (-b)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds (show v < -1 by linarith)] with v hv
    have := arch_neg b h c (-v)
    rw [neg_neg] at this
    rw [this, arch_of_one_le (by linarith)]

/-- The arch of half width `b` that turns at the height `h` over `x₀`, as a curve in space which
reaches the height `h + c * r ^ 2` at both ends. -/
def archCurve (x₀ b h c r t : ℝ) : ℝ × ℝ × ℝ :=
  (x₀ + (arch b h c (r * (2 * t - 1))).1, 0, (arch b h c (r * (2 * t - 1))).2)

/-- An arch is a smooth curve in space. -/
theorem contDiff_archCurve : ContDiff ℝ ∞ (archCurve x₀ b h c r) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => arch b h c (r * (2 * t - 1)) :=
    (contDiff_arch b h c).comp (by fun_prop)
  exact (contDiff_const.add h1.fst).prodMk (contDiff_const.prodMk h1.snd)

/-- The derivative of an arch in space, in terms of the derivative of its horizontal coordinate. -/
theorem hasDerivAt_archCurve {t d : ℝ}
    (hd : HasDerivAt (fun v => (arch b h c v).1) d (r * (2 * t - 1))) :
    HasDerivAt (archCurve x₀ b h c r) (d * (r * 2), 0, 4 * c * r ^ 2 * (2 * t - 1)) t := by
  have h1 : HasDerivAt (fun t : ℝ => r * (2 * t - 1)) (r * 2) t := by
    simpa using (((hasDerivAt_id t).const_mul 2).sub_const 1).const_mul r
  have h2 : HasDerivAt (fun t => x₀ + (arch b h c (r * (2 * t - 1))).1) (d * (r * 2)) t :=
    (HasDerivAt.comp (h₂ := fun v => (arch b h c v).1) t hd h1).const_add x₀
  have h3 : HasDerivAt (fun t => (arch b h c (r * (2 * t - 1))).2)
      (4 * c * r ^ 2 * (2 * t - 1)) t :=
    (((h1.pow 2).const_mul c).const_add h).congr_deriv (by simp; ring)
  exact h2.prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk h3)

/-- The derivative of an arch. -/
theorem exists_hasDerivAt_archCurve (x₀ b h c r t : ℝ) : ∃ d : ℝ,
    HasDerivAt (archCurve x₀ b h c r) (d, 0, 4 * c * r ^ 2 * (2 * t - 1)) t ∧
      (t = 1 / 2 → d = b * (r * 2)) ∧ (1 < |r * (2 * t - 1)| → d = 0) := by
  have h1 : HasDerivAt (fun v => (arch b h c v).1) (deriv (fun v => (arch b h c v).1)
      (r * (2 * t - 1))) (r * (2 * t - 1)) :=
    ((contDiff_arch b h c).fst.differentiable (by simp) _).hasDerivAt
  refine ⟨_, hasDerivAt_archCurve h1, ?_, fun ht => ?_⟩
  · rintro rfl
    rw [show r * (2 * (1 / 2) - 1) = 0 by ring, (hasDerivAt_fst_arch_zero b h c).deriv]
  · rw [(hasDerivAt_fst_arch_of_one_lt ht).deriv, zero_mul]

/-- A curve along an arch is on the left of the middle line in the first half of its time. -/
theorem fst_archCurve_lt_iff (hb : 0 < b) (hr : 0 < r) {t : ℝ} :
    (archCurve x₀ b h c r t).1 < x₀ ↔ t < 1 / 2 := by
  rw [archCurve, add_lt_iff_neg_left, fst_arch_neg_iff hb, ← neg_pos, ← mul_neg,
    mul_pos_iff_of_pos_left hr]
  constructor <;> intro h <;> linarith

/-- A curve along an arch is on the right of the middle line in the second half of its time. -/
theorem lt_fst_archCurve_iff (hb : 0 < b) (hr : 0 < r) {t : ℝ} :
    x₀ < (archCurve x₀ b h c r t).1 ↔ 1 / 2 < t := by
  rw [archCurve, lt_add_iff_pos_right, fst_arch_pos_iff hb, mul_pos_iff_of_pos_left hr]
  constructor <;> intro h <;> linarith

/-- The height of an arch has the constant second derivative `8 * c * r ^ 2`. -/
theorem iteratedDeriv_two_archCurve (x₀ b h c r t : ℝ) :
    iteratedDeriv 2 (fun τ => (archCurve x₀ b h c r τ).2.2) t = 8 * c * r ^ 2 := by
  have h1 : deriv (fun τ => (archCurve x₀ b h c r τ).2.2) =
      fun t => 4 * c * r ^ 2 * (2 * t - 1) := by
    ext t
    obtain ⟨d, hd, -⟩ := exists_hasDerivAt_archCurve x₀ b h c r t
    exact (hasFDerivAt_snd.comp_hasDerivAt t (hasFDerivAt_snd.comp_hasDerivAt t hd)).deriv
  have h2 : HasDerivAt (fun t => 4 * c * r ^ 2 * (2 * t - 1)) (4 * c * r ^ 2 * (2 * 1)) t :=
    (((hasDerivAt_id t).const_mul 2).sub_const 1).const_mul _
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1, h2.deriv]
  ring

/-- Arches with a common sign in a box: they do not meet, and their ends lie on the faces. -/
structure IsArches (x₀ w H c : ℝ) (b h r : Fin n → ℝ) : Prop where
  sign_ne : c ≠ 0
  pos : ∀ i, 0 < b i
  side : ∀ i, b i < x₀ ∧ x₀ + b i < w
  long : ∀ i, 4 / 3 < r i
  ends : ∀ i, h i + c * r i ^ 2 = 0 ∨ h i + c * r i ^ 2 = H
  mem : ∀ i v, |v| < r i → 0 < h i + c * v ^ 2 ∧ h i + c * v ^ 2 < H
  disjoint : ∀ i j v v', arch (b i) (h i) c v = arch (b j) (h j) c v' → i = j

namespace IsArches

variable {H : ℝ} {b h r : Fin n → ℝ} (ha : IsArches x₀ w H c b h r)
include ha

/-- The velocity of an arch is never zero and never parallel to the framing `(0, -1, 0)`. -/
theorem deriv_ne_zero (i : Fin n) (t : ℝ) :
    deriv (archCurve x₀ (b i) (h i) c (r i)) t ≠ 0 ∧
      ∀ y : ℝ, (0, -1, 0) ≠ y • deriv (archCurve x₀ (b i) (h i) c (r i)) t := by
  obtain ⟨d, hd, h1, -⟩ := exists_hasDerivAt_archCurve x₀ (b i) (h i) c (r i) t
  rw [hd.deriv]
  refine ⟨fun e => ?_, fun y e => by simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e⟩
  have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
  have h3 : 0 < r i := by linarith [ha.long i]
  have h4 : t = 1 / 2 := by
    simp [ha.sign_ne, h3.ne'] at h2
    linarith
  have h5 : d = 0 := congrArg Prod.fst e
  rw [h1 h4] at h5
  exact (mul_pos (ha.pos i) (mul_pos h3 two_pos)).ne' h5

/-- Both end points of an arch lie on the lines of end points in the lower and the upper face. -/
theorem end_mem (i : Fin n) {t : ℝ} (ht : (2 * t - 1) ^ 2 = 1) :
    archCurve x₀ (b i) (h i) c (r i) t ∈ endLines w H := by
  have h1 := abs_le.1 (abs_fst_arch_le (h := h i) (c := c) (v := r i * (2 * t - 1)) (ha.pos i))
  have h2 := ha.side i
  refine ⟨by simp only [archCurve]; linarith, by simp only [archCurve]; linarith, rfl, ?_⟩
  simpa [archCurve, arch, mul_pow, ht] using ha.ends i

/-- The framed tangle of some arches. -/
def tangle (hw : 0 < w) (hH : 0 < H) : FramedTangleB n 0 where
  width := w
  height := H
  width_pos := hw
  height_pos := hH
  arc i := archCurve x₀ (b i) (h i) c (r i)
  circle := fun k => k.elim0
  arc_contDiff _ := contDiff_archCurve
  circle_contDiff := fun k => k.elim0
  circle_periodic := fun k => k.elim0
  arc_deriv_ne_zero i t _ := (ha.deriv_ne_zero i t).1
  circle_deriv_ne_zero := fun k => k.elim0
  arc_injective := by
    intro i j t _ t' _ e
    have e1 : arch (b i) (h i) c (r i * (2 * t - 1)) = arch (b j) (h j) c (r j * (2 * t' - 1)) :=
      Prod.ext (add_left_cancel (congrArg Prod.fst e)) (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e)
    obtain rfl := ha.disjoint i j _ _ e1
    have h3 : r i ≠ 0 := by linarith [ha.long i]
    have e2 := mul_left_cancel₀ h3 (arch_injective (ha.pos i).ne' ha.sign_ne e1)
    exact ⟨rfl, by linarith⟩
  circle_injective := fun k => k.elim0
  arc_ne_circle := fun _ k => k.elim0
  arc_mem_openBox := by
    intro i t ht
    have h1 := abs_le.1 (abs_fst_arch_le (h := h i) (c := c) (v := r i * (2 * t - 1)) (ha.pos i))
    have h3 : 0 < r i := by linarith [ha.long i]
    have h2 := ha.mem i (r i * (2 * t - 1)) (by
      rw [abs_mul, abs_of_pos h3]
      exact mul_lt_of_lt_one_right h3 (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    have h4 := ha.side i
    exact ⟨by simp only [archCurve]; linarith, by simp only [archCurve]; linarith, by
      simp [archCurve], by simp [archCurve], h2.1, h2.2⟩
  circle_mem_openBox := fun k => k.elim0
  arc_zero_mem i := ha.end_mem i (by norm_num)
  arc_one_mem i := ha.end_mem i (by norm_num)
  arcFrame _ _ := (0, -1, 0)
  circleFrame := fun k => k.elim0
  arcFrame_not_tangent i t _ y := (ha.deriv_ne_zero i t).2 y
  arcFrame_zero _ := rfl
  arcFrame_one _ := rfl
  arcFrame_contDiff _ := contDiff_const
  circleFrame_not_tangent := fun k => k.elim0
  circleFrame_periodic := fun k => k.elim0
  circleFrame_contDiff := fun k => k.elim0

variable (hw : 0 < w) (hH : 0 < H)

/-- The tangle of some arches meets the faces of its box vertically. -/
theorem hasVerticalEnds : (ha.tangle hw hH).toTangleB.HasVerticalEnds := by
  refine fun i => ⟨1 / 8, by norm_num, fun t ht => ?_⟩
  obtain ⟨d, hd, -, h1⟩ := exists_hasDerivAt_archCurve x₀ (b i) (h i) c (r i) t
  have h2 : 1 < |r i * (2 * t - 1)| := by
    have h3 := ha.long i
    rw [abs_mul, abs_of_pos (by linarith)]
    have h4 : 3 / 4 ≤ |2 * t - 1| := by
      rw [le_abs]
      obtain ht | ht := ht
      · exact Or.inr (by linarith [ht.2])
      · exact Or.inl (by linarith [ht.1])
    nlinarith
  have e : deriv ((ha.tangle hw hH).arc i) t = (d, 0, 4 * c * r i ^ 2 * (2 * t - 1)) := hd.deriv
  rw [e, h1 h2]
  exact ⟨rfl, rfl⟩

/-- The tangle of some arches has the blackboard framing. -/
theorem isBlackboard : (ha.tangle hw hH).IsBlackboard :=
  ⟨fun _ _ _ => rfl, fun k => k.elim0⟩

/-- The framing of some arches. -/
theorem framing_tangle : (ha.tangle hw hH).framing =
    upright {p | ∃ i, ∃ v, |v| ≤ r i ∧ (p.1 - x₀, p.2) = arch (b i) (h i) c v} := by
  have hr : ∀ i, 0 < r i := fun i => by linarith [ha.long i]
  ext q
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨k, -⟩)
    · refine ⟨((archCurve x₀ (b i) (h i) c (r i) t).1, (archCurve x₀ (b i) (h i) c (r i) t).2.2),
        ⟨i, r i * (2 * t - 1), ?_, Prod.ext (add_sub_cancel_left _ _) rfl⟩, rfl⟩
      rw [abs_mul, abs_of_pos (hr i)]
      exact mul_le_of_le_one_right (hr i).le (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    · exact k.elim0
  · rintro ⟨p, ⟨i, v, hv, e⟩, rfl⟩
    obtain ⟨h1, h2⟩ := abs_le.1 hv
    refine Or.inl ⟨i, (v / r i + 1) / 2, ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ two_pos, zero_mul, ← neg_le_iff_add_nonneg, le_div_iff₀ (hr i)]
      linarith
    · rw [div_le_one two_pos, ← le_sub_iff_add_le, div_le_iff₀ (hr i)]
      linarith
    · have e1 : r i * (2 * ((v / r i + 1) / 2) - 1) = v := by
        have := (hr i).ne'
        field_simp
        ring
      refine Prod.ext ?_ rfl
      show _ = archCurve x₀ (b i) (h i) c (r i) _
      rw [archCurve, e1, ← e]
      simp

end IsArches

/-- The height of the cup `j`. -/
def cupHeight (n j : ℕ) : ℝ :=
  4 + (j + 1) / (n + 1)

/-- The legs with a larger number are nearer to the middle of the handle. -/
theorem half_lt_half {i j : ℕ} (hij : i < j) : half n j < half n i := by
  have : (i : ℝ) < j := Nat.cast_lt.2 hij
  have h : ((i : ℝ) + 1) / ((n + 1 : ℕ) + 1) < (j + 1) / ((n + 1 : ℕ) + 1) := by gcongr
  rw [half, half, RelativeHandlebody.offset, RelativeHandlebody.offset]
  linarith

/-- The cups with a larger number are higher. -/
theorem cupHeight_lt_cupHeight {i j : ℕ} (hij : i < j) : cupHeight n i < cupHeight n j := by
  have : (i : ℝ) < j := Nat.cast_lt.2 hij
  rw [cupHeight, cupHeight]
  gcongr

/-- The cups turn between the heights `4` and `5`. -/
theorem cupHeight_mem {j : ℕ} (hj : j < n) : 4 < cupHeight n j ∧ cupHeight n j < 5 := by
  have : (j : ℝ) < n := Nat.cast_lt.2 hj
  rw [cupHeight]
  refine ⟨by linarith [show (0 : ℝ) < (j + 1) / (n + 1) by positivity], ?_⟩
  have : ((j : ℝ) + 1) / (n + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  linarith

/-- The horizontal coordinate of an arch as a function of its parameter, as an equation between
squares. -/
theorem sq_fst_arch : (arch b h c v).1 ^ 2 * flare (v ^ 2) = b ^ 2 * v ^ 2 := by
  have := (flare_pos (v ^ 2)).ne'
  rw [arch, mul_pow, div_pow, Real.sq_sqrt (flare_pos _).le]
  field_simp

/-- Wider arches that turn lower do not meet. -/
theorem arch_ne_arch {b' h' : ℝ} (hb : 0 < b') (hbb' : b' < b) (hh : h < h') :
    arch b h 1 v ≠ arch b' h' 1 v' := by
  intro e
  have h1 : h + v ^ 2 = h' + v' ^ 2 := by simpa [arch] using congrArg Prod.snd e
  have h2 := sq_fst_arch (b := b) (h := h) (c := 1) (v := v)
  have h3 := sq_fst_arch (b := b') (h := h') (c := 1) (v := v')
  rw [← e] at h3
  have h4 : v' ^ 2 < v ^ 2 := by linarith
  have h5 := mul_flare_le (sq_nonneg v') h4.le
  have h6 := mul_pos ((sq_nonneg v').trans_lt h4) (flare_pos (v' ^ 2))
  have h7 : b ^ 2 * (v ^ 2 * flare (v' ^ 2)) ≤ b' ^ 2 * (v ^ 2 * flare (v' ^ 2)) := by
    calc _ = b' ^ 2 * (v' ^ 2 * flare (v ^ 2)) := by
          linear_combination flare (v ^ 2) * h3 - flare (v' ^ 2) * h2
      _ ≤ _ := by gcongr
  exact (pow_lt_pow_left₀ hbb' hb.le two_ne_zero).not_ge (le_of_mul_le_mul_right h7 h6)

/-- The nested cups up to the height `7` are arches in a box of this height. -/
theorem isArches_cups (h0 : 11 / 16 ≤ x₀) (h1 : x₀ + 11 / 16 ≤ w) :
    IsArches x₀ w 7 1 (fun i : Fin n => half n i) (fun i => cupHeight n i)
      fun i => √(7 - cupHeight n i) := by
  have hr : ∀ i : Fin n, √(7 - cupHeight n i) ^ 2 = 7 - cupHeight n i := fun i =>
    Real.sq_sqrt (by linarith [cupHeight_mem i.2])
  have hb : ∀ i : Fin n, 5 / 16 < half n i ∧ half n i < 11 / 16 := fun i => half_mem i.2.le
  refine ⟨one_ne_zero, fun i => by linarith [hb i], fun i => ⟨by linarith [hb i], by
    linarith [hb i]⟩, fun i => ?_, fun i => Or.inr (by rw [hr]; ring), fun i v hv => ?_,
      fun i j v v' e => ?_⟩
  · exact Real.lt_sqrt_of_sq_lt (by linarith [cupHeight_mem i.2])
  · have := sq_lt_sq' (by linarith [abs_lt.1 hv]) (abs_lt.1 hv).2
    rw [hr] at this
    exact ⟨by linarith [cupHeight_mem i.2, sq_nonneg v], by linarith⟩
  · obtain h | h | h := lt_trichotomy i j
    · exact absurd e (arch_ne_arch (by linarith [hb j]) (half_lt_half h) (cupHeight_lt_cupHeight h))
    · exact h
    · exact absurd e.symm
        (arch_ne_arch (by linarith [hb i]) (half_lt_half h) (cupHeight_lt_cupHeight h))

/-- **The framed tangle of the nested cups.** -/
theorem exists_cupTangle (n : ℕ) (h0 : 11 / 16 ≤ x₀) (h1 : x₀ + 11 / 16 ≤ w) :
    ∃ S : FramedTangleB n 0, S.width = w ∧ S.height = 7 ∧ S.toTangleB.HasVerticalEnds ∧
      S.IsBlackboard ∧ Draws (minima n) S ∧ S.framing = upright (cups x₀ n) := by
  have ha := isArches_cups (n := n) h0 h1
  have hw : 0 < w := by linarith
  have hr : ∀ i : Fin n, 0 < √(7 - cupHeight n i) := fun i => by linarith [ha.long i]
  have hjet : ∀ j ∈ (ha.tangle hw (by norm_num)).jets, ∃ (i : Fin n) (t d : ℝ),
      j = (archCurve x₀ (half n i) (cupHeight n i) 1 √(7 - cupHeight n i) t,
        (d, 0, 4 * 1 * √(7 - cupHeight n i) ^ 2 * (2 * t - 1))) ∧
        (t = 1 / 2 → d = half n i * (√(7 - cupHeight n i) * 2)) := by
    rintro j (⟨i, t, ht, rfl⟩ | ⟨k, -⟩)
    · obtain ⟨d, hd, h, -⟩ := exists_hasDerivAt_archCurve x₀ (half n i) (cupHeight n i) 1
        √(7 - cupHeight n i) t
      exact ⟨i, t, d, Prod.ext rfl hd.deriv, h⟩
    · exact k.elim0
  have hn : IsNested x₀ (ha.tangle hw (by norm_num)).toTangleB := by
    refine ⟨ha.hasVerticalEnds _ _, fun j hj => ?_, fun j hj hx => ?_, fun j hj hx => ?_,
      fun j hj hx => ?_, fun i t ht hx => ?_, fun p hp => ?_⟩
    · obtain ⟨i, t, d, rfl, -⟩ := hjet j hj
      rfl
    · obtain ⟨i, t, d, rfl, -⟩ := hjet j hj
      have ht := (fst_archCurve_lt_iff (ha.pos i) (hr i)).1 hx
      exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (pow_pos (hr i) 2)) (by linarith)
    · obtain ⟨i, t, d, rfl, -⟩ := hjet j hj
      have ht := (lt_fst_archCurve_iff (ha.pos i) (hr i)).1 hx
      exact mul_pos (mul_pos (by norm_num) (pow_pos (hr i) 2)) (by linarith)
    · obtain ⟨i, t, d, rfl, hd⟩ := hjet j hj
      have ht : t = 1 / 2 := le_antisymm
        (not_lt.1 fun h => ((lt_fst_archCurve_iff (ha.pos i) (hr i)).2 h).ne' hx)
        (not_lt.1 fun h => ((fst_archCurve_lt_iff (ha.pos i) (hr i)).2 h).ne hx)
      refine ⟨(mul_pos (ha.pos i) (mul_pos (hr i) two_pos)).trans_eq (hd ht).symm, ?_⟩
      simp [ht]
    · refine (mul_pos (by norm_num) (pow_pos (hr i) 2)).trans_eq
        (iteratedDeriv_two_archCurve x₀ (half n i) (cupHeight n i) 1 √(7 - cupHeight n i) t).symm
    · obtain hp | hp := hp
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
        have h : 0 < cupHeight n i + 1 * (√(7 - cupHeight n i) * (2 * t - 1)) ^ 2 := by
          linarith [cupHeight_mem i.2, sq_nonneg (√(7 - cupHeight n i) * (2 * t - 1))]
        exact h.ne'
      · exact (mem_iUnion.1 hp).choose.elim0
  refine ⟨ha.tangle hw (by norm_num), rfl, rfl, ha.hasVerticalEnds _ _, ha.isBlackboard _ _,
    hn.draws_minima (ha.isBlackboard _ _), ?_⟩
  rw [ha.framing_tangle]
  congr 1
  ext p
  constructor
  · rintro ⟨i, v, hv, e⟩
    refine ⟨?_, i, i.2, v, e⟩
    have h2 : p.2 = cupHeight n i + 1 * v ^ 2 := congrArg Prod.snd e
    have h3 := (Real.le_sqrt (abs_nonneg v) (by linarith [cupHeight_mem i.2])).1 hv
    rw [sq_abs] at h3
    linarith
  · rintro ⟨h, j, hj, v, e⟩
    refine ⟨⟨j, hj⟩, v, Real.abs_le_sqrt ?_, e⟩
    have h2 : p.2 = cupHeight n j + 1 * v ^ 2 := congrArg Prod.snd e
    linarith

/-- The cap is an arch in a box of height `7`. -/
theorem isArches_cap (h0 : half n n < x₀) (h1 : x₀ + half n n < w) :
    IsArches x₀ w 7 (-1) (fun _ : Fin 1 => half n n) (fun _ => 2) fun _ => √2 := by
  have hr : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
  have hb := half_mem (le_refl n)
  refine ⟨by norm_num, fun _ => by linarith [hb.1], fun _ => ⟨h0, h1⟩, fun _ => ?_,
    fun _ => Or.inl (by rw [hr]; ring), fun _ v hv => ?_, fun i j _ _ _ => Subsingleton.elim i j⟩
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · have := sq_lt_sq' (by linarith [abs_lt.1 hv]) (abs_lt.1 hv).2
    rw [hr] at this
    exact ⟨by linarith, by linarith [sq_nonneg v]⟩

/-- **The framed tangle of the cap.** -/
theorem exists_capTangle (h0 : half n n < x₀) (h1 : x₀ + half n n < w) :
    ∃ S : FramedTangleB 1 0, S.width = w ∧ S.height = 7 ∧ S.toTangleB.HasVerticalEnds ∧
      S.IsBlackboard ∧ Draws capOne S ∧ S.framing = upright (cap x₀ n) := by
  have ha := isArches_cap h0 h1
  have hb := half_mem (le_refl n)
  have hw : 0 < w := by linarith [hb.1]
  have hr : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hr2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
  obtain ⟨S, hS⟩ : ∃ S, S = ha.tangle hw (by norm_num) := ⟨_, rfl⟩
  have hjet : ∀ j ∈ S.jets, ∃ t d : ℝ, j = (archCurve x₀ (half n n) 2 (-1) √2 t,
      (d, 0, 4 * -1 * √2 ^ 2 * (2 * t - 1))) ∧ (t = 1 / 2 → d = half n n * (√2 * 2)) := by
    rw [hS]
    rintro j (⟨i, t, ht, rfl⟩ | ⟨k, -⟩)
    · obtain ⟨d, hd, h, -⟩ := exists_hasDerivAt_archCurve x₀ (half n n) 2 (-1) √2 t
      exact ⟨t, d, Prod.ext rfl hd.deriv, h⟩
    · exact k.elim0
  have halone : ∀ j ∈ S.jets, ∀ j' ∈ S.jets, proj j'.1 = proj j.1 → j'.1 = j.1 := by
    intro j hj j' hj' e
    obtain ⟨t, d, rfl, -⟩ := hjet j hj
    obtain ⟨t', d', rfl, -⟩ := hjet j' hj'
    exact eq_of_proj_eq_of_depth_eq e rfl
  have hhalf : ∀ t, (archCurve x₀ (half n n) 2 (-1) √2 t).2.2 = 2 ↔ t = 1 / 2 := by
    intro t
    have e : (archCurve x₀ (half n n) 2 (-1) √2 t).2.2 = 2 + -1 * (√2 * (2 * t - 1)) ^ 2 := rfl
    rw [e, mul_pow, hr2]
    constructor
    · intro h
      have : (2 * t - 1) ^ 2 = 0 := by linarith
      linarith [pow_eq_zero_iff two_ne_zero |>.1 this]
    · rintro rfl
      norm_num
  have hx : ∀ t : ℝ, t = 1 / 2 → (archCurve x₀ (half n n) 2 (-1) √2 t).1 = x₀ := by
    rintro t rfl
    simp [archCurve, arch]
  have hW : S.toTangleB.IsMorseWord [⟨[], .cap true, []⟩] := by
    refine S.toTangleB.isMorseWord_singleton (x := x₀) (z₀ := 2) ?_ ?_ ?_ (fun j hj hz => ?_)
      fun j hj hz => ⟨?_, halone j hj⟩
    · rw [hS]
      exact ⟨by linarith [hb.1], by show x₀ < w; linarith [hb.1]⟩
    · rw [hS]
      exact ⟨two_pos, by show (2 : ℝ) < 7; norm_num⟩
    · have hj : (archCurve x₀ (half n n) 2 (-1) √2 (1 / 2),
          deriv (archCurve x₀ (half n n) 2 (-1) √2) (1 / 2)) ∈ S.jets := by
        rw [hS]
        exact Or.inl ⟨0, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
      obtain ⟨d, hd, h, -⟩ := exists_hasDerivAt_archCurve x₀ (half n n) 2 (-1) √2 (1 / 2)
      have hq : proj (archCurve x₀ (half n n) 2 (-1) √2 (1 / 2)) = (x₀, 2) :=
        Prod.ext (hx (1 / 2) rfl) ((hhalf _).2 rfl)
      have hd0 : 0 < d := (mul_pos (by linarith [hb.1]) (mul_pos hr two_pos)).trans_eq (h rfl).symm
      have hcomp : S.comp (Sum.inl 0) = archCurve x₀ (half n n) 2 (-1) √2 := by
        rw [hS]
        rfl
      refine ⟨Sum.inl 0, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [hcomp, hd.deriv]
      refine ⟨hq, by norm_num, ?_, hd0.ne', ⟨fun _ => hd0, fun _ => rfl⟩, fun j' hj' hq' =>
        halone _ hj j' hj' (hq'.trans hq.symm)⟩
      rw [if_pos rfl, iteratedDeriv_two_archCurve, hr2]
      norm_num
    · obtain ⟨t, d, rfl, -⟩ := hjet j hj
      exact hx t ((hhalf t).1 hz)
    · obtain ⟨t, d, rfl, -⟩ := hjet j hj
      have ht : 2 * t - 1 ≠ 0 := fun e => hz ((hhalf t).2 (by linarith))
      simpa [hr.ne'] using ht
  refine ⟨S, hS ▸ rfl, hS ▸ rfl, hS ▸ ha.hasVerticalEnds _ _, hS ▸ ha.isBlackboard _ _, ?_, ?_⟩
  · refine Draws.of_freeEndIsotopic (S := FramedTangleB.cap true) ?_
      (FramedTangleB.freeEndIsotopic_of_isMorseWord_of_length_le_one
        ⟨fun _ _ _ => rfl, fun j => j.elim0⟩ (hS ▸ ha.isBlackboard _ _)
        (w := [⟨[], .cap true, []⟩]) (by simp) (isMorseWord_cap true) hW (by simp))
    exact (DrawsClass.cap true).draws (FramedHom.isClassOf_mk _ _)
  · rw [hS, ha.framing_tangle]
    congr 1
    ext p
    constructor
    · rintro ⟨-, v, hv, e⟩
      refine ⟨?_, v, e⟩
      have h2 : p.2 = 2 + -1 * v ^ 2 := congrArg Prod.snd e
      have h3 := (Real.le_sqrt (abs_nonneg v) zero_le_two).1 hv
      rw [sq_abs] at h3
      linarith
    · rintro ⟨h, v, e⟩
      refine ⟨0, v, Real.abs_le_sqrt ?_, e⟩
      have h2 : p.2 = 2 + -1 * v ^ 2 := congrArg Prod.snd e
      linarith

end FurtherNotions.KirbyErase

end
