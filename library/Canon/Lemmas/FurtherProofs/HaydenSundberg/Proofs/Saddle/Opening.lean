/-
A curve in a square in which a gap opens, and a homeomorphism that makes its trace flat.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.Saddle.Bend

/-!
# A curve with an opening gap

The curve `|p| = α q t` runs through the square `[-1, 1]²` in two arcs, until at the time `τ` a gap
opens, so that afterwards it turns back in two arcs.  Nothing is assumed about the way in which the
gap opens and the curve moves.  Three homeomorphisms of space-time, each of which moves one
coordinate only, make the surface that the curve sweeps out flat: the first one moves `p`, so that
the curve falls to nought shortly before the gap reaches it; the second one moves `q`, so that the
gap grows at a constant speed; the third one moves the time, so that everything happens at the time
`1 / 2`.

## Main definitions

* `Opening`: such a curve.
* `Opening.surface h₀`: the surface that it sweeps out, at the height `h₀`.
* `Opening.flatten`: the homeomorphism that makes it flat.
* `Opening.flatSurface`: the flat surface.

## Main results

* `Opening.flatten_mem_iff`: the surface becomes flat.
* `Opening.flatten_early`, `Opening.flatten_late`, `Opening.flatten_far`: the homeomorphism is the
  identity at first and outside a compact set, and does not change any more in the end.
-/

noncomputable section

open Set Topology

namespace FurtherProofs.HaydenSundberg

/-- A curve `|p| = α q t` in the square `[-1, 1]²`, in which a gap from `q₁ t` to `q₂ t` opens at
the time `τ`, and which rests from the time `t₁` on. -/
structure Opening where
  /-- The time at which the gap opens. -/
  τ : ℝ
  /-- The time from which on the curve rests. -/
  t₁ : ℝ
  /-- A bound of the curve. -/
  m : ℝ
  /-- The curve. -/
  α : ℝ → ℝ → ℝ
  /-- The lower end of the gap. -/
  q₁ : ℝ → ℝ
  /-- The upper end of the gap. -/
  q₂ : ℝ → ℝ
  τ_pos : 0 < τ
  τ_lt : τ < t₁
  t₁_lt : t₁ < 1
  m_lt : m < 1
  continuous_α : Continuous fun x : ℝ × ℝ => α x.1 x.2
  continuous_q₁ : Continuous q₁
  continuous_q₂ : Continuous q₂
  α_nonneg : ∀ q t, 0 ≤ α q t
  α_le : ∀ q t, α q t ≤ m
  α_eq_zero : ∀ q, ∀ t ∈ Icc 0 t₁, α q t = 0 ↔ τ ≤ t ∧ q₁ t ≤ q ∧ q ≤ q₂ t
  α_side : ∀ q, 1 ≤ |q| → ∀ t ∈ Icc 0 t₁, α q t = α q 0
  neg_one_lt : ∀ t, -1 < q₁ t
  le : ∀ t, q₁ t ≤ q₂ t
  lt_one : ∀ t, q₂ t < 1
  lt : ∀ t, τ < t → q₁ t < q₂ t
  early : ∀ t ≤ τ, q₁ t = q₁ τ ∧ q₂ t = q₂ τ

namespace Opening

variable (O : Opening)

/-- The time, held still outside `[0, t₁]`. -/
def clock (t : ℝ) : ℝ := max 0 (min t O.t₁)

/-- The speed of the new gap. -/
def c : ℝ := min (1 - O.q₂ O.τ) (1 + O.q₁ O.τ)

/-- The growth of the new gap. -/
def grow (t : ℝ) : ℝ := O.c * (O.clock t - O.τ)

/-- The distance from the gap at its beginning. -/
def dist (q : ℝ) : ℝ := max 0 (max (O.q₁ O.τ - q) (q - O.q₂ O.τ))

theorem clock_mem (t : ℝ) : O.clock t ∈ Icc 0 O.t₁ :=
  ⟨le_max_left _ _, max_le (O.τ_pos.trans O.τ_lt).le (min_le_right _ _)⟩

theorem continuous_clock : Continuous O.clock := by
  unfold clock
  fun_prop

theorem continuous_grow : Continuous O.grow :=
  continuous_const.mul (O.continuous_clock.sub continuous_const)

theorem continuous_dist : Continuous O.dist := by
  unfold dist
  fun_prop

theorem c_pos : 0 < O.c := lt_min (by linarith [O.lt_one O.τ]) (by linarith [O.neg_one_lt O.τ])

theorem grow_lt (t : ℝ) : O.grow t < O.c := by
  have := (O.clock_mem t).2
  have := O.t₁_lt
  have := O.τ_pos
  unfold grow
  nlinarith [O.c_pos]

theorem grow_nonpos_iff (t : ℝ) : O.grow t ≤ 0 ↔ O.clock t ≤ O.τ := by
  unfold grow
  constructor <;> intro h <;> nlinarith [O.c_pos]

/-- The gap and the new gap can be carried to each other. -/
theorem isBend_gap (t : ℝ) : IsBend (-1) 1 (O.q₁ (O.clock t)) (O.q₂ (O.clock t))
    (O.q₁ O.τ - max 0 (O.grow t)) (O.q₂ O.τ + max 0 (O.grow t)) := by
  have h1 : max 0 (O.grow t) < O.c := max_lt O.c_pos (O.grow_lt t)
  have h2 : O.c ≤ 1 - O.q₂ O.τ := min_le_left _ _
  have h3 : O.c ≤ 1 + O.q₁ O.τ := min_le_right _ _
  refine ⟨O.neg_one_lt _, O.le _, O.lt_one _, by linarith, by
    linarith [O.le O.τ, le_max_left 0 (O.grow t)], by linarith, ?_⟩
  rcases le_or_gt (O.clock t) O.τ with h | h
  · obtain ⟨e1, e2⟩ := O.early _ h
    rw [e1, e2, max_eq_left ((O.grow_nonpos_iff t).2 h), sub_zero, add_zero]
  · have h4 : 0 < O.grow t := not_le.1 fun h' => h.not_ge ((O.grow_nonpos_iff t).1 h')
    rw [max_eq_right h4.le]
    exact iff_of_false (O.lt _ h).ne (by linarith [O.le O.τ])

/-- The bijection of the line that carries the gap to the new gap. -/
def shift (t q : ℝ) : ℝ :=
  bend (-1) 1 (O.q₁ (O.clock t)) (O.q₂ (O.clock t)) (O.q₁ O.τ - max 0 (O.grow t))
    (O.q₂ O.τ + max 0 (O.grow t)) q

/-- The new curve: it rests at first, and then falls to nought in a short time. -/
def curve (q t : ℝ) : ℝ :=
  O.α q 0 * max 0 (min 1 ((O.dist q - O.grow t) / (O.c * O.τ / 2)))

theorem continuous_shift {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => O.shift (f x) (g x) := by
  have h1 := O.continuous_clock.comp hf
  have h2 := O.continuous_grow.comp hf
  exact continuous_bend (O.continuous_q₁.comp h1) (O.continuous_q₂.comp h1)
    (continuous_const.sub (continuous_const.max h2))
    (continuous_const.add (continuous_const.max h2)) hg fun x => O.isBend_gap (f x)

theorem continuous_curve {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => O.curve (f x) (g x) := by
  have h1 := O.continuous_dist.comp hf
  have h2 := O.continuous_grow.comp hg
  exact (O.continuous_α.comp (hf.prodMk continuous_const)).mul (continuous_const.max
    (continuous_const.min ((h1.sub h2).div_const _)))

theorem α_zero_pos (q : ℝ) : 0 < O.α q 0 := (O.α_nonneg q 0).lt_of_ne' fun h =>
  ((O.α_eq_zero q 0 ⟨le_rfl, (O.τ_pos.trans O.τ_lt).le⟩).1 h).1.not_gt O.τ_pos

theorem curve_mem (q t : ℝ) : O.curve q t ∈ Icc 0 (O.α q 0) :=
  ⟨mul_nonneg (O.α_nonneg q 0) (le_max_left _ _), mul_le_of_le_one_right (O.α_nonneg q 0)
    (max_le zero_le_one (min_le_left _ _))⟩

theorem curve_eq_zero (q t : ℝ) : O.curve q t = 0 ↔ O.dist q ≤ O.grow t := by
  have h : 0 < O.c * O.τ / 2 := by have := mul_pos O.c_pos O.τ_pos; linarith
  rw [curve, mul_eq_zero, or_iff_right (O.α_zero_pos q).ne', max_eq_left_iff, min_le_iff,
    or_iff_right (by norm_num), div_le_iff₀ h, zero_mul, sub_nonpos]

theorem dist_le_iff (q s : ℝ) : O.dist q ≤ s ↔ 0 ≤ s ∧ O.q₁ O.τ - s ≤ q ∧ q ≤ O.q₂ O.τ + s := by
  rw [dist, max_le_iff, max_le_iff]
  exact and_congr_right fun _ => and_congr ⟨fun h => by linarith, fun h => by linarith⟩
    ⟨fun h => by linarith, fun h => by linarith⟩

theorem dist_lt_iff {q s : ℝ} (hs : 0 < s) :
    O.dist q < s ↔ O.q₁ O.τ - s < q ∧ q < O.q₂ O.τ + s := by
  rw [dist, max_lt_iff, max_lt_iff, and_iff_right hs]
  exact and_congr ⟨fun h => by linarith, fun h => by linarith⟩
    ⟨fun h => by linarith, fun h => by linarith⟩

theorem dist_nonneg (q : ℝ) : 0 ≤ O.dist q := le_max_left _ _

theorem grow_pos_iff (t : ℝ) : 0 < O.grow t ↔ O.τ < O.clock t := by
  rw [← not_le, O.grow_nonpos_iff, not_le]

theorem grow_nonneg_iff (t : ℝ) : 0 ≤ O.grow t ↔ O.τ ≤ O.clock t := by
  unfold grow
  constructor <;> intro h <;> nlinarith [O.c_pos]

/-- The open gap becomes the open new gap. -/
theorem dist_shift_lt_iff (q t : ℝ) : O.dist (O.shift t q) < O.grow t ↔
    O.τ < O.clock t ∧ O.q₁ (O.clock t) < q ∧ q < O.q₂ (O.clock t) := by
  have h := O.isBend_gap t
  rw [← O.grow_pos_iff]
  by_cases h0 : 0 < O.grow t
  · rw [O.dist_lt_iff h0, and_iff_right h0, ← not_le, ← not_le, ← not_le, ← not_le (b := q),
      ← h.le_fst_iff, ← h.snd_le_iff, max_eq_right h0.le, shift, max_eq_right h0.le]
  · exact iff_of_false (fun h1 => h0 ((O.dist_nonneg _).trans_lt h1)) fun h1 => h0 h1.1

/-- The closed gap becomes the closed new gap. -/
theorem dist_shift_le_iff (q t : ℝ) : O.dist (O.shift t q) ≤ O.grow t ↔
    O.τ ≤ O.clock t ∧ O.q₁ (O.clock t) ≤ q ∧ q ≤ O.q₂ (O.clock t) := by
  have h := O.isBend_gap t
  rw [O.dist_le_iff, O.grow_nonneg_iff]
  refine and_congr_right fun h0 => ?_
  rw [← h.fst_le_iff, ← h.le_snd_iff, shift, max_eq_right ((O.grow_nonneg_iff t).2 h0)]

/-- The curve can be carried to the new curve over the shifted places. -/
theorem isBend_curve (q t : ℝ) : IsBend (-1) 1 (-O.α q (O.clock t)) (O.α q (O.clock t))
    (-O.curve (O.shift t q) t) (O.curve (O.shift t q) t) := by
  have h1 := O.α_nonneg q (O.clock t)
  have h2 := O.α_le q (O.clock t)
  obtain ⟨h3, h4⟩ := O.curve_mem (O.shift t q) t
  have h5 := O.α_le (O.shift t q) 0
  have h6 := O.m_lt
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  rw [neg_eq_self, neg_eq_self, O.curve_eq_zero, O.dist_shift_le_iff,
    O.α_eq_zero q _ (O.clock_mem t)]

/-- The places of the square with a height, at all times. -/
abbrev Place : Type := ((ℝ × ℝ) × ℝ) × ℝ

/-- The exchange of the first coordinate and the time. -/
def swapFst : Place ≃ₜ Place where
  toFun w := (((w.2, w.1.1.2), w.1.2), w.1.1.1)
  invFun w := (((w.2, w.1.1.2), w.1.2), w.1.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The exchange of the second coordinate and the time. -/
def swapSnd : Place ≃ₜ Place where
  toFun w := (((w.1.1.1, w.2), w.1.2), w.1.1.2)
  invFun w := (((w.1.1.1, w.2), w.1.2), w.1.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable (h₀ : ℝ)

/-- The curve and the new curve, to be carried to each other near the height `h₀`. -/
def curveFamily : BendFamily ((ℝ × ℝ) × ℝ) (-1) 1 where
  u x := -O.α x.1.2 (O.clock x.1.1)
  v x := O.α x.1.2 (O.clock x.1.1)
  r x := -O.curve (O.shift x.1.1 x.1.2) x.1.1
  s x := O.curve (O.shift x.1.1 x.1.2) x.1.1
  a x := cutoff 0 1 (x.2 - h₀)
  continuous_u := (O.continuous_α.comp (continuous_fst.snd.prodMk
    (O.continuous_clock.comp continuous_fst.fst))).neg
  continuous_v := O.continuous_α.comp (continuous_fst.snd.prodMk
    (O.continuous_clock.comp continuous_fst.fst))
  continuous_r := (O.continuous_curve (O.continuous_shift (by fun_prop) (by fun_prop))
    (by fun_prop)).neg
  continuous_s := O.continuous_curve (O.continuous_shift (by fun_prop) (by fun_prop)) (by fun_prop)
  continuous_a := (continuous_cutoff 0 1).comp (by fun_prop)
  isBend x := O.isBend_curve _ _
  mem _ := cutoff_mem _ _ _

/-- The gap and the new gap, to be carried to each other near the curve. -/
def gapFamily : BendFamily ((ℝ × ℝ) × ℝ) (-1) 1 where
  u x := O.q₁ (O.clock x.1.2)
  v x := O.q₂ (O.clock x.1.2)
  r x := O.q₁ O.τ - max 0 (O.grow x.1.2)
  s x := O.q₂ O.τ + max 0 (O.grow x.1.2)
  a x := cutoff O.m 1 x.1.1 * cutoff 0 1 (x.2 - h₀)
  continuous_u := O.continuous_q₁.comp (O.continuous_clock.comp (by fun_prop))
  continuous_v := O.continuous_q₂.comp (O.continuous_clock.comp (by fun_prop))
  continuous_r := continuous_const.sub
    (continuous_const.max (O.continuous_grow.comp (by fun_prop)))
  continuous_s := continuous_const.add
    (continuous_const.max (O.continuous_grow.comp (by fun_prop)))
  continuous_a := ((continuous_cutoff _ 1).comp (by fun_prop)).mul
    ((continuous_cutoff 0 1).comp (by fun_prop))
  isBend x := O.isBend_gap _
  mem _ := ⟨mul_nonneg (cutoff_mem _ _ _).1 (cutoff_mem _ _ _).1,
    mul_le_one₀ (cutoff_mem _ _ _).2 (cutoff_mem _ _ _).1 (cutoff_mem _ _ _).2⟩

/-- The surface that the curve sweeps out over the square, at the height `h₀`. -/
def surface : Set Place :=
  {w | w.1.2 = h₀ ∧ |w.1.1.1| = O.α w.1.1.2 (O.clock w.2) ∧
    ¬ (O.τ < O.clock w.2 ∧ O.q₁ (O.clock w.2) < w.1.1.2 ∧ w.1.1.2 < O.q₂ (O.clock w.2))}

/-- The surface that the new curve sweeps out. -/
def newSurface : Set Place :=
  {w | w.1.2 = h₀ ∧ |w.1.1.1| = O.curve w.1.1.2 w.2 ∧ O.grow w.2 ≤ O.dist w.1.1.2}

/-- The homeomorphism that moves the first coordinates. -/
def moveFst : Place ≃ₜ Place := swapFst.trans ((O.curveFamily h₀).homeomorph.trans swapFst)

/-- The homeomorphism that moves the second coordinates. -/
def moveSnd : Place ≃ₜ Place := swapSnd.trans ((O.gapFamily h₀).homeomorph.trans swapSnd)

theorem moveFst_apply (p q t : ℝ) : O.moveFst h₀ (((p, q), h₀), t) =
    (((bend (-1) 1 (-O.α q (O.clock t)) (O.α q (O.clock t)) (-O.curve (O.shift t q) t)
      (O.curve (O.shift t q) t) p, q), h₀), t) := by
  have h : (O.curveFamily h₀).a ((t, q), h₀) = 1 := cutoff_eq_one one_pos (by simp)
  have h1 := (O.curveFamily h₀).homeomorph_of_one h p
  exact congrArg swapFst h1

theorem moveSnd_apply {p : ℝ} (hp : |p| ≤ O.m) (q t : ℝ) : O.moveSnd h₀ (((p, q), h₀), t) =
    (((p, O.shift t q), h₀), t) := by
  have h : (O.gapFamily h₀).a ((p, t), h₀) = 1 := by
    show cutoff O.m 1 p * cutoff 0 1 (h₀ - h₀) = 1
    rw [cutoff_eq_one O.m_lt hp, cutoff_eq_one one_pos (by simp), mul_one]
  have h1 := (O.gapFamily h₀).homeomorph_of_one h q
  exact congrArg swapSnd h1

theorem curve_le (q t : ℝ) : O.curve q t ≤ O.m := (O.curve_mem q t).2.trans (O.α_le q 0)

/-- The surface becomes the new surface. -/
theorem mem_surface_iff (w : Place) :
    w ∈ O.surface h₀ ↔ O.moveSnd h₀ (O.moveFst h₀ w) ∈ O.newSurface h₀ := by
  obtain ⟨⟨⟨p, q⟩, z⟩, t⟩ := w
  by_cases hz : z = h₀
  swap
  · exact iff_of_false (fun h => hz h.1) fun h => hz h.1
  subst hz
  rw [moveFst_apply]
  have hb := O.isBend_curve q t
  set p' := bend (-1) 1 (-O.α q (O.clock t)) (O.α q (O.clock t)) (-O.curve (O.shift t q) t)
    (O.curve (O.shift t q) t) p with hp'
  have h1 : |p| = O.α q (O.clock t) ↔ |p'| = O.curve (O.shift t q) t := by
    rw [abs_eq (O.α_nonneg _ _), abs_eq (O.curve_mem _ _).1, hb.eq_fst_iff, hb.eq_snd_iff]
  by_cases hm : |p'| ≤ O.m
  · rw [O.moveSnd_apply z hm]
    refine and_congr_right fun _ => and_congr h1 ?_
    rw [← O.dist_shift_lt_iff, not_lt]
  · refine iff_of_false (fun h => hm ((h1.1 h.2.1).trans_le (O.curve_le _ _))) fun h => ?_
    exact hm (h.2.1.trans_le (O.curve_le _ _))

/-- The time at which the new surface meets a place inside the first curve. -/
def level (p q : ℝ) : ℝ := O.τ + O.dist q / O.c - O.τ / 2 * (|p| / O.α q 0)

theorem continuous_level : Continuous fun x : ℝ × ℝ => O.level x.1 x.2 := by
  have h1 := O.continuous_dist.comp (continuous_snd (X := ℝ) (Y := ℝ))
  have h2 : Continuous fun x : ℝ × ℝ => O.α x.2 0 :=
    O.continuous_α.comp (continuous_snd.prodMk continuous_const)
  exact (continuous_const.add (h1.div_const _)).sub (continuous_const.mul
    (continuous_fst.abs.div h2 fun x => (O.α_zero_pos _).ne'))

theorem lt_level {p q : ℝ} (h : |p| ≤ O.α q 0) : O.τ / 2 ≤ O.level p q := by
  have h1 : |p| / O.α q 0 ≤ 1 := div_le_one_of_le₀ h (O.α_nonneg q 0)
  have h2 : 0 ≤ O.dist q / O.c := div_nonneg (O.dist_nonneg q) O.c_pos.le
  have := O.τ_pos
  unfold level
  nlinarith

/-- The time of the new surface, to be carried to `1 / 2` near the square. -/
def timeFamily : BendFamily ((ℝ × ℝ) × ℝ) 0 1 where
  u x := max (O.τ / 2) (min O.t₁ (O.level x.1.1 x.1.2))
  v x := max (O.τ / 2) (min O.t₁ (O.level x.1.1 x.1.2))
  r _ := 1 / 2
  s _ := 1 / 2
  a x := cutoff O.m 1 x.1.1 * cutoff 1 2 x.1.2 * cutoff 0 1 (x.2 - h₀)
  continuous_u := continuous_const.max
    (continuous_const.min (O.continuous_level.comp continuous_fst))
  continuous_v := continuous_const.max
    (continuous_const.min (O.continuous_level.comp continuous_fst))
  continuous_r := continuous_const
  continuous_s := continuous_const
  continuous_a := (((continuous_cutoff _ 1).comp (by fun_prop)).mul
    ((continuous_cutoff 1 2).comp (by fun_prop))).mul ((continuous_cutoff 0 1).comp (by fun_prop))
  isBend x := by
    have h1 : O.τ / 2 ≤ max (O.τ / 2) (min O.t₁ (O.level x.1.1 x.1.2)) := le_max_left _ _
    have h2 : max (O.τ / 2) (min O.t₁ (O.level x.1.1 x.1.2)) ≤ O.t₁ :=
      max_le (by linarith [O.τ_pos, O.τ_lt]) (min_le_left _ _)
    have h3 := O.τ_pos
    have h4 := O.t₁_lt
    exact ⟨by linarith, le_rfl, by linarith, by norm_num, le_rfl, by norm_num, by simp⟩
  mem _ := ⟨mul_nonneg (mul_nonneg (cutoff_mem _ _ _).1 (cutoff_mem _ _ _).1) (cutoff_mem _ _ _).1,
    mul_le_one₀ (mul_le_one₀ (cutoff_mem _ _ _).2 (cutoff_mem _ _ _).1 (cutoff_mem _ _ _).2)
      (cutoff_mem _ _ _).1 (cutoff_mem _ _ _).2⟩

/-- The new surface with its time changed: the first curve until the time `1 / 2`, then the strip
between the arcs of the curve, and then what is left of the curve with the ends of the strip. -/
def flatSurface : Set Place :=
  {w | w.1.2 = h₀ ∧ ((|w.1.1.1| = O.α w.1.1.2 0 ∧ w.2 ≤ 1 / 2) ∨
    (|w.1.1.1| ≤ O.α w.1.1.2 0 ∧ O.level w.1.1.1 w.1.1.2 ≤ O.t₁ ∧ w.2 = 1 / 2) ∨
    (1 / 2 ≤ w.2 ∧ (|w.1.1.1| = O.α w.1.1.2 0 ∧ O.t₁ < O.level w.1.1.1 w.1.1.2 ∨
      |w.1.1.1| ≤ O.α w.1.1.2 0 ∧ O.level w.1.1.1 w.1.1.2 = O.t₁)))}

/-- The new surface in terms of the level. -/
theorem eq_curve_iff {p q t : ℝ} (hp : |p| ≤ O.α q 0) : |p| = O.curve q t ∧ O.grow t ≤ O.dist q ↔
    (|p| = O.α q 0 ∧ O.clock t ≤ O.level p q) ∨ (|p| < O.α q 0 ∧ O.clock t = O.level p q) := by
  have hα := O.α_zero_pos q
  have hc := O.c_pos
  have hτ := O.τ_pos
  set S := (O.dist q - O.grow t) / (O.c * O.τ / 2) with hS
  set r := |p| / O.α q 0 with hr
  have hpr : |p| = O.α q 0 * r := (mul_div_cancel₀ _ hα.ne').symm
  have h1 : O.level p q - O.clock t = O.τ / 2 * (S - r) := by
    rw [level, hS, grow, ← hr]
    field_simp
    ring
  have h2 : O.grow t ≤ O.dist q ↔ 0 ≤ S := by
    rw [hS, le_div_iff₀ (by positivity), zero_mul, sub_nonneg]
  have h3 : |p| = O.curve q t ↔ r = max 0 (min 1 S) := by
    rw [curve, hpr]
    exact mul_right_inj' hα.ne'
  have h4 : O.clock t ≤ O.level p q ↔ r ≤ S := by
    rw [← sub_nonneg, h1, mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg]
  have h5 : O.clock t = O.level p q ↔ r = S := by
    rw [eq_comm, ← sub_eq_zero, h1, mul_eq_zero, or_iff_right (by positivity), sub_eq_zero, eq_comm]
  have h6 : |p| = O.α q 0 ↔ r = 1 := by rw [hr, div_eq_one_iff_eq hα.ne']
  have h7 : |p| < O.α q 0 ↔ r < 1 := by rw [hr, div_lt_one hα]
  have h8 : r ≤ 1 := div_le_one_of_le₀ hp hα.le
  have h9 : 0 ≤ r := by positivity
  rw [h2, h3, h4, h5, h6, h7]
  constructor
  · rintro ⟨h, h0⟩
    rw [max_eq_right (le_min zero_le_one h0)] at h
    rcases le_total 1 S with h' | h'
    · rw [min_eq_left h'] at h
      exact .inl ⟨h, by linarith⟩
    · rw [min_eq_right h'] at h
      rcases h'.eq_or_lt with h' | h'
      exacts [.inl ⟨by linarith, h.le⟩, .inr ⟨by linarith, h⟩]
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact ⟨by rw [min_eq_left (by linarith), max_eq_right zero_le_one, h], by linarith⟩
    · exact ⟨by rw [min_eq_right (by linarith), max_eq_right (by linarith), h'], by linarith⟩

/-- The new surface becomes flat. -/
theorem mem_newSurface_iff {w : Place} (hw : |w.1.1.2| ≤ 1) :
    w ∈ O.newSurface h₀ ↔ (O.timeFamily h₀).homeomorph w ∈ O.flatSurface h₀ := by
  obtain ⟨⟨⟨p, q⟩, z⟩, t⟩ := w
  by_cases hz : z = h₀
  swap
  · exact iff_of_false (fun h => hz h.1) fun h => hz h.1
  subst hz
  refine and_congr_right fun _ => ?_
  rcases le_or_gt |p| (O.α q 0) with hp | hp
  swap
  · refine iff_of_false (fun h => hp.not_ge (h.1.trans_le (O.curve_mem _ _).2)) ?_
    rintro (h | h | ⟨-, h | h⟩)
    exacts [hp.ne' h.1, hp.not_ge h.1, hp.ne' h.1, hp.not_ge h.1]
  have h1 : (O.timeFamily z).a ((p, q), z) = 1 := by
    show cutoff O.m 1 p * cutoff 1 2 q * cutoff 0 1 (z - z) = 1
    rw [cutoff_eq_one O.m_lt (hp.trans (O.α_le q 0)), cutoff_eq_one one_lt_two hw,
      cutoff_eq_one one_pos (by simp)]
    norm_num
  rw [(O.timeFamily z).homeomorph_of_one h1]
  have hb := (O.timeFamily z).isBend ((p, q), z)
  have hA := O.lt_level hp
  have hτ := O.τ_pos
  have hu : (O.timeFamily z).u ((p, q), z) = min O.t₁ (O.level p q) :=
    max_eq_right (le_min (by linarith [O.τ_lt]) hA)
  set t' := bend 0 1 ((O.timeFamily z).u ((p, q), z)) ((O.timeFamily z).v ((p, q), z))
    ((O.timeFamily z).r ((p, q), z)) ((O.timeFamily z).s ((p, q), z)) t with ht'
  have h2 : t' = 1 / 2 ↔ t = min O.t₁ (O.level p q) := hu ▸ hb.eq_fst_iff
  have h3 : t' ≤ 1 / 2 ↔ t ≤ min O.t₁ (O.level p q) := hu ▸ hb.le_fst_iff
  have h4 : 1 / 2 ≤ t' ↔ min O.t₁ (O.level p q) ≤ t := hu ▸ hb.fst_le_iff
  refine (O.eq_curve_iff hp).trans ?_
  dsimp only
  rw [h2, h3, h4]
  generalize O.level p q = A at *
  have h5 : O.clock t ≤ A ↔ min t O.t₁ ≤ A := by
    rw [clock, max_le_iff, and_iff_right (by linarith)]
  have h6 : O.clock t = A ↔ min t O.t₁ = A := by
    rw [clock]
    constructor
    · intro h
      rcases max_cases 0 (min t O.t₁) with h' | h' <;> linarith
    · intro h
      rw [h, max_eq_right (by linarith)]
  rw [h5, h6]
  rcases hp.eq_or_lt with hp | hp
  · simp only [hp, true_and, lt_irrefl, false_and, or_false, le_rfl]
    grind
  · simp only [hp.ne, hp.le, hp, true_and, false_and, false_or]
    grind

/-- The places over the square. -/
def inside : Set Place := {w | |w.1.1.1| ≤ 1 ∧ |w.1.1.2| ≤ 1}

theorem moveFst_mem_inside (w : Place) : O.moveFst h₀ w ∈ inside ↔ w ∈ inside := by
  obtain ⟨⟨⟨p, q⟩, z⟩, t⟩ := w
  refine and_congr_left fun _ => ?_
  rw [abs_le, abs_le]
  exact (O.curveFamily h₀).homeomorph_mem_iff (x := ((t, q), z)) p

theorem moveSnd_mem_inside (w : Place) : O.moveSnd h₀ w ∈ inside ↔ w ∈ inside := by
  obtain ⟨⟨⟨p, q⟩, z⟩, t⟩ := w
  refine and_congr_right fun _ => ?_
  rw [abs_le, abs_le]
  exact (O.gapFamily h₀).homeomorph_mem_iff (x := ((p, t), z)) q

theorem shift_of_le {t : ℝ} (ht : O.clock t ≤ O.τ) (q : ℝ) : O.shift t q = q := by
  have h := O.isBend_gap t
  obtain ⟨h1, h2⟩ := O.early _ ht
  rw [max_eq_left ((O.grow_nonpos_iff t).2 ht), sub_zero, add_zero, h1, h2] at h
  rw [shift, max_eq_left ((O.grow_nonpos_iff t).2 ht), sub_zero, add_zero, h1, h2]
  exact h.bend_self q

theorem shift_of_side {q : ℝ} (hq : 1 ≤ |q|) (t : ℝ) : O.shift t q = q := by
  rcases le_abs'.1 hq with h | h
  · exact (O.isBend_gap t).apply_of_le h
  · exact (O.isBend_gap t).apply_of_ge h

theorem curve_of_le {q t : ℝ} (h : O.c * O.τ / 2 ≤ O.dist q - O.grow t) :
    O.curve q t = O.α q 0 := by
  have h1 : 0 < O.c * O.τ / 2 := half_pos (mul_pos O.c_pos O.τ_pos)
  rw [curve, min_eq_left ((one_le_div h1).2 h), max_eq_right zero_le_one, mul_one]

/-- At first and on the sides of the square the curve does not move. -/
theorem curve_shift {q t : ℝ} (h : t ≤ 0 ∨ 1 ≤ |q|) :
    O.curve (O.shift t q) t = O.α q (O.clock t) := by
  have hc := O.c_pos
  have hτ := O.τ_pos
  rcases h with h | h
  · have h1 : O.clock t = 0 := max_eq_left ((min_le_left _ _).trans h)
    rw [O.shift_of_le (h1 ▸ O.τ_pos.le), h1]
    refine O.curve_of_le ?_
    rw [grow, h1]
    nlinarith [O.dist_nonneg q]
  · rw [O.shift_of_side h, O.α_side q h _ (O.clock_mem t)]
    refine O.curve_of_le ?_
    have h1 : O.c ≤ O.dist q := by
      rcases le_abs'.1 h with h | h
      · exact (min_le_right _ _).trans ((by linarith : 1 + O.q₁ O.τ ≤ O.q₁ O.τ - q).trans
          ((le_max_left _ _).trans (le_max_right _ _)))
      · exact (min_le_left _ _).trans ((by linarith : 1 - O.q₂ O.τ ≤ q - O.q₂ O.τ).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
    have h2 := (O.clock_mem t).2
    have h3 := O.t₁_lt
    rw [grow]
    nlinarith

theorem moveFst_of_eq {w : Place} (h : w.2 ≤ 0 ∨ 1 ≤ |w.1.1.1| ∨ 1 ≤ |w.1.1.2| ∨ 1 ≤ |w.1.2 - h₀|) :
    O.moveFst h₀ w = w := by
  obtain ⟨⟨⟨p, q⟩, z⟩, t⟩ := w
  refine congrArg swapFst (?_ : (O.curveFamily h₀).homeomorph (((t, q), z), p) = (((t, q), z), p))
  have key : t ≤ 0 ∨ 1 ≤ |q| → (O.curveFamily h₀).homeomorph (((t, q), z), p) = (((t, q), z), p) :=
    fun h => (O.curveFamily h₀).homeomorph_of_eq (.inr ⟨congrArg Neg.neg (O.curve_shift h),
      O.curve_shift h⟩) p
  rcases h with h | h | h | h
  · exact key (.inl h)
  · exact (O.curveFamily h₀).homeomorph_of_notMem (le_abs'.1 h)
  · exact key (.inr h)
  · exact (O.curveFamily h₀).homeomorph_of_eq (x := ((t, q), z))
      (.inl (cutoff_eq_zero one_pos h)) p

theorem moveSnd_of_eq {w : Place} (h : w.2 ≤ 0 ∨ 1 ≤ |w.1.1.1| ∨ 1 ≤ |w.1.1.2| ∨ 1 ≤ |w.1.2 - h₀|) :
    O.moveSnd h₀ w = w := by
  obtain ⟨⟨⟨p, q⟩, z⟩, t⟩ := w
  refine congrArg swapSnd (?_ : (O.gapFamily h₀).homeomorph (((p, t), z), q) = (((p, t), z), q))
  rcases h with h | h | h | h
  · have h1 : O.clock t ≤ O.τ := (max_eq_left ((min_le_left _ _).trans h)).trans_le O.τ_pos.le
    have h2 := O.early _ h1
    have h3 := max_eq_left ((O.grow_nonpos_iff t).2 h1)
    refine (O.gapFamily h₀).homeomorph_of_eq (x := ((p, t), z)) (.inr ⟨?_, ?_⟩) q
    · show O.q₁ O.τ - max 0 (O.grow t) = O.q₁ (O.clock t)
      rw [h3, h2.1, sub_zero]
    · show O.q₂ O.τ + max 0 (O.grow t) = O.q₂ (O.clock t)
      rw [h3, h2.2, add_zero]
  · exact (O.gapFamily h₀).homeomorph_of_eq (x := ((p, t), z))
      (.inl (mul_eq_zero_of_left (cutoff_eq_zero O.m_lt h) _)) q
  · exact (O.gapFamily h₀).homeomorph_of_notMem (le_abs'.1 h)
  · exact (O.gapFamily h₀).homeomorph_of_eq (x := ((p, t), z))
      (.inl (mul_eq_zero_of_right _ (cutoff_eq_zero one_pos h))) q

theorem time_of_eq {w : Place}
    (h : w.2 ≤ 0 ∨ 1 ≤ w.2 ∨ 1 ≤ |w.1.1.1| ∨ 2 ≤ |w.1.1.2| ∨ 1 ≤ |w.1.2 - h₀|) :
    (O.timeFamily h₀).homeomorph w = w := by
  obtain ⟨x, t⟩ := w
  rcases h with h | h | h | h | h
  · exact (O.timeFamily h₀).homeomorph_of_notMem (.inl h)
  · exact (O.timeFamily h₀).homeomorph_of_notMem (.inr h)
  · exact (O.timeFamily h₀).homeomorph_of_eq
      (.inl (mul_eq_zero_of_left (mul_eq_zero_of_left (cutoff_eq_zero O.m_lt h) _) _)) t
  · exact (O.timeFamily h₀).homeomorph_of_eq
      (.inl (mul_eq_zero_of_left (mul_eq_zero_of_right _ (cutoff_eq_zero one_lt_two h)) _)) t
  · exact (O.timeFamily h₀).homeomorph_of_eq
      (.inl (mul_eq_zero_of_right _ (cutoff_eq_zero one_pos h))) t

/-- The places move in the same way at all late times. -/
theorem moveFst_late {t : ℝ} (ht : 1 ≤ t) (x : (ℝ × ℝ) × ℝ) :
    O.moveFst h₀ (x, t) = ((O.moveFst h₀ (x, 1)).1, t) := by
  have h1 : O.clock t = O.clock 1 := by
    rw [clock, clock, min_eq_right (O.t₁_lt.le.trans ht), min_eq_right O.t₁_lt.le]
  simp [moveFst, BendFamily.homeomorph, curveFamily, swapFst, shift, curve, grow, h1]

theorem moveSnd_late {t : ℝ} (ht : 1 ≤ t) (x : (ℝ × ℝ) × ℝ) :
    O.moveSnd h₀ (x, t) = ((O.moveSnd h₀ (x, 1)).1, t) := by
  have h1 : O.clock t = O.clock 1 := by
    rw [clock, clock, min_eq_right (O.t₁_lt.le.trans ht), min_eq_right O.t₁_lt.le]
  simp [moveSnd, BendFamily.homeomorph, gapFamily, swapSnd, grow, h1]

/-- The homeomorphism that makes the surface flat. -/
def flatten : Place ≃ₜ Place :=
  (O.moveFst h₀).trans ((O.moveSnd h₀).trans (O.timeFamily h₀).homeomorph)

theorem flatten_early {w : Place} (h : w.2 ≤ 0) : O.flatten h₀ w = w := by
  rw [flatten, Homeomorph.trans_apply, Homeomorph.trans_apply, O.moveFst_of_eq h₀ (.inl h),
    O.moveSnd_of_eq h₀ (.inl h), O.time_of_eq h₀ (.inl h)]

theorem flatten_late {t : ℝ} (h : 1 ≤ t) (x : (ℝ × ℝ) × ℝ) :
    O.flatten h₀ (x, t) = ((O.flatten h₀ (x, 1)).1, t) := by
  have h1 : ∀ t, 1 ≤ t →
      O.flatten h₀ (x, t) = ((O.moveSnd h₀ ((O.moveFst h₀ (x, 1)).1, 1)).1, t) := by
    intro t h
    rw [flatten, Homeomorph.trans_apply, Homeomorph.trans_apply, O.moveFst_late h₀ h,
      O.moveSnd_late h₀ h]
    exact O.time_of_eq h₀ (.inr (.inl h))
  rw [h1 t h, h1 1 le_rfl]

theorem flatten_far {w : Place} (h : 1 ≤ |w.1.1.1| ∨ 2 ≤ |w.1.1.2| ∨ 1 ≤ |w.1.2 - h₀|) :
    O.flatten h₀ w = w := by
  have h1 : 1 ≤ |w.1.1.1| ∨ 1 ≤ |w.1.1.2| ∨ 1 ≤ |w.1.2 - h₀| :=
    h.imp_right (Or.imp_left one_le_two.trans)
  rw [flatten, Homeomorph.trans_apply, Homeomorph.trans_apply, O.moveFst_of_eq h₀ (.inr h1),
    O.moveSnd_of_eq h₀ (.inr h1), O.time_of_eq h₀ (.inr (.inr h))]

theorem flatten_outside {w : Place} (h : w ∉ inside) : (O.flatten h₀ w).1 = w.1 := by
  have h1 : 1 ≤ |w.1.1.1| ∨ 1 ≤ |w.1.1.2| ∨ 1 ≤ |w.1.2 - h₀| := by
    by_contra! h'
    exact h ⟨h'.1.le, h'.2.1.le⟩
  rw [flatten, Homeomorph.trans_apply, Homeomorph.trans_apply, O.moveFst_of_eq h₀ (.inr h1),
    O.moveSnd_of_eq h₀ (.inr h1)]
  rfl

theorem flatten_mem_inside (w : Place) : O.flatten h₀ w ∈ inside ↔ w ∈ inside :=
  (O.moveSnd_mem_inside h₀ (O.moveFst h₀ w)).trans (O.moveFst_mem_inside h₀ w)

/-- Over the square the surface becomes flat. -/
theorem flatten_mem_iff {w : Place} (hw : w ∈ inside) :
    w ∈ O.surface h₀ ↔ O.flatten h₀ w ∈ O.flatSurface h₀ :=
  (O.mem_surface_iff h₀ w).trans (O.mem_newSurface_iff h₀
    ((O.moveSnd_mem_inside h₀ _).2 ((O.moveFst_mem_inside h₀ w).2 hw)).2)

end Opening

end FurtherProofs.HaydenSundberg

end
