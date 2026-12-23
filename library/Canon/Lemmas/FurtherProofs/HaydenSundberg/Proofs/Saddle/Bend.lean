/-
Increasing bijections of the line that carry two points to two points.
-/
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic

/-!
# Bending a line at two points

An increasing bijection of the line, the identity outside an interval and affine on three pieces of
it, carries two points of the interval to two others.  It depends continuously on the points and
their targets, also where the two points and the two targets come together.  So such bijections of
all lines `{x} × ℝ` are one homeomorphism of `X × ℝ`.

## Main definitions

* `bend`: the bijection.
* `BendFamily`, `BendFamily.homeomorph`: such bijections over a space.
* `cutoff`: a function that is one on an interval and nought outside a greater one.

## Main results

* `IsBend.strictMono`, `IsBend.bend_bend`: the bijection is increasing and has an inverse.
* `continuous_bend`: its continuity.
-/

noncomputable section

open Set Filter Topology

namespace FurtherProofs.HaydenSundberg

/-- The increasing bijection of the line that is the identity outside `[l, m]`, affine between
`l`, `u`, `v` and `m`, and carries `u` to `r` and `v` to `s`. -/
def bend (l m u v r s y : ℝ) : ℝ :=
  l + min (y - l) 0 + max (y - m) 0 + max 0 (min (y - l) (u - l)) * ((r - l) / (u - l)) +
    max 0 (min (y - u) (v - u)) * ((s - r) / (v - u)) +
    max 0 (min (y - v) (m - v)) * ((m - s) / (m - v))

/-- The points `u ≤ v` inside `(l, m)` can be carried to the points `r ≤ s`. -/
structure IsBend (l m u v r s : ℝ) : Prop where
  /-- The first point is inside. -/
  left : l < u
  /-- The points are in order. -/
  le : u ≤ v
  /-- The second point is inside. -/
  right : v < m
  /-- The first target is inside. -/
  left' : l < r
  /-- The targets are in order. -/
  le' : r ≤ s
  /-- The second target is inside. -/
  right' : s < m
  /-- The points come together where the targets do. -/
  eq_iff : u = v ↔ r = s

namespace IsBend

variable {l m u v r s y : ℝ}

/-- The points can be carried back. -/
theorem symm (h : IsBend l m u v r s) : IsBend l m r s u v :=
  ⟨h.left', h.le', h.right', h.left, h.le, h.right, h.eq_iff.symm⟩

/-- The slopes of the bijection. -/
theorem slopes (h : IsBend l m u v r s) : (u - l) * ((r - l) / (u - l)) = r - l ∧
    (v - u) * ((s - r) / (v - u)) = s - r ∧ (m - v) * ((m - s) / (m - v)) = m - s := by
  refine ⟨mul_div_cancel₀ _ (by linarith [h.left]), ?_,
    mul_div_cancel₀ _ (by linarith [h.right])⟩
  rcases h.le.eq_or_lt with e | e
  · simp [e, h.eq_iff.1 e]
  · exact mul_div_cancel₀ _ (by linarith)

theorem monotone (h : IsBend l m u v r s) : Monotone (bend l m u v r s) := by
  intro y y' hy
  unfold bend
  have h1 : 0 ≤ (r - l) / (u - l) := div_nonneg (by linarith [h.left']) (by linarith [h.left])
  have h2 : 0 ≤ (s - r) / (v - u) := div_nonneg (by linarith [h.le']) (by linarith [h.le])
  have h3 : 0 ≤ (m - s) / (m - v) := div_nonneg (by linarith [h.right']) (by linarith [h.right])
  gcongr

theorem apply_of_le (h : IsBend l m u v r s) (hy : y ≤ l) : bend l m u v r s y = y := by
  obtain ⟨hl, hle, hr, -⟩ := h
  unfold bend
  rw [min_eq_left (by linarith : y - l ≤ 0), max_eq_right (by linarith : y - m ≤ 0),
    max_eq_left (min_le_of_left_le (by linarith) : min (y - l) (u - l) ≤ 0),
    max_eq_left (min_le_of_left_le (by linarith) : min (y - u) (v - u) ≤ 0),
    max_eq_left (min_le_of_left_le (by linarith) : min (y - v) (m - v) ≤ 0)]
  ring

theorem apply_left (h : IsBend l m u v r s) (hy : l ≤ y) (hy' : y ≤ u) :
    bend l m u v r s y = l + (y - l) * ((r - l) / (u - l)) := by
  obtain ⟨hl, hle, hr, -⟩ := h
  unfold bend
  rw [min_eq_right (by linarith : 0 ≤ y - l), max_eq_right (by linarith : y - m ≤ 0),
    min_eq_left (by linarith : y - l ≤ u - l), max_eq_right (by linarith : 0 ≤ y - l),
    max_eq_left (min_le_of_left_le (by linarith) : min (y - u) (v - u) ≤ 0),
    max_eq_left (min_le_of_left_le (by linarith) : min (y - v) (m - v) ≤ 0)]
  ring

theorem apply_middle (h : IsBend l m u v r s) (hy : u ≤ y) (hy' : y ≤ v) :
    bend l m u v r s y = r + (y - u) * ((s - r) / (v - u)) := by
  have h1 := h.slopes.1
  obtain ⟨hl, hle, hr, -⟩ := h
  unfold bend
  rw [min_eq_right (by linarith : 0 ≤ y - l), max_eq_right (by linarith : y - m ≤ 0),
    min_eq_right (by linarith : u - l ≤ y - l), max_eq_right (by linarith : 0 ≤ u - l), h1,
    min_eq_left (by linarith : y - u ≤ v - u), max_eq_right (by linarith : 0 ≤ y - u),
    max_eq_left (min_le_of_left_le (by linarith) : min (y - v) (m - v) ≤ 0)]
  ring

theorem apply_right (h : IsBend l m u v r s) (hy : v ≤ y) (hy' : y ≤ m) :
    bend l m u v r s y = s + (y - v) * ((m - s) / (m - v)) := by
  obtain ⟨h1, h2, -⟩ := h.slopes
  obtain ⟨hl, hle, hr, -⟩ := h
  unfold bend
  rw [min_eq_right (by linarith : 0 ≤ y - l), max_eq_right (by linarith : y - m ≤ 0),
    min_eq_right (by linarith : u - l ≤ y - l), max_eq_right (by linarith : 0 ≤ u - l), h1,
    min_eq_right (by linarith : v - u ≤ y - u), max_eq_right (by linarith : 0 ≤ v - u), h2,
    min_eq_left (by linarith : y - v ≤ m - v), max_eq_right (by linarith : 0 ≤ y - v)]
  ring

theorem apply_of_ge (h : IsBend l m u v r s) (hy : m ≤ y) : bend l m u v r s y = y := by
  obtain ⟨h1, h2, h3⟩ := h.slopes
  obtain ⟨hl, hle, hr, -⟩ := h
  unfold bend
  rw [min_eq_right (by linarith : 0 ≤ y - l), max_eq_left (by linarith : 0 ≤ y - m),
    min_eq_right (by linarith : u - l ≤ y - l), max_eq_right (by linarith : 0 ≤ u - l), h1,
    min_eq_right (by linarith : v - u ≤ y - u), max_eq_right (by linarith : 0 ≤ v - u), h2,
    min_eq_right (by linarith : m - v ≤ y - v), max_eq_right (by linarith : 0 ≤ m - v), h3]
  ring

theorem apply_fst (h : IsBend l m u v r s) : bend l m u v r s u = r := by
  simp [h.apply_middle le_rfl h.le]

theorem apply_snd (h : IsBend l m u v r s) : bend l m u v r s v = s := by
  simp [h.apply_right le_rfl h.right.le]

/-- The bijection that carries the points back is the inverse. -/
theorem bend_bend (h : IsBend l m u v r s) (y : ℝ) :
    bend l m r s u v (bend l m u v r s y) = y := by
  have hm := h.monotone
  have hl := h.apply_of_le le_rfl
  have hr := h.apply_of_ge le_rfl
  have key : ∀ {a b c d x : ℝ}, (b - a = 0 → x = a) → (b - a = 0 ↔ d - c = 0) →
      a + (c + (x - a) * ((d - c) / (b - a)) - c) * ((b - a) / (d - c)) = x := by
    intro a b c d x h0 h1
    by_cases e : b - a = 0
    · simp [e, h0 e]
    · have e' : d - c ≠ 0 := fun e' => e (h1.2 e')
      field_simp
      ring
  rcases le_total y l with a | a
  · rw [h.apply_of_le a, h.symm.apply_of_le a]
  rcases le_total y u with b | b
  · have h1 := hm a
    have h2 := hm b
    rw [hl] at h1
    rw [h.apply_fst] at h2
    rw [h.symm.apply_left h1 h2, h.apply_left a b]
    exact key (fun e => by linarith [h.left])
      ⟨fun e => by linarith [h.left], fun e => by linarith [h.left']⟩
  rcases le_total y v with c | c
  · have h1 := hm b
    have h2 := hm c
    rw [h.apply_fst] at h1
    rw [h.apply_snd] at h2
    rw [h.symm.apply_middle h1 h2, h.apply_middle b c]
    exact key (fun e => by linarith) (by
      rw [sub_eq_zero, sub_eq_zero, eq_comm, h.eq_iff, eq_comm])
  rcases le_total y m with d | d
  · have h1 := hm c
    have h2 := hm d
    rw [h.apply_snd] at h1
    rw [hr] at h2
    rw [h.symm.apply_right h1 h2, h.apply_right c d]
    exact key (fun e => by linarith [h.right])
      ⟨fun e => by linarith [h.right], fun e => by linarith [h.right']⟩
  · rw [h.apply_of_ge d, h.symm.apply_of_ge d]

theorem strictMono (h : IsBend l m u v r s) : StrictMono (bend l m u v r s) :=
  h.monotone.strictMono_of_injective (Function.LeftInverse.injective h.bend_bend)

/-- Nothing moves if the points stay where they are. -/
theorem bend_self (h : IsBend l m u v u v) (y : ℝ) : bend l m u v u v y = y := by
  have key : ∀ {a b x : ℝ}, (b - a = 0 → x = a) → a + (x - a) * ((b - a) / (b - a)) = x := by
    intro a b x h0
    by_cases e : b - a = 0
    · simp [e, h0 e]
    · rw [div_self e]
      ring
  rcases le_total y l with a | a
  · exact h.apply_of_le a
  rcases le_total y u with b | b
  · exact (h.apply_left a b).trans (key fun e => by linarith [h.left])
  rcases le_total y v with c | c
  · exact (h.apply_middle b c).trans (key fun e => by linarith)
  rcases le_total y m with d | d
  · exact (h.apply_right c d).trans (key fun e => by linarith [h.right])
  · exact h.apply_of_ge d

/-- The points can also be carried a part of the way. -/
theorem damp (h : IsBend l m u v r s) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    IsBend l m u v (u + a * (r - u)) (v + a * (s - v)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨ha, ha'⟩ := ha
  refine ⟨h1, h2, h3, ?_, by nlinarith, ?_, fun e => by rw [e, h7.1 e], fun e => ?_⟩
  · rcases le_total u r with h | h <;> nlinarith
  · rcases le_total v s with h | h <;> nlinarith
  by_contra hne
  have h8 := h2.lt_of_ne hne
  have h9 := h5.lt_of_ne fun e' => hne (h7.2 e')
  rcases ha.eq_or_lt with rfl | ha
  · linarith
  · nlinarith

theorem eq_fst_iff (h : IsBend l m u v r s) : bend l m u v r s y = r ↔ y = u :=
  ⟨fun e => h.strictMono.injective (e.trans h.apply_fst.symm), fun e => e ▸ h.apply_fst⟩

theorem eq_snd_iff (h : IsBend l m u v r s) : bend l m u v r s y = s ↔ y = v :=
  ⟨fun e => h.strictMono.injective (e.trans h.apply_snd.symm), fun e => e ▸ h.apply_snd⟩

theorem le_fst_iff (h : IsBend l m u v r s) : bend l m u v r s y ≤ r ↔ y ≤ u :=
  ⟨fun e => h.strictMono.le_iff_le.1 (e.trans_eq h.apply_fst.symm),
    fun e => (h.monotone e).trans_eq h.apply_fst⟩

theorem fst_le_iff (h : IsBend l m u v r s) : r ≤ bend l m u v r s y ↔ u ≤ y :=
  ⟨fun e => h.strictMono.le_iff_le.1 (h.apply_fst.trans_le e),
    fun e => h.apply_fst.symm.trans_le (h.monotone e)⟩

theorem le_snd_iff (h : IsBend l m u v r s) : bend l m u v r s y ≤ s ↔ y ≤ v :=
  ⟨fun e => h.strictMono.le_iff_le.1 (e.trans_eq h.apply_snd.symm),
    fun e => (h.monotone e).trans_eq h.apply_snd⟩

theorem snd_le_iff (h : IsBend l m u v r s) : s ≤ bend l m u v r s y ↔ v ≤ y :=
  ⟨fun e => h.strictMono.le_iff_le.1 (h.apply_snd.trans_le e),
    fun e => h.apply_snd.symm.trans_le (h.monotone e)⟩

end IsBend

section Family

variable {X : Type*} [TopologicalSpace X] {l m : ℝ} {u v r s : X → ℝ}

/-- A quotient `e / d` with a factor between nought and `d` is continuous where `d` vanishes, if `e`
vanishes there too. -/
theorem continuous_mul_div {c d e : X → ℝ} (hc : Continuous c) (hd : Continuous d)
    (he : Continuous e) (h0 : ∀ x, 0 ≤ c x) (hcd : ∀ x, c x ≤ d x) (h : ∀ x, d x = 0 → e x = 0) :
    Continuous fun x => c x * (e x / d x) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : d x = 0
  · have hle : ∀ y, ‖c y * (e y / d y)‖ ≤ ‖e y‖ := fun y => by
      have h1 : c y * (e y / d y) = c y / d y * e y := by ring
      rw [h1, norm_mul, Real.norm_of_nonneg (div_nonneg (h0 y) ((h0 y).trans (hcd y)))]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (div_le_one_of_le₀ (hcd y) ((h0 y).trans (hcd y)))
    show Tendsto _ _ (𝓝 (c x * (e x / d x)))
    rw [hx, div_zero, mul_zero]
    exact squeeze_zero_norm hle (by simpa [h x hx] using he.norm.tendsto x)
  · exact hc.continuousAt.mul (he.continuousAt.div hd.continuousAt hx)

/-- The bijection depends continuously on the points and their targets. -/
theorem continuous_bend {y : X → ℝ} (hu : Continuous u) (hv : Continuous v) (hr : Continuous r)
    (hs : Continuous s) (hy : Continuous y) (h : ∀ x, IsBend l m (u x) (v x) (r x) (s x)) :
    Continuous fun x => bend l m (u x) (v x) (r x) (s x) (y x) := by
  have h1 : Continuous fun x => (r x - l) / (u x - l) :=
    (hr.sub continuous_const).div (hu.sub continuous_const) fun x => (sub_pos.2 (h x).left).ne'
  have h2 : Continuous fun x => (m - s x) / (m - v x) :=
    (continuous_const.sub hs).div (continuous_const.sub hv) fun x => (sub_pos.2 (h x).right).ne'
  have h3 : Continuous fun x =>
      max 0 (min (y x - u x) (v x - u x)) * ((s x - r x) / (v x - u x)) :=
    continuous_mul_div (by fun_prop) (by fun_prop) (by fun_prop) (fun x => le_max_left _ _)
      (fun x => max_le (sub_nonneg.2 (h x).le) (min_le_right _ _)) fun x hx => by
        rw [sub_eq_zero] at hx ⊢
        exact ((h x).eq_iff.1 hx.symm).symm
  unfold bend
  fun_prop

end Family

/-- Points `u x ≤ v x` inside `(l, m)` over a space `X`, which are to be carried to the points
`r x ≤ s x`, and the part `a x` of the way that they go. -/
structure BendFamily (X : Type*) [TopologicalSpace X] (l m : ℝ) where
  /-- The first point. -/
  u : X → ℝ
  /-- The second point. -/
  v : X → ℝ
  /-- Where the first point is to go. -/
  r : X → ℝ
  /-- Where the second point is to go. -/
  s : X → ℝ
  /-- The part of the way. -/
  a : X → ℝ
  /-- The first point moves continuously. -/
  continuous_u : Continuous u
  /-- The second point moves continuously. -/
  continuous_v : Continuous v
  /-- The first target moves continuously. -/
  continuous_r : Continuous r
  /-- The second target moves continuously. -/
  continuous_s : Continuous s
  /-- The part of the way changes continuously. -/
  continuous_a : Continuous a
  /-- The points can be carried to their targets. -/
  isBend : ∀ x, IsBend l m (u x) (v x) (r x) (s x)
  /-- The part of the way is between nought and one. -/
  mem : ∀ x, a x ∈ Icc (0 : ℝ) 1

namespace BendFamily

variable {X : Type*} [TopologicalSpace X] {l m : ℝ} (F : BendFamily X l m) {x : X}

/-- The bijections of the lines `{x} × ℝ` that carry the points a part of their way. -/
def homeomorph : X × ℝ ≃ₜ X × ℝ where
  toFun p := (p.1, bend l m (F.u p.1) (F.v p.1) (F.u p.1 + F.a p.1 * (F.r p.1 - F.u p.1))
    (F.v p.1 + F.a p.1 * (F.s p.1 - F.v p.1)) p.2)
  invFun p := (p.1, bend l m (F.u p.1 + F.a p.1 * (F.r p.1 - F.u p.1))
    (F.v p.1 + F.a p.1 * (F.s p.1 - F.v p.1)) (F.u p.1) (F.v p.1) p.2)
  left_inv p := Prod.ext rfl (((F.isBend p.1).damp (F.mem p.1)).bend_bend p.2)
  right_inv p := Prod.ext rfl (((F.isBend p.1).damp (F.mem p.1)).symm.bend_bend p.2)
  continuous_toFun := by
    obtain ⟨u, v, r, s, a, hu, hv, hr, hs, ha, h, h'⟩ := F
    exact continuous_fst.prodMk (continuous_bend (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) continuous_snd fun p => (h p.1).damp (h' p.1))
  continuous_invFun := by
    obtain ⟨u, v, r, s, a, hu, hv, hr, hs, ha, h, h'⟩ := F
    exact continuous_fst.prodMk (continuous_bend (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) continuous_snd fun p => ((h p.1).damp (h' p.1)).symm)

/-- Where they go the whole way, the points reach their targets. -/
theorem homeomorph_of_one (h : F.a x = 1) (y : ℝ) :
    F.homeomorph (x, y) = (x, bend l m (F.u x) (F.v x) (F.r x) (F.s x) y) := by
  simp [homeomorph, h]

/-- Where the points do not move, nothing moves. -/
theorem homeomorph_of_eq (h : F.a x = 0 ∨ F.r x = F.u x ∧ F.s x = F.v x) (y : ℝ) :
    F.homeomorph (x, y) = (x, y) := by
  have h1 := (F.isBend x).damp (F.mem x)
  have h2 : F.u x + F.a x * (F.r x - F.u x) = F.u x ∧
      F.v x + F.a x * (F.s x - F.v x) = F.v x := by
    rcases h with h | ⟨h, h'⟩ <;> simp [*]
  rw [h2.1, h2.2] at h1
  simp [homeomorph, h2, h1.bend_self]

/-- Nothing moves outside the interval `(l, m)`. -/
theorem homeomorph_of_notMem {y : ℝ} (h : y ≤ l ∨ m ≤ y) : F.homeomorph (x, y) = (x, y) := by
  have h1 := (F.isBend x).damp (F.mem x)
  rcases h with h | h
  · simp [homeomorph, h1.apply_of_le h]
  · simp [homeomorph, h1.apply_of_ge h]

/-- The bijections keep the interval `[l, m]`. -/
theorem homeomorph_mem_iff (y : ℝ) : (F.homeomorph (x, y)).2 ∈ Icc l m ↔ y ∈ Icc l m := by
  have h := (F.isBend x).damp (F.mem x)
  have h1 := h.strictMono.le_iff_le (a := l) (b := y)
  have h2 := h.strictMono.le_iff_le (a := y) (b := m)
  rw [h.apply_of_le le_rfl] at h1
  rw [h.apply_of_ge le_rfl] at h2
  exact and_congr h1 h2

end BendFamily

/-- The number one on `[-a, a]` and nought outside `[-b, b]`. -/
def cutoff (a b x : ℝ) : ℝ := max 0 (min 1 ((b - |x|) / (b - a)))

theorem continuous_cutoff (a b : ℝ) : Continuous (cutoff a b) := by
  unfold cutoff
  fun_prop

theorem cutoff_mem (a b x : ℝ) : cutoff a b x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem cutoff_eq_one {a b x : ℝ} (h : a < b) (hx : |x| ≤ a) : cutoff a b x = 1 := by
  have : 1 ≤ (b - |x|) / (b - a) := by rw [one_le_div (by linarith)]; linarith
  rw [cutoff, min_eq_left this, max_eq_right zero_le_one]

theorem cutoff_eq_zero {a b x : ℝ} (h : a < b) (hx : b ≤ |x|) : cutoff a b x = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith)))

end FurtherProofs.HaydenSundberg

end
