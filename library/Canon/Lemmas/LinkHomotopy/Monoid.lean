/-
The monoid laws of stacking, for configurations of strands up to link homotopy.
-/
import Canon.Lemmas.LinkHomotopy.Config

/-!
# Stacking of configurations up to link homotopy

Changing the parameter of all strands by one map and the height by one increasing map is a link
homotopy, and so is showing more of the vertical lines below and above a configuration.  Hence
stacking is associative up to link homotopy, with the straight configuration as a unit.

## Main results

* `LinkHomotopy.Config.homotopic_of_reparam`: change of parameter and height.
* `LinkHomotopy.Config.stack_assoc`, `LinkHomotopy.Config.stack_straight`,
  `LinkHomotopy.Config.straight_stack`: the monoid laws.
-/

open Set Function
open scoped unitInterval

noncomputable section

namespace LinkHomotopy

namespace Config

variable {n : ℕ} {p : Fin n → ℂ}

/-- A configuration does not change when it is reflected twice. -/
theorem reflect_reflect (c : Config p) : c.reflect.reflect = c := by
  ext1 i t
  show flip (flip (c.path i (unitInterval.symm (unitInterval.symm t)))) = c.path i t
  simp [flip]

/-- The lower half of a stack. -/
theorem stack_path_of_le (c d : Config p) (i : Fin n) {t s : I} (h : (t : ℝ) ≤ 1 / 2)
    (hs : (s : ℝ) = 2 * t) : (c.stack d).path i t = lower (c.path i s) := by
  show stackPath c d i t = _
  rw [stackPath_apply, dif_pos h]
  exact congrArg (fun u => lower (c.path i u)) (Subtype.ext hs.symm)

/-- The upper half of a stack. -/
theorem stack_path_of_lt (c d : Config p) (i : Fin n) {t s : I} (h : (1 : ℝ) / 2 < t)
    (hs : (s : ℝ) = 2 * t - 1) : (c.stack d).path i t = upper (d.path i s) := by
  show stackPath c d i t = _
  rw [stackPath_apply, dif_neg (not_le.2 h)]
  exact congrArg (fun u => upper (d.path i u)) (Subtype.ext hs.symm)

/-- A point of the interval inside it. -/
theorem coe_mem_Ioo {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) : (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
  ⟨lt_of_le_of_ne t.2.1 fun e => h0 (Subtype.ext e.symm),
    lt_of_le_of_ne t.2.2 fun e => h1 (Subtype.ext e)⟩

/-! ### Change of parameter and height -/

/-- If the strands of `d` are those of `c` with the parameter changed by one map and the height by
one increasing map, then `d` is link-homotopic to `c`. -/
theorem homotopic_of_reparam {c d : Config p} {φ : ℝ → ℝ} {ψ : I → I} (hφc : Continuous φ)
    (hφ : StrictMonoOn φ (Icc 0 1)) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1) (hψc : Continuous ψ)
    (hψ0 : ψ 0 = 0) (hψ1 : ψ 1 = 1) (hψ : ∀ t, t ≠ 0 → t ≠ 1 → ψ t ≠ 0 ∧ ψ t ≠ 1)
    (h : ∀ i t, d.path i t = ((c.path i (ψ t)).1, φ (c.path i (ψ t)).2)) : c.Homotopic d := by
  let φu : I → ℝ → ℝ := fun u y => (1 - (u : ℝ)) * y + u * φ y
  let ψu : I → I → I := fun u t => ⟨(1 - (u : ℝ)) * t + u * (ψ t : ℝ),
    convex_Icc (0 : ℝ) 1 t.2 (ψ t).2 (by linarith [u.2.2]) u.2.1 (by ring)⟩
  have hmono : ∀ u, StrictMonoOn (φu u) (Icc 0 1) := by
    intro u x hx y hy hxy
    have := hφ hx hy hxy
    rcases eq_or_lt_of_le u.2.1 with e | e
    · simp [φu, ← e, hxy]
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hxy.le (by linarith [u.2.2]))
        (mul_lt_mul_of_pos_left this e)
  have hval : ∀ u, ∀ y ∈ Icc (0 : ℝ) 1, φu u y ∈ Icc (0 : ℝ) 1 ∧
      (y ∈ Ioo (0 : ℝ) 1 → φu u y ∈ Ioo (0 : ℝ) 1) := by
    intro u y hy
    have h0 : φu u 0 = 0 := by simp [φu, hφ0]
    have h1 : φu u 1 = 1 := by simp [φu, hφ1]
    have l0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have l1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    exact ⟨⟨h0 ▸ (hmono u).monotoneOn l0 hy hy.1, h1 ▸ (hmono u).monotoneOn hy l1 hy.2⟩,
      fun hy' => ⟨h0 ▸ hmono u l0 hy hy'.1, h1 ▸ hmono u hy l1 hy'.2⟩⟩
  have hin : ∀ (u t : I), t ≠ 0 → t ≠ 1 → ψu u t ≠ 0 ∧ ψu u t ≠ 1 := by
    intro u t h0 h1
    obtain ⟨a, b⟩ := coe_mem_Ioo h0 h1
    obtain ⟨a', b'⟩ := coe_mem_Ioo (hψ t h0 h1).1 (hψ t h0 h1).2
    have := convex_Ioo (0 : ℝ) 1 ⟨a, b⟩ ⟨a', b'⟩ (show 0 ≤ 1 - (u : ℝ) by linarith [u.2.2]) u.2.1
      (by ring)
    exact ⟨fun e => this.1.ne' (congrArg Subtype.val e),
      fun e => this.2.ne (congrArg Subtype.val e)⟩
  have e0 : ∀ u, ψu u 0 = 0 := fun u => Subtype.ext (by simp [ψu, hψ0])
  have e1 : ∀ u, ψu u 1 = 1 := fun u => Subtype.ext (by simp [ψu, hψ1])
  let C : I → Config p := fun u =>
    { path := fun i =>
        { toFun := fun t => ((c.path i (ψu u t)).1, φu u (c.path i (ψu u t)).2)
          continuous_toFun := by fun_prop
          source' := by simp [e0, φu, hφ0]
          target' := by simp [e1, φu, hφ1] }
      mem := fun i t => ⟨(c.mem i _).1, (hval u _ (c.mem i _).2).1⟩
      height_mem := fun i t h0 h1 =>
        (hval u _ (c.mem i _).2).2 (c.height_mem i _ (hin u t h0 h1).1 (hin u t h0 h1).2)
      path_ne := fun i j hij s t e => c.path_ne i j hij _ _ <|
        Prod.ext (congrArg Prod.fst e :)
          ((hmono u).injOn (c.mem i _).2 (c.mem j _).2 (congrArg Prod.snd e :)) }
  have hC0 : C 0 = c := by
    ext1 i t
    simp [C, φu, ψu]
  have hC1 : C 1 = d := by
    ext1 i t
    rw [h]
    simp [C, φu, ψu]
  rw [← hC0, ← hC1]
  exact homotopic_of_family C fun i =>
    show Continuous fun z : I × I =>
      ((c.path i (ψu z.1 z.2)).1, φu z.1 (c.path i (ψu z.1 z.2)).2) by fun_prop

/-- Stacking is associative up to link homotopy. -/
theorem stack_assoc (c d e : Config p) :
    ((c.stack d).stack e).Homotopic (c.stack (d.stack e)) := by
  let ψ : I → I := fun t => ⟨max (max ((t : ℝ) / 2) (t - 1 / 4)) (2 * t - 1), by
    constructor
    · exact le_max_of_le_left (le_max_of_le_left (by linarith [t.2.1]))
    · exact max_le (max_le (by linarith [t.2.2]) (by linarith [t.2.2])) (by linarith [t.2.2])⟩
  refine homotopic_of_reparam (φ := fun y => min (min (2 * y) (y + 1 / 4)) (y / 2 + 1 / 2))
    (ψ := ψ) (by fun_prop) ?_ (by norm_num) (by norm_num) (by fun_prop)
    (Subtype.ext (by norm_num [ψ])) (Subtype.ext (by norm_num [ψ])) ?_ ?_
  · intro x _ y _ hxy
    exact lt_min (lt_min (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith))
      (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)))
      ((min_le_right _ _).trans_lt (by linarith))
  · intro t h0 h1
    obtain ⟨a, b⟩ := coe_mem_Ioo h0 h1
    exact ⟨fun e => (lt_max_of_lt_left (lt_max_of_lt_left (half_pos a))).ne'
      (congrArg Subtype.val e), fun e => (max_lt (max_lt (by linarith) (by linarith))
        (by linarith) : (ψ t : ℝ) < 1).ne (congrArg Subtype.val e)⟩
  intro i t
  have hw := fun (c : Config p) (u : I) => (c.mem i u).2
  rcases le_or_gt (t : ℝ) (1 / 2) with h | h
  · let u : I := ⟨2 * t, by linarith [t.2.1], by linarith⟩
    have hψt : (ψ t : ℝ) = t / 2 := by
      show max (max ((t : ℝ) / 2) (t - 1 / 4)) (2 * t - 1) = t / 2
      rw [max_eq_left, max_eq_left] <;>
        first | linarith | (rw [max_eq_left] <;> linarith [t.2.1])
    rw [stack_path_of_le c _ i h (s := u) rfl,
      stack_path_of_le _ e i (by rw [hψt]; linarith [t.2.1]) (s := t) (by rw [hψt]; ring),
      stack_path_of_le c d i h (s := u) rfl]
    obtain ⟨hy0, hy1⟩ := hw c u
    refine Prod.ext rfl ?_
    simp only [lower, ContinuousMap.coe_mk]
    rw [min_eq_left, min_eq_left] <;>
      first | linarith | (rw [min_eq_left] <;> linarith)
  rcases le_or_gt (t : ℝ) (3 / 4) with h' | h'
  · let u : I := ⟨4 * t - 2, by linarith, by linarith⟩
    let v : I := ⟨2 * t - 1 / 2, by linarith, by linarith⟩
    let w : I := ⟨2 * t - 1, by linarith, by linarith⟩
    have hψt : (ψ t : ℝ) = t - 1 / 4 := by
      show max (max ((t : ℝ) / 2) (t - 1 / 4)) (2 * t - 1) = t - 1 / 4
      rw [max_eq_left, max_eq_right] <;>
        first | linarith | (rw [max_eq_right] <;> linarith)
    rw [stack_path_of_lt c _ i h (s := w) rfl,
      stack_path_of_le d e i (show (2 : ℝ) * t - 1 ≤ 1 / 2 by linarith) (t := w) (s := u)
        (show (4 : ℝ) * t - 2 = 2 * (2 * t - 1) by ring),
      stack_path_of_le _ e i (by rw [hψt]; linarith) (s := v)
        (by rw [hψt]; show (2 : ℝ) * t - 1 / 2 = _; ring),
      stack_path_of_lt c d i (show (1 : ℝ) / 2 < 2 * t - 1 / 2 by linarith) (t := v) (s := u)
        (show (4 : ℝ) * t - 2 = 2 * (2 * t - 1 / 2) - 1 by ring)]
    obtain ⟨hy0, hy1⟩ := hw d u
    refine Prod.ext rfl ?_
    simp only [lower, upper, ContinuousMap.coe_mk]
    rw [min_eq_left, min_eq_right] <;>
      first | linarith | (rw [min_eq_right] <;> linarith)
  · let u : I := ⟨4 * t - 3, by linarith, by linarith [t.2.2]⟩
    let w : I := ⟨2 * t - 1, by linarith, by linarith [t.2.2]⟩
    have hψt : (ψ t : ℝ) = 2 * t - 1 := max_eq_right (max_le (by linarith) (by linarith))
    rw [stack_path_of_lt c _ i h (s := w) rfl,
      stack_path_of_lt d e i (show (1 : ℝ) / 2 < 2 * t - 1 by linarith) (t := w) (s := u)
        (show (4 : ℝ) * t - 3 = 2 * (2 * t - 1) - 1 by ring),
      stack_path_of_lt _ e i (by rw [hψt]; linarith) (s := u)
        (by rw [hψt]; show (4 : ℝ) * t - 3 = _; ring)]
    obtain ⟨hy0, hy1⟩ := hw e u
    refine Prod.ext rfl ?_
    simp only [upper, ContinuousMap.coe_mk]
    rw [min_eq_right]
    · ring
    · exact le_min (by linarith) (by linarith)

/-! ### Windows: the unit laws -/

/-- The `i`-th strand, continued below and above by the vertical lines. -/
def extendedPoint (c : Config p) (i : Fin n) (s : ℝ) : ℂ × ℝ :=
  ((c.path i (projIcc 0 1 zero_le_one s)).1,
    (c.path i (projIcc 0 1 zero_le_one s)).2 + min s 0 + max (s - 1) 0)

/-- Where the points of the continued strand lie. -/
theorem extendedPoint_cases (c : Config p) (i : Fin n) (s : ℝ) :
    (s ≤ 0 ∧ c.extendedPoint i s = (p i, s)) ∨ (1 ≤ s ∧ c.extendedPoint i s = (p i, s)) ∨
      ∃ h : s ∈ Icc (0 : ℝ) 1, s ∈ Ioo (0 : ℝ) 1 ∧ c.extendedPoint i s = c.path i ⟨s, h⟩ ∧
        (c.path i ⟨s, h⟩).2 ∈ Ioo (0 : ℝ) 1 := by
  rcases le_or_gt s 0 with h | h
  · refine Or.inl ⟨h, ?_⟩
    rw [extendedPoint, projIcc_of_le_left zero_le_one h, min_eq_left h,
      max_eq_right (by linarith), show (⟨0, left_mem_Icc.2 zero_le_one⟩ : I) = 0 from rfl,
      Path.source]
    simp
  rcases le_or_gt 1 s with h' | h'
  · refine Or.inr (Or.inl ⟨h', ?_⟩)
    rw [extendedPoint, projIcc_of_right_le zero_le_one h', min_eq_right h.le,
      max_eq_left (by linarith), show (⟨1, right_mem_Icc.2 zero_le_one⟩ : I) = 1 from rfl,
      Path.target]
    simp
  · refine Or.inr (Or.inr ⟨⟨h.le, h'.le⟩, ⟨h, h'⟩, ?_, c.height_mem i _
      (fun e => h.ne' (congrArg Subtype.val e)) fun e => h'.ne (congrArg Subtype.val e)⟩)
    rw [extendedPoint, projIcc_of_mem _ ⟨h.le, h'.le⟩, min_eq_right h.le,
      max_eq_right (by linarith)]
    simp

/-- Continued strands of different indices do not meet. -/
theorem extendedPoint_ne (c : Config p) {i j : Fin n} (hij : i ≠ j) (s s' : ℝ) :
    c.extendedPoint i s ≠ c.extendedPoint j s' := by
  intro e
  have hp : p i ≠ p j := fun e' => c.path_ne i j hij 0 0 (by simp [e'])
  have e2 := congrArg Prod.snd e
  rcases c.extendedPoint_cases i s with ⟨a, h⟩ | ⟨a, h⟩ | ⟨_, _, h, a⟩ <;>
    rcases c.extendedPoint_cases j s' with ⟨b, h'⟩ | ⟨b, h'⟩ | ⟨_, _, h', b⟩ <;>
      rw [h, h'] at e e2 <;>
      first
        | exact hp (congrArg Prod.fst e)
        | exact c.path_ne i j hij _ _ e
        | (obtain ⟨_, _⟩ := a; linarith)
        | (obtain ⟨_, _⟩ := b; linarith)

/-- The part of a configuration, continued by the vertical lines, between the parameters `a ≤ 0`
and `b ≥ 1`, stretched to the unit cylinder. -/
def window (c : Config p) (a b : ℝ) (ha : a ≤ 0) (hb : 1 ≤ b) : Config p where
  path i :=
    { toFun := fun t => ((c.extendedPoint i (a + (b - a) * t)).1,
        ((c.extendedPoint i (a + (b - a) * t)).2 - a) / (b - a))
      continuous_toFun := by simp only [extendedPoint]; fun_prop
      source' := by
        obtain ⟨-, h⟩ | ⟨h1, -⟩ | ⟨h1, h2, -⟩ := c.extendedPoint_cases i a
        · simp [h]
        · linarith
        · linarith [h2.1]
      target' := by
        obtain ⟨h1, -⟩ | ⟨-, h⟩ | ⟨h1, h2, -⟩ := c.extendedPoint_cases i b
        · linarith
        · simp [h, div_self (show b - a ≠ 0 by linarith)]
        · linarith [h2.2] }
  mem i t := by
    have hs : a + (b - a) * t ∈ Icc a b := ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
    have key : (c.extendedPoint i (a + (b - a) * t)).2 ∈ Icc a b := by
      obtain ⟨-, h⟩ | ⟨-, h⟩ | ⟨_, -, h, h3⟩ := c.extendedPoint_cases i (a + (b - a) * t) <;>
        rw [h]
      · exact hs
      · exact hs
      · exact ⟨ha.trans h3.1.le, h3.2.le.trans hb⟩
    exact ⟨(c.mem i _).1, div_nonneg (by linarith [key.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [key.2])⟩
  height_mem i t h0 h1 := by
    obtain ⟨u, v⟩ := coe_mem_Ioo h0 h1
    have hs : a + (b - a) * t ∈ Ioo a b := ⟨by nlinarith, by nlinarith⟩
    have key : (c.extendedPoint i (a + (b - a) * t)).2 ∈ Ioo a b := by
      obtain ⟨-, h⟩ | ⟨-, h⟩ | ⟨_, -, h, h3⟩ := c.extendedPoint_cases i (a + (b - a) * t) <;>
        rw [h]
      · exact hs
      · exact hs
      · exact ⟨ha.trans_lt h3.1, h3.2.trans_le hb⟩
    exact ⟨div_pos (by linarith [key.1]) (by linarith),
      (div_lt_one (by linarith)).2 (by linarith [key.2])⟩
  path_ne i j hij s t e := by
    refine c.extendedPoint_ne hij _ _ (Prod.ext (congrArg Prod.fst e :) ?_)
    have := congrArg Prod.snd e
    have hab : b - a ≠ 0 := by linarith
    simpa [div_left_inj' hab] using this

/-- A window is link-homotopic to the configuration. -/
theorem homotopic_window (c : Config p) {a b : ℝ} (ha : a ≤ 0) (hb : 1 ≤ b) :
    c.Homotopic (c.window a b ha hb) := by
  have h0 : c.window ((0 : I) * a) (1 + (0 : I) * (b - 1)) (by simp) (by simp) = c := by
    ext1 i t
    have e : c.extendedPoint i t = c.path i t := by
      rw [extendedPoint, projIcc_of_mem _ t.2, min_eq_right t.2.1,
        max_eq_right (by linarith [t.2.2])]
      simp
    simp [window, e]
  have h1 : c.window ((1 : I) * a) (1 + (1 : I) * (b - 1)) (by simpa using ha) (by simpa using hb) =
      c.window a b ha hb := by
    ext1 i t
    simp [window]
  rw [← h1]
  nth_rw 1 [← h0]
  refine homotopic_of_family (fun u : I => c.window (u * a) (1 + u * (b - 1))
    (mul_nonpos_of_nonneg_of_nonpos u.2.1 ha)
    (le_add_of_nonneg_right (mul_nonneg u.2.1 (by linarith)))) fun i => ?_
  show Continuous fun z : I × I =>
    ((c.extendedPoint i (z.1 * a + (1 + z.1 * (b - 1) - z.1 * a) * z.2)).1,
      ((c.extendedPoint i (z.1 * a + (1 + z.1 * (b - 1) - z.1 * a) * z.2)).2 - z.1 * a) /
        (1 + z.1 * (b - 1) - z.1 * a))
  have hne : ∀ z : I × I, (1 + z.1 * (b - 1) - z.1 * a : ℝ) ≠ 0 := fun z => by
    nlinarith [mul_nonneg z.1.2.1 (sub_nonneg.2 hb), mul_nonpos_of_nonneg_of_nonpos z.1.2.1 ha]
  simp only [extendedPoint]
  fun_prop (disch := exact hne)

/-- The straight configuration on top of a configuration changes nothing up to link homotopy. -/
theorem stack_straight (c : Config p) (hp : ∀ i, p i ∈ Metric.closedBall (0 : ℂ) 1)
    (hinj : Injective p) : (c.stack (straight p hp hinj)).Homotopic c := by
  refine Homotopic.trans ?_ (c.homotopic_window le_rfl one_le_two).symm
  convert Homotopic.refl (c.stack (straight p hp hinj)) using 1
  ext1 i t
  show ((c.extendedPoint i (0 + (2 - 0) * t)).1,
    ((c.extendedPoint i (0 + (2 - 0) * t)).2 - 0) / (2 - 0)) = _
  rw [zero_add, sub_zero]
  rcases le_or_gt (t : ℝ) (1 / 2) with h | h
  · rw [stack_path_of_le c _ i h (s := ⟨2 * t, by linarith [t.2.1], by linarith⟩) rfl,
      extendedPoint, projIcc_of_mem _ (⟨by linarith [t.2.1], by linarith⟩ :
        (2 * t : ℝ) ∈ Icc (0 : ℝ) 1), min_eq_right (by linarith [t.2.1]),
      max_eq_right (by linarith)]
    simp [lower]
  · rw [stack_path_of_lt c _ i h (s := ⟨2 * t - 1, by linarith, by linarith [t.2.2]⟩) rfl]
    obtain ⟨h1, -⟩ | ⟨-, he⟩ | ⟨-, h2, -⟩ := c.extendedPoint_cases i (2 * t)
    · linarith
    · rw [he]
      simp only [straight, upper, ContinuousMap.coe_mk, sub_zero]
      refine Prod.ext rfl ?_
      show (2 * t : ℝ) / 2 = 1 / 2 + (2 * t - 1) / 2
      ring
    · linarith [h2.2]

/-- The straight configuration below a configuration changes nothing up to link homotopy. -/
theorem straight_stack (c : Config p) (hp : ∀ i, p i ∈ Metric.closedBall (0 : ℂ) 1)
    (hinj : Injective p) : ((straight p hp hinj).stack c).Homotopic c := by
  refine Homotopic.trans ?_ (c.homotopic_window (a := -1) (by norm_num) le_rfl).symm
  convert Homotopic.refl ((straight p hp hinj).stack c) using 1
  ext1 i t
  show ((c.extendedPoint i (-1 + (1 - -1) * t)).1,
    ((c.extendedPoint i (-1 + (1 - -1) * t)).2 - -1) / (1 - -1)) = _
  rw [show -1 + (1 - -1) * (t : ℝ) = 2 * t - 1 by ring]
  rcases le_or_gt (t : ℝ) (1 / 2) with h | h
  · rw [stack_path_of_le _ c i h (s := ⟨2 * t, by linarith [t.2.1], by linarith⟩) rfl]
    obtain ⟨-, he⟩ | ⟨h1, -⟩ | ⟨-, h2, -⟩ := c.extendedPoint_cases i (2 * t - 1)
    · rw [he]
      refine Prod.ext rfl ?_
      show ((2 * t - 1 : ℝ) - -1) / (1 - -1) = (2 * t) / 2
      ring
    · linarith
    · linarith [h2.1]
  · rw [stack_path_of_lt _ c i h (s := ⟨2 * t - 1, by linarith, by linarith [t.2.2]⟩) rfl,
      extendedPoint, projIcc_of_mem _ (⟨by linarith, by linarith [t.2.2]⟩ :
        (2 * t - 1 : ℝ) ∈ Icc (0 : ℝ) 1), min_eq_right (by linarith),
      max_eq_right (by linarith [t.2.2])]
    refine Prod.ext rfl ?_
    simp [upper]
    ring

end Config

end LinkHomotopy
