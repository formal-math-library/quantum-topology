import Canon.Lemmas.FloerTheory.AbsoluteGrading.Drawing.LineLassos
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.LineLayout

/-!
# The lassos of a layout

In a layout on a line the discs can be widened a little and stay apart.  In the plane less the
widened discs each disc has a lasso from above, the span of the points where its rim meets the
line; the lassos of the left sides multiply to the spans from the first of them, those of the
right sides to the spans to the first of them, and all of them to the span of the whole layout,
which is a circle round the far distance.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.gap`: the widening.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.lasso`: the lasso of a disc.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.spanA_succ`, `spanB_succ`: the
  products.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.outerSpan_eq`: the whole layout.
  -/

noncomputable section

open Set FloerAnalysis HeegaardFloer.CurveFamily

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

open LinePlane

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ} {z : S}
  {D : Set S} {a b : Fin n → Circle → S} {stem : Fin n → ℝ → S} {β : Fin n → ℝ}
  (L : LineLayout z D a b stem β)

/-- The discs can be widened. -/
theorem exists_gap : ∃ ε > 0, ε ≤ 1 ∧ ∀ p q, p ≠ q →
    L.radius p + L.radius q + 2 * ε < ‖L.centre p - L.centre q‖ := by
  classical
  obtain ⟨ε, hε, hle⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x : {x : Fin (n * 2) × Fin (n * 2) // x.1 ≠ x.2},
      2 * ε < ‖L.centre x.1.1 - L.centre x.1.2‖ - (L.radius x.1.1 + L.radius x.1.2) := by
    have h : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x : {x : Fin (n * 2) × Fin (n * 2) // x.1 ≠ x.2},
        2 * ε < ‖L.centre x.1.1 - L.centre x.1.2‖ - (L.radius x.1.1 + L.radius x.1.2) :=
      Filter.eventually_all.2 fun x => (continuous_const.mul continuous_id).continuousAt.eventually
        (eventually_lt_nhds (by simpa using L.separated x.2))
    obtain ⟨ε, h, hε⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨ε, hε, h⟩
  refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun p q hpq => ?_⟩
  linarith [hle ⟨(p, q), hpq⟩, min_le_left ε 1]

/-- The widening of the discs. -/
def gap : ℝ := L.exists_gap.choose

theorem gap_pos : 0 < L.gap := L.exists_gap.choose_spec.1

theorem gap_le_one : L.gap ≤ 1 := L.exists_gap.choose_spec.2.1

theorem separated_gap {p q : Fin (n * 2)} (h : p ≠ q) :
    L.radius p + L.radius q + 2 * L.gap < ‖L.centre p - L.centre q‖ :=
  L.exists_gap.choose_spec.2.2 p q h

/-- The radius of a widened disc. -/
def wide (q : Fin (n * 2)) : ℝ := L.radius q + L.gap

/-- The plane less the widened discs. -/
@[reducible] def widePlane : Set ℂ := holedPlane L.centre L.wide

/-- Two widened discs lie apart on the line, in the order of their centres. -/
theorem wide_lt {p q : Fin (n * 2)} (h : (L.centre p).re < (L.centre q).re) :
    (L.centre p).re + L.wide p < (L.centre q).re - L.wide q := by
  have hs := L.separated_gap (fun e : p = q => h.ne (by rw [e]))
  have hn : ‖L.centre p - L.centre q‖ = (L.centre q).re - (L.centre p).re := by
    rw [← sub_pos] at h
    rw [norm_sub_rev, show L.centre q - L.centre p = (((L.centre q).re - (L.centre p).re : ℝ) : ℂ)
      from Complex.ext (by simp) (by simp [L.centre_im]), Complex.norm_real,
      Real.norm_of_nonneg h.le]
  rw [hn] at hs
  unfold wide
  linarith

/-- A real point off the widened discs. -/
theorem mem_widePlane {x : ℝ}
    (h : ∀ q, (L.centre q).re + L.wide q ≤ x ∨ x ≤ (L.centre q).re - L.wide q) :
    (x : ℂ) ∈ L.widePlane := fun q => by
  rw [show (x : ℂ) - L.centre q = ((x - (L.centre q).re : ℝ) : ℂ) from
    Complex.ext (by simp) (by simp [L.centre_im]), Complex.norm_real, Real.norm_eq_abs, le_abs]
  rcases h q with h | h
  · exact .inl (le_sub_iff_add_le'.2 h)
  · exact .inr (le_neg.2 (sub_le_iff_le_add'.2 h))

/-- Discs with one centre on the line are one disc. -/
theorem eq_of_re_eq {p q : Fin (n * 2)} (h : (L.centre p).re = (L.centre q).re) : p = q := by
  by_contra hne
  have hs := L.separated_gap hne
  rw [show L.centre p = L.centre q from Complex.ext h (by simp [L.centre_im]), sub_self,
    norm_zero] at hs
  linarith [L.radius_pos q, L.radius_pos p, L.gap_pos]

theorem wide_pos (q : Fin (n * 2)) : 0 < L.wide q := add_pos (L.radius_pos q) L.gap_pos

/-- The left point of a widened rim is off the other discs. -/
theorem left_clear (p q : Fin (n * 2)) :
    (L.centre q).re + L.wide q ≤ (L.centre p).re - L.wide p ∨
      (L.centre p).re - L.wide p ≤ (L.centre q).re - L.wide q := by
  rcases lt_trichotomy (L.centre q).re (L.centre p).re with h | h | h
  · exact .inl (L.wide_lt h).le
  · obtain rfl := L.eq_of_re_eq h
    exact .inr le_rfl
  · exact .inr (by linarith [L.wide_lt h, L.wide_pos p, L.wide_pos q])

/-- The right point of a widened rim is off the other discs. -/
theorem right_clear (p q : Fin (n * 2)) :
    (L.centre q).re + L.wide q ≤ (L.centre p).re + L.wide p ∨
      (L.centre p).re + L.wide p ≤ (L.centre q).re - L.wide q := by
  rcases lt_trichotomy (L.centre q).re (L.centre p).re with h | h | h
  · exact .inl (by linarith [L.wide_lt h, L.wide_pos p])
  · obtain rfl := L.eq_of_re_eq h
    exact .inl le_rfl
  · exact .inr (L.wide_lt h).le

/-- The left point of a widened rim. -/
def left (q : Fin (n * 2)) : Axis L.centre L.wide :=
  ⟨⟨((L.centre q).re - L.wide q : ℝ), L.mem_widePlane (L.left_clear q)⟩,
    Complex.ofReal_im _⟩

/-- The right point of a widened rim. -/
def right (q : Fin (n * 2)) : Axis L.centre L.wide :=
  ⟨⟨((L.centre q).re + L.wide q : ℝ), L.mem_widePlane (L.right_clear q)⟩,
    Complex.ofReal_im _⟩

/-- The far radius. -/
def outer : ℝ := L.far + 1

theorem wide_add_lt_outer (q : Fin (n * 2)) : ‖L.centre q‖ + L.wide q < L.outer := by
  unfold wide outer
  linarith [L.lt_far q, L.gap_le_one]

/-- The far points of the line. -/
theorem mem_widePlane_of_outer_le {w : ℂ} (hw : L.outer ≤ ‖w‖) : w ∈ L.widePlane := fun q => by
  linarith [norm_sub_norm_le w (L.centre q), L.wide_add_lt_outer q]

theorem outer_pos [NeZero n] : 0 < L.outer := by
  linarith [L.wide_add_lt_outer (sideA 0), L.wide_pos (sideA 0), norm_nonneg (L.centre (sideA 0))]

/-- The leftmost point of the far circle. -/
def farLeft : Axis L.centre L.wide :=
  ⟨⟨(-L.outer : ℝ), L.mem_widePlane_of_outer_le (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg]; exact le_abs_self _)⟩,
    Complex.ofReal_im _⟩

/-- The rightmost point of the far circle. -/
def farRight : Axis L.centre L.wide :=
  ⟨⟨(L.outer : ℝ), L.mem_widePlane_of_outer_le (by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _)⟩,
    Complex.ofReal_im _⟩

/-- The base point, above the line on the far circle. -/
def summit [NeZero n] : halfPlane L.centre L.wide 1 :=
  ⟨⟨(L.outer : ℂ) * Complex.I, L.mem_widePlane_of_outer_le (by simp [abs_of_pos L.outer_pos])⟩, by
    show 0 ≤ 1 * ((L.outer : ℂ) * Complex.I).im
    simp [L.outer_pos.le]⟩

variable [NeZero n]

/-- The group in which the lassos lie. -/
@[reducible] def Lassos : Type :=
  FundamentalGroup ↥L.widePlane (L.summit : ↥L.widePlane)

/-- The span of two points of the line. -/
@[reducible] def spanOf (u v : Axis L.centre L.wide) : L.Lassos := span L.centre_im L.summit u v

/-- Spans of the layout compose. -/
theorem spanOf_mul (u v x : Axis L.centre L.wide) :
    L.spanOf v x * L.spanOf u v = L.spanOf u x :=
  span_mul_span L.centre_im L.summit u v x

/-- **The lasso** of a disc. -/
def lasso (q : Fin (n * 2)) : L.Lassos := L.spanOf (L.left q) (L.right q)

/-- The span from the first left side to the left side of `i`. -/
def spanA (i : Fin n) : L.Lassos := L.spanOf (L.left (sideA 0)) (L.right (sideA i))

/-- The span from the right side of `i` to the first right side. -/
def spanB (i : Fin n) : L.Lassos := L.spanOf (L.left (sideB i)) (L.right (sideB 0))

theorem spanA_zero : L.spanA 0 = L.lasso (sideA 0) := rfl

theorem spanB_zero : L.spanB 0 = L.lasso (sideB 0) := rfl

/-- Points of a gap between discs span nothing. -/
theorem spanOf_eq_one {u v : Axis L.centre L.wide} (huv : (u.1 : ℂ).re ≤ (v.1 : ℂ).re)
    (h : ∀ q, (L.centre q).re + L.wide q ≤ (u.1 : ℂ).re ∨
      (v.1 : ℂ).re ≤ (L.centre q).re - L.wide q) : L.spanOf u v = 1 := by
  refine span_eq_one_of_segment _ _ fun w ⟨c, d, hc, hd, hcd, e⟩ => ?_
  obtain rfl : w = ((c * (u.1 : ℂ).re + d * (v.1 : ℂ).re : ℝ) : ℂ) := by
    rw [← e]
    exact Complex.ext (by simp) (by simp [u.2, v.2])
  refine L.mem_widePlane fun q => (h q).imp (fun h' => h'.trans ?_) fun h' => le_trans ?_ h'
  · linear_combination mul_le_mul_of_nonneg_left huv hc + (v.1 : ℂ).re * hcd
  · linear_combination mul_le_mul_of_nonneg_left huv hd - (u.1 : ℂ).re * hcd

omit [NeZero n] in
/-- The left sides lie in the order of the circles. -/
theorem re_sideA_lt {i j : Fin n} (h : i < j) :
    (L.centre (sideA i)).re < (L.centre (sideA j)).re := by
  linarith [L.centre_sideA_lt i j h, L.radius_pos (sideA i), L.radius_pos (sideA j)]

omit [NeZero n] in
/-- The right sides lie in the opposite order. -/
theorem re_sideB_lt {i j : Fin n} (h : i < j) :
    (L.centre (sideB j)).re < (L.centre (sideB i)).re := by
  linarith [L.centre_sideB_lt i j h, L.radius_pos (sideB i), L.radius_pos (sideB j)]

omit [NeZero n] in
/-- The left sides lie left of the right sides. -/
theorem re_sideA_lt_sideB (i j : Fin n) :
    (L.centre (sideA i)).re < (L.centre (sideB j)).re := by
  linarith [L.centre_sideA_lt_sideB i j, L.radius_pos (sideA i), L.radius_pos (sideB j)]

/-- **The spans of the left sides grow by lassos.** -/
theorem spanA_succ {i j : Fin n} (h : j.val = i.val + 1) :
    L.lasso (sideA j) * L.spanA i = L.spanA j := by
  have hij : i < j := Fin.lt_def.2 (by omega)
  have hgap : L.spanOf (L.right (sideA i)) (L.left (sideA j)) = 1 := by
    refine L.spanOf_eq_one ?_ fun q => ?_
    · simp [left, right, (L.wide_lt (L.re_sideA_lt hij)).le]
    simp only [left, right, Complex.ofReal_re]
    obtain ⟨k, rfl | rfl⟩ := exists_eq_sideA_or_sideB q
    · rcases lt_trichotomy k i with hk | rfl | hk
      · exact .inl (by linarith [L.wide_lt (L.re_sideA_lt hk), L.wide_pos (sideA i)])
      · exact .inl le_rfl
      · rcases (show j ≤ k from Fin.le_def.2 (by rw [Fin.lt_def] at hk; omega)).lt_or_eq
          with hk' | rfl
        · exact .inr (by linarith [L.wide_lt (L.re_sideA_lt hk'), L.wide_pos (sideA j)])
        · exact .inr le_rfl
    · exact .inr (by linarith [L.wide_lt (L.re_sideA_lt_sideB j k), L.wide_pos (sideA j)])
  rw [spanA, spanA, lasso]
  rw [← L.spanOf_mul (L.left (sideA 0)) (L.left (sideA j)) (L.right (sideA j)),
    ← L.spanOf_mul (L.left (sideA 0)) (L.right (sideA i)) (L.left (sideA j)), hgap, one_mul]

/-- **The spans of the right sides grow by lassos.** -/
theorem spanB_succ {i j : Fin n} (h : j.val = i.val + 1) :
    L.spanB i * L.lasso (sideB j) = L.spanB j := by
  have hij : i < j := Fin.lt_def.2 (by omega)
  have hgap : L.spanOf (L.right (sideB j)) (L.left (sideB i)) = 1 := by
    refine L.spanOf_eq_one ?_ fun q => ?_
    · simp [left, right, (L.wide_lt (L.re_sideB_lt hij)).le]
    simp only [left, right, Complex.ofReal_re]
    obtain ⟨k, rfl | rfl⟩ := exists_eq_sideA_or_sideB q
    · exact .inl (by linarith [L.wide_lt (L.re_sideA_lt_sideB k j), L.wide_pos (sideB j)])
    · rcases lt_trichotomy k i with hk | rfl | hk
      · exact .inr (by linarith [L.wide_lt (L.re_sideB_lt hk), L.wide_pos (sideB i)])
      · exact .inr le_rfl
      · rcases (show j ≤ k from Fin.le_def.2 (by rw [Fin.lt_def] at hk; omega)).lt_or_eq
          with hk' | rfl
        · exact .inl (by linarith [L.wide_lt (L.re_sideB_lt hk'), L.wide_pos (sideB j)])
        · exact .inl le_rfl
  rw [spanB, spanB, lasso]
  rw [← L.spanOf_mul (L.left (sideB j)) (L.left (sideB i)) (L.right (sideB 0)),
    ← L.spanOf_mul (L.left (sideB j)) (L.right (sideB j)) (L.left (sideB i)), hgap, one_mul]

/-- The span of the far circle. -/
def outerSpan : L.Lassos := L.spanOf L.farLeft L.farRight

/-- **The far circle goes round all the sides.** -/
theorem outerSpan_eq {t : Fin n} (ht : ∀ i, i ≤ t) :
    L.outerSpan = L.spanB t * L.spanA t := by
  have hre : ∀ q, |(L.centre q).re| + L.wide q < L.outer := fun q => by
    linarith [Complex.abs_re_le_norm (L.centre q), L.wide_add_lt_outer q]
  have hz : ∀ k : Fin n, 0 ≤ k := fun k => Fin.le_def.2 (Nat.zero_le _)
  have h₁ : L.spanOf L.farLeft (L.left (sideA 0)) = 1 := by
    refine L.spanOf_eq_one ?_ fun q => .inr ?_ <;>
      simp only [farLeft, left, Complex.ofReal_re]
    · linarith [hre (sideA 0), neg_abs_le (L.centre (sideA 0)).re]
    · obtain ⟨k, rfl | rfl⟩ := exists_eq_sideA_or_sideB q
      · rcases (hz k).lt_or_eq with h | rfl
        exacts [by linarith [L.wide_lt (L.re_sideA_lt h), L.wide_pos (sideA 0)], le_rfl]
      · linarith [L.wide_lt (L.re_sideA_lt_sideB 0 k), L.wide_pos (sideA 0)]
  have h₂ : L.spanOf (L.right (sideA t)) (L.left (sideB t)) = 1 := by
    refine L.spanOf_eq_one ?_ fun q => ?_
    · simp [left, right, (L.wide_lt (L.re_sideA_lt_sideB t t)).le]
    simp only [left, right, Complex.ofReal_re]
    obtain ⟨k, rfl | rfl⟩ := exists_eq_sideA_or_sideB q <;> rcases (ht k).lt_or_eq with h | rfl
    · exact .inl (by linarith [L.wide_lt (L.re_sideA_lt h), L.wide_pos (sideA t)])
    · exact .inl le_rfl
    · exact .inr (by linarith [L.wide_lt (L.re_sideB_lt h), L.wide_pos (sideB t)])
    · exact .inr le_rfl
  have h₃ : L.spanOf (L.right (sideB 0)) L.farRight = 1 := by
    refine L.spanOf_eq_one ?_ fun q => .inl ?_ <;>
      simp only [farRight, right, Complex.ofReal_re]
    · linarith [hre (sideB 0), le_abs_self (L.centre (sideB 0)).re]
    · obtain ⟨k, rfl | rfl⟩ := exists_eq_sideA_or_sideB q
      · linarith [L.wide_lt (L.re_sideA_lt_sideB k 0), L.wide_pos (sideB 0)]
      · rcases (hz k).lt_or_eq with h | rfl
        exacts [by linarith [L.wide_lt (L.re_sideB_lt h), L.wide_pos (sideB 0)], le_rfl]
  rw [outerSpan, spanA, spanB]
  rw [← L.spanOf_mul L.farLeft (L.right (sideB 0)) L.farRight, h₃, one_mul,
    ← L.spanOf_mul L.farLeft (L.left (sideA 0)) (L.right (sideB 0)), h₁, mul_one,
    ← L.spanOf_mul (L.left (sideA 0)) (L.left (sideB t)) (L.right (sideB 0)),
    ← L.spanOf_mul (L.left (sideA 0)) (L.right (sideA t)) (L.left (sideB t)), h₂, one_mul]

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout
