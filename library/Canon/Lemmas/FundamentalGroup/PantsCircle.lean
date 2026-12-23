/-
The product of a pair of pants with the circle: its boundary and its peripheral structure.
-/
import Canon.FundamentalGroup.Peripheral
import Canon.Lemmas.FundamentalGroup.CircleIndex
import Canon.Lemmas.FundamentalGroup.Peripheral
import Canon.Lemmas.Manifold3.SolidTorusChart
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.SubtypeChart

/-!
# The product of a pair of pants with the circle

The *pair of pants* `P` is the closed disc of radius `3` in the plane with the open discs of
radius `1/2` about `1` and `-1` removed.  The product `P × S¹` is a compact 3-manifold whose
boundary consists of three tori, over the outer circle and over the two inner circles of `P`.

The directions `z ↦ (z - 1)/|z - 1|` and `z ↦ (z + 1)/|z + 1|` are maps of `P × S¹` to the circle.
On the torus over the circle about `1` the first has winding number `1` along the circle and the
second is trivial on the fundamental group; on the torus over the circle about `-1` it is the
other way round; on the outer torus both have winding number `1` along the circle.  As winding
numbers are not changed by conjugation, the three boundary tori determine three different
conjugacy classes of subgroups: the peripheral structure of `P × S¹` has exactly three elements.

## Main results

* `PantsCircle.mem_boundary_iff`: the boundary of `P × S¹`.
* `PantsCircle.ncard_peripheralStructure`: the peripheral structure of `P × S¹` has three
  elements.
-/

open Topology unitInterval Metric Set

namespace TopManifold

variable {n : ℕ} [NeZero n] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A partial homeomorphism preserves and reflects the boundary points of its source. -/
theorem mem_boundary_iff_apply_mem_boundary (e : OpenPartialHomeomorph X Y) {x : X}
    (hx : x ∈ e.source) : x ∈ boundary n X ↔ e x ∈ boundary n Y := by
  constructor
  · rintro ⟨Φ, hΦ, h0⟩
    refine ⟨e.symm.trans Φ, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      refine ⟨e.map_source hx, ?_⟩
      rw [mem_preimage, e.left_inv hx]
      exact hΦ
    · change (Φ (e.symm (e x))).1 0 = 0
      rw [e.left_inv hx]
      exact h0
  · rintro ⟨Ψ, hΨ, h0⟩
    exact ⟨e.trans Ψ, ⟨hx, hΨ⟩, h0⟩

end TopManifold

namespace PantsCircle

/-- The pair of pants: the closed disc of radius `3` with the open discs of radius `1/2` about
`1` and `-1` removed. -/
abbrev Pants : Type := {z : ℂ // ‖z‖ ≤ 3 ∧ 1 / 2 ≤ ‖z - 1‖ ∧ 1 / 2 ≤ ‖z + 1‖}

/-- A point of the pair of pants is different from the centres of the two holes. -/
theorem coe_sub_ne_zero (z : Pants) {c : ℂ} (hc : c = 1 ∨ c = -1) : (z : ℂ) - c ≠ 0 := by
  intro h
  rcases hc with rfl | rfl
  · have := z.2.2.1
    rw [h, norm_zero] at this
    norm_num at this
  · have := z.2.2.2
    rw [sub_neg_eq_add] at h
    rw [h, norm_zero] at this
    norm_num at this

/-- The distance of a point of the pair of pants from the centre of a hole is at least `1/2`. -/
theorem half_le_norm_sub (z : Pants) {c : ℂ} (hc : c = 1 ∨ c = -1) : 1 / 2 ≤ ‖(z : ℂ) - c‖ := by
  rcases hc with rfl | rfl
  · exact z.2.2.1
  · rw [sub_neg_eq_add]
    exact z.2.2.2

/-- The chart of the pair of pants away from the holes: the division by `3`, into the closed unit
disc. -/
noncomputable def flatChart (a₀ : Pants) : OpenPartialHomeomorph Pants (closedBall (0 : ℂ) 1) :=
  TopManifold.subtypeChart (p := fun z : ℂ => ‖z‖ ≤ 3 ∧ 1 / 2 ≤ ‖z - 1‖ ∧ 1 / 2 ≤ ‖z + 1‖)
    (q := fun y : ℂ => y ∈ closedBall (0 : ℂ) 1) (fun z => z / 3) (fun y => 3 * y)
    {z | 1 / 2 < ‖z - 1‖ ∧ 1 / 2 < ‖z + 1‖} {y | 1 / 2 < ‖3 * y - 1‖ ∧ 1 / 2 < ‖3 * y + 1‖}
    a₀ ⟨0, by simp⟩
    (IsOpen.and (isOpen_lt continuous_const (by fun_prop : Continuous fun z : ℂ => ‖z - 1‖))
      (isOpen_lt continuous_const (by fun_prop : Continuous fun z : ℂ => ‖z + 1‖)))
    (IsOpen.and (isOpen_lt continuous_const (by fun_prop : Continuous fun y : ℂ => ‖3 * y - 1‖))
      (isOpen_lt continuous_const (by fun_prop : Continuous fun y : ℂ => ‖3 * y + 1‖)))
    (fun z hz hU => by
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_div]
        have : ‖(3 : ℂ)‖ = 3 := by simp
        rw [this]
        linarith [hz.1]
      · have : 3 * (z / 3) = z := by ring
        simpa only [mem_ofPred_eq, this] using hU)
    (fun y hy hV => by
      refine ⟨⟨?_, hV.1.le, hV.2.le⟩, hV⟩
      rw [norm_mul]
      have : ‖(3 : ℂ)‖ = 3 := by simp
      rw [this]
      have := mem_closedBall_zero_iff.1 hy
      linarith)
    (fun z _ _ => by ring) (fun y _ _ => by ring)
    (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))

/-- The chart of the pair of pants near the hole about `c`: the inversion `z ↦ 1/(2(z - c))`, into
the closed unit disc. -/
noncomputable def holeChart {c : ℂ} (hc : c = 1 ∨ c = -1) (a₀ : Pants) :
    OpenPartialHomeomorph Pants (closedBall (0 : ℂ) 1) :=
  TopManifold.subtypeChart (p := fun z : ℂ => ‖z‖ ≤ 3 ∧ 1 / 2 ≤ ‖z - 1‖ ∧ 1 / 2 ≤ ‖z + 1‖)
    (q := fun y : ℂ => y ∈ closedBall (0 : ℂ) 1) (fun z => (2 * (z - c))⁻¹)
    (fun y => c + (2 * y)⁻¹) {z | ‖z - c‖ < 1} {y | 1 / 2 < ‖y‖} a₀ ⟨0, by simp⟩
    (isOpen_lt (by fun_prop : Continuous fun z : ℂ => ‖z - c‖) continuous_const)
    (isOpen_lt continuous_const (by fun_prop : Continuous fun y : ℂ => ‖y‖))
    (fun z hz hU => by
      have h1 : 1 / 2 ≤ ‖z - c‖ := half_le_norm_sub ⟨z, hz⟩ hc
      have h2 : ‖z - c‖ < 1 := hU
      have h3 : ‖(2 * (z - c))⁻¹‖ = (2 * ‖z - c‖)⁻¹ := by
        rw [norm_inv, norm_mul]
        simp
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall_zero_iff, h3]
        exact inv_le_one_of_one_le₀ (by linarith)
      · show 1 / 2 < ‖(2 * (z - c))⁻¹‖
        rw [h3, one_div]
        exact inv_strictAnti₀ (by linarith) (by linarith))
    (fun y hy hV => by
      have h1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 hy
      have h2 : 1 / 2 < ‖y‖ := hV
      have h3 : ‖(2 * y)⁻¹‖ = (2 * ‖y‖)⁻¹ := by
        rw [norm_inv, norm_mul]
        simp
      have h4 : 1 / 2 ≤ (2 * ‖y‖)⁻¹ := by
        rw [one_div]
        exact inv_anti₀ (by linarith) (by linarith)
      have h5 : (2 * ‖y‖)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have hcn : ‖c‖ = 1 := by rcases hc with rfl | rfl <;> simp
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · calc ‖c + (2 * y)⁻¹‖ ≤ ‖c‖ + ‖(2 * y)⁻¹‖ := norm_add_le _ _
          _ ≤ 3 := by rw [hcn, h3]; linarith
      · rcases hc with rfl | rfl
        · have : (1 : ℂ) + (2 * y)⁻¹ - 1 = (2 * y)⁻¹ := by ring
          rw [this, h3]
          exact h4
        · have : (-1 : ℂ) + (2 * y)⁻¹ - 1 = (2 * y)⁻¹ - 2 := by ring
          rw [this]
          have h6 := norm_sub_norm_le (2 : ℂ) ((2 : ℂ) - (2 * y)⁻¹)
          have h7 : (2 : ℂ) - (2 - (2 * y)⁻¹) = (2 * y)⁻¹ := by ring
          have h8 : ‖(2 * y)⁻¹ - 2‖ = ‖(2 : ℂ) - (2 * y)⁻¹‖ := norm_sub_rev _ _
          have h9 : ‖(2 : ℂ)‖ = 2 := by simp
          rw [h7, h3, h9] at h6
          rw [h8]
          linarith
      · rcases hc with rfl | rfl
        · have : (1 : ℂ) + (2 * y)⁻¹ + 1 = (2 * y)⁻¹ + 2 := by ring
          rw [this]
          have h6 := norm_sub_norm_le (2 : ℂ) ((2 : ℂ) + (2 * y)⁻¹)
          have h7 : (2 : ℂ) - (2 + (2 * y)⁻¹) = -(2 * y)⁻¹ := by ring
          have h8 : (2 * y)⁻¹ + 2 = (2 : ℂ) + (2 * y)⁻¹ := add_comm _ _
          have h9 : ‖(2 : ℂ)‖ = 2 := by simp
          rw [h7, norm_neg, h3, h9] at h6
          rw [h8]
          linarith
        · have : (-1 : ℂ) + (2 * y)⁻¹ + 1 = (2 * y)⁻¹ := by ring
          rw [this, h3]
          exact h4
      · show ‖c + (2 * y)⁻¹ - c‖ < 1
        rw [add_sub_cancel_left, h3]
        exact h5)
    (fun z hz _ => by
      have h := coe_sub_ne_zero ⟨z, hz⟩ hc
      have h' : (z : ℂ) - c ≠ 0 := h
      field_simp
      ring)
    (fun y _ hV => by
      have h2 : 1 / 2 < ‖y‖ := hV
      have hy : y ≠ 0 := by
        intro h
        rw [h, norm_zero] at h2
        norm_num at h2
      rw [add_sub_cancel_left]
      field_simp)
    (by
      refine ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) ?_
      rintro z ⟨hz, -⟩
      exact mul_ne_zero two_ne_zero (coe_sub_ne_zero ⟨z, hz⟩ hc))
    (by
      refine continuousOn_const.add (ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) ?_)
      rintro y ⟨-, hV⟩
      have h2 : 1 / 2 < ‖y‖ := hV
      refine mul_ne_zero two_ne_zero ?_
      intro h
      rw [h, norm_zero] at h2
      norm_num at h2)

/-- Every point of the pair of pants has a chart into the closed unit disc that sends it to the
unit circle exactly when it lies on one of the three bounding circles. -/
theorem exists_chart_closedBall (z : Pants) :
    ∃ e : OpenPartialHomeomorph Pants (closedBall (0 : ℂ) 1), z ∈ e.source ∧
      (‖((e z : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 ↔
        ‖(z : ℂ)‖ = 3 ∨ ‖(z : ℂ) - 1‖ = 1 / 2 ∨ ‖(z : ℂ) + 1‖ = 1 / 2) := by
  by_cases h1 : ‖(z : ℂ) - 1‖ = 1 / 2
  · have hz : (z : ℂ) ∈ {w : ℂ | ‖w - 1‖ < 1} := by
      show ‖(z : ℂ) - 1‖ < 1
      rw [h1]
      norm_num
    refine ⟨holeChart (Or.inl rfl) z, hz, ?_⟩
    have happ : ((holeChart (c := 1) (Or.inl rfl) z z : closedBall (0 : ℂ) 1) : ℂ) =
        (2 * ((z : ℂ) - 1))⁻¹ := TopManifold.subtypeChart_apply hz
    rw [happ, norm_inv, norm_mul, h1]
    simp
  by_cases h2 : ‖(z : ℂ) + 1‖ = 1 / 2
  · have hz : (z : ℂ) ∈ {w : ℂ | ‖w - (-1)‖ < 1} := by
      show ‖(z : ℂ) - (-1)‖ < 1
      rw [sub_neg_eq_add, h2]
      norm_num
    refine ⟨holeChart (Or.inr rfl) z, hz, ?_⟩
    have happ : ((holeChart (c := -1) (Or.inr rfl) z z : closedBall (0 : ℂ) 1) : ℂ) =
        (2 * ((z : ℂ) - (-1)))⁻¹ := TopManifold.subtypeChart_apply hz
    rw [happ, norm_inv, norm_mul, sub_neg_eq_add, h2]
    simp
  · have hz : (z : ℂ) ∈ {w : ℂ | 1 / 2 < ‖w - 1‖ ∧ 1 / 2 < ‖w + 1‖} :=
      ⟨lt_of_le_of_ne z.2.2.1 (Ne.symm h1), lt_of_le_of_ne z.2.2.2 (Ne.symm h2)⟩
    refine ⟨flatChart z, hz, ?_⟩
    have happ : ((flatChart z z : closedBall (0 : ℂ) 1) : ℂ) = (z : ℂ) / 3 :=
      TopManifold.subtypeChart_apply hz
    rw [happ, norm_div]
    have h3 : ‖(3 : ℂ)‖ = 3 := by simp
    rw [h3]
    simp only [h1, h2, or_false]
    constructor
    · intro h
      field_simp at h
      linarith
    · intro h
      rw [h]
      norm_num

/-- Every point of the pair of pants has a chart into the closed half-plane. -/
theorem exists_chart_pants (z : Pants) :
    ∃ ψ : OpenPartialHomeomorph Pants (EuclideanHalfSpace 2), z ∈ ψ.source := by
  obtain ⟨e, hz, -⟩ := exists_chart_closedBall z
  obtain ⟨Φ, hΦ⟩ := Manifold3.exists_complexClosedBall_chart (e z)
  exact ⟨e.trans Φ, ⟨hz, hΦ⟩⟩

/-- The boundary of the pair of pants consists of its three bounding circles. -/
theorem mem_boundary_pants_iff (z : Pants) :
    z ∈ TopManifold.boundary 2 Pants ↔
      ‖(z : ℂ)‖ = 3 ∨ ‖(z : ℂ) - 1‖ = 1 / 2 ∨ ‖(z : ℂ) + 1‖ = 1 / 2 := by
  obtain ⟨e, hz, he⟩ := exists_chart_closedBall z
  rw [TopManifold.mem_boundary_iff_apply_mem_boundary e hz,
    TopManifold.boundary_complexClosedBall]
  exact he

/-- **The boundary of the product of the pair of pants with the circle** consists of the three
tori over the bounding circles of the pair of pants. -/
theorem mem_boundary_iff (p : Pants × Circle) :
    p ∈ TopManifold.boundary 3 (Pants × Circle) ↔
      ‖(p.1 : ℂ)‖ = 3 ∨ ‖(p.1 : ℂ) - 1‖ = 1 / 2 ∨ ‖(p.1 : ℂ) + 1‖ = 1 / 2 := by
  obtain ⟨z, u⟩ := p
  have h := TopManifold.mem_boundary_prod_iff (k := 2) (m := 1) (y := z) (x := u)
    (exists_chart_pants z) (TopManifold.exists_chart_circle u)
  change (z, u) ∈ TopManifold.boundary 3 (Pants × Circle) ↔ _ at h
  rw [h]
  exact mem_boundary_pants_iff z

/-- The pair of pants is compact. -/
theorem compactSpace_pants : CompactSpace Pants := by
  refine isCompact_iff_compactSpace.1 ((isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset ?_ ?_)
  · exact (isClosed_le (by fun_prop) continuous_const).and
      ((isClosed_le continuous_const (by fun_prop : Continuous fun z : ℂ => ‖z - 1‖)).and
        (isClosed_le continuous_const (by fun_prop : Continuous fun z : ℂ => ‖z + 1‖)))
  · intro z hz
    exact mem_closedBall_zero_iff.2 hz.1

/-! ### Path connectedness -/

/-- A bound for the norm of a complex number from above, in terms of its real and imaginary
parts. -/
theorem norm_le_iff_sq {w : ℂ} {a : ℝ} (ha : 0 ≤ a) : ‖w‖ ≤ a ↔ w.re ^ 2 + w.im ^ 2 ≤ a ^ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg w) ha, Complex.sq_norm, Complex.normSq_apply]
  constructor <;> intro h <;> nlinarith

/-- A bound for the norm of a complex number from below, in terms of its real and imaginary
parts. -/
theorem le_norm_iff_sq {w : ℂ} {a : ℝ} (ha : 0 ≤ a) : a ≤ ‖w‖ ↔ a ^ 2 ≤ w.re ^ 2 + w.im ^ 2 := by
  rw [← sq_le_sq₀ ha (norm_nonneg w), Complex.sq_norm, Complex.normSq_apply]
  constructor <;> intro h <;> nlinarith

/-- Membership of the pair of pants in terms of real and imaginary parts. -/
theorem mem_pants_iff (w : ℂ) :
    (‖w‖ ≤ 3 ∧ 1 / 2 ≤ ‖w - 1‖ ∧ 1 / 2 ≤ ‖w + 1‖) ↔
      w.re ^ 2 + w.im ^ 2 ≤ 9 ∧ 1 / 4 ≤ (w.re - 1) ^ 2 + w.im ^ 2 ∧
        1 / 4 ≤ (w.re + 1) ^ 2 + w.im ^ 2 := by
  rw [norm_le_iff_sq (by norm_num : (0 : ℝ) ≤ 3), le_norm_iff_sq (by norm_num : (0 : ℝ) ≤ 1 / 2),
    le_norm_iff_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, sub_zero, add_zero]
  norm_num

/-- Two points of the pair of pants on a vertical line are joined by the vertical segment, if the
second lies farther from the real axis on the same side. -/
theorem joined_of_re_eq {z w : Pants} (hre : (w : ℂ).re = (z : ℂ).re)
    (him : (0 ≤ (z : ℂ).im ∧ (z : ℂ).im ≤ (w : ℂ).im) ∨
      ((w : ℂ).im ≤ (z : ℂ).im ∧ (z : ℂ).im ≤ 0)) : Joined z w := by
  have hz := (mem_pants_iff z).1 z.2
  have hw := (mem_pants_iff w).1 w.2
  have key : ∀ s : I, (‖(⟨(z : ℂ).re, (1 - (s : ℝ)) * (z : ℂ).im + s * (w : ℂ).im⟩ : ℂ)‖ ≤ 3 ∧
      1 / 2 ≤ ‖(⟨(z : ℂ).re, (1 - (s : ℝ)) * (z : ℂ).im + s * (w : ℂ).im⟩ : ℂ) - 1‖ ∧
      1 / 2 ≤ ‖(⟨(z : ℂ).re, (1 - (s : ℝ)) * (z : ℂ).im + s * (w : ℂ).im⟩ : ℂ) + 1‖) := by
    intro s
    rw [mem_pants_iff]
    have h0 := s.2.1
    have h1 := s.2.2
    rw [hre] at hw
    set y := (z : ℂ).im
    set y₁ := (w : ℂ).im
    set x := (z : ℂ).re
    show x ^ 2 + ((1 - (s : ℝ)) * y + s * y₁) ^ 2 ≤ 9 ∧
      1 / 4 ≤ (x - 1) ^ 2 + ((1 - (s : ℝ)) * y + s * y₁) ^ 2 ∧
      1 / 4 ≤ (x + 1) ^ 2 + ((1 - (s : ℝ)) * y + s * y₁) ^ 2
    have hlow : y ^ 2 ≤ ((1 - (s : ℝ)) * y + s * y₁) ^ 2 := by
      rcases him with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have : y ≤ (1 - (s : ℝ)) * y + s * y₁ := by nlinarith
        nlinarith
      · have : (1 - (s : ℝ)) * y + s * y₁ ≤ y := by nlinarith
        nlinarith
    have hhigh : ((1 - (s : ℝ)) * y + s * y₁) ^ 2 ≤ y₁ ^ 2 := by
      rcases him with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have h2 : (1 - (s : ℝ)) * y + s * y₁ ≤ y₁ := by nlinarith
        have h3 : 0 ≤ (1 - (s : ℝ)) * y + s * y₁ := by nlinarith
        nlinarith
      · have h2 : y₁ ≤ (1 - (s : ℝ)) * y + s * y₁ := by nlinarith
        have h3 : (1 - (s : ℝ)) * y + s * y₁ ≤ 0 := by nlinarith
        nlinarith
    exact ⟨by linarith [hw.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩
  refine ⟨{ toFun := fun s => ⟨⟨(z : ℂ).re, (1 - (s : ℝ)) * (z : ℂ).im + s * (w : ℂ).im⟩, key s⟩
            continuous_toFun := ?_
            source' := ?_
            target' := ?_ }⟩
  · refine Continuous.subtype_mk ?_ _
    have : (fun s : I => (⟨(z : ℂ).re, (1 - (s : ℝ)) * (z : ℂ).im + s * (w : ℂ).im⟩ : ℂ)) =
        fun s : I => ((z : ℂ).re : ℂ) +
          (((1 - (s : ℝ)) * (z : ℂ).im + s * (w : ℂ).im : ℝ) : ℂ) * Complex.I := by
      funext s
      apply Complex.ext <;> simp
    rw [this]
    fun_prop
  · apply Subtype.ext
    apply Complex.ext <;> simp
  · apply Subtype.ext
    apply Complex.ext <;> simp [hre]

/-- The point `3 u` of the outer circle of the pair of pants. -/
theorem outer_mem (u : Circle) :
    ‖3 * (u : ℂ)‖ ≤ 3 ∧ 1 / 2 ≤ ‖3 * (u : ℂ) - 1‖ ∧ 1 / 2 ≤ ‖3 * (u : ℂ) + 1‖ := by
  have h3 : ‖3 * (u : ℂ)‖ = 3 := by
    rw [norm_mul, Circle.norm_coe]
    simp
  refine ⟨h3.le, ?_, ?_⟩
  · have h := norm_sub_norm_le (3 * (u : ℂ)) 1
    rw [h3, norm_one] at h
    linarith
  · have h := norm_sub_norm_le (3 * (u : ℂ)) (-1)
    rw [h3, norm_neg, norm_one, sub_neg_eq_add] at h
    linarith

/-- The outer circle of the pair of pants. -/
noncomputable def outerCircle : C(Circle, Pants) where
  toFun u := ⟨3 * (u : ℂ), outer_mem u⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

/-- A point of the pair of pants at distance `3` from the origin lies on the outer circle. -/
theorem exists_eq_outerCircle (w : Pants) (hw : ‖(w : ℂ)‖ = 3) :
    ∃ u : Circle, w = outerCircle u := by
  have h0 : (w : ℂ) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw
    norm_num at hw
  refine ⟨Circle.unitVector (w : ℂ) h0, Subtype.ext ?_⟩
  have h := Circle.norm_mul_unitVector (w : ℂ) h0
  rw [hw] at h
  have h' : (w : ℂ) = 3 * (Circle.unitVector (w : ℂ) h0 : ℂ) := h.trans (by norm_num)
  exact h'

/-- Every point of the pair of pants is joined to the outer circle by a vertical segment. -/
theorem exists_joined_outerCircle (z : Pants) : ∃ u : Circle, Joined z (outerCircle u) := by
  have hz := (mem_pants_iff z).1 z.2
  set x := (z : ℂ).re with hx
  set y := (z : ℂ).im with hy
  have hr : 0 ≤ 9 - x ^ 2 := by nlinarith [sq_nonneg y]
  have hsq : √(9 - x ^ 2) ^ 2 = 9 - x ^ 2 := Real.sq_sqrt hr
  have hr0 : 0 ≤ √(9 - x ^ 2) := Real.sqrt_nonneg _
  have hyr : y ^ 2 ≤ √(9 - x ^ 2) ^ 2 := by rw [hsq]; linarith
  have habs : |y| ≤ √(9 - x ^ 2) := by
    rw [← abs_of_nonneg hr0]
    exact sq_le_sq.1 hyr
  have hmem : ∀ e : ℝ, e ^ 2 = 1 →
      (‖(⟨x, e * √(9 - x ^ 2)⟩ : ℂ)‖ ≤ 3 ∧ 1 / 2 ≤ ‖(⟨x, e * √(9 - x ^ 2)⟩ : ℂ) - 1‖ ∧
        1 / 2 ≤ ‖(⟨x, e * √(9 - x ^ 2)⟩ : ℂ) + 1‖) := by
    intro e he
    rw [mem_pants_iff]
    show x ^ 2 + (e * √(9 - x ^ 2)) ^ 2 ≤ 9 ∧ 1 / 4 ≤ (x - 1) ^ 2 + (e * √(9 - x ^ 2)) ^ 2 ∧
      1 / 4 ≤ (x + 1) ^ 2 + (e * √(9 - x ^ 2)) ^ 2
    have : (e * √(9 - x ^ 2)) ^ 2 = 9 - x ^ 2 := by rw [mul_pow, he, one_mul, hsq]
    rw [this]
    exact ⟨by linarith, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hnorm : ∀ e : ℝ, e ^ 2 = 1 → ‖(⟨x, e * √(9 - x ^ 2)⟩ : ℂ)‖ = 3 := by
    intro e he
    have h1 : ‖(⟨x, e * √(9 - x ^ 2)⟩ : ℂ)‖ ^ 2 = 3 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      show x * x + e * √(9 - x ^ 2) * (e * √(9 - x ^ 2)) = 3 ^ 2
      have : e * √(9 - x ^ 2) * (e * √(9 - x ^ 2)) = e ^ 2 * √(9 - x ^ 2) ^ 2 := by ring
      rw [this, he, hsq]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 h1
  by_cases h0 : 0 ≤ y
  · obtain ⟨u, hu⟩ := exists_eq_outerCircle ⟨⟨x, 1 * √(9 - x ^ 2)⟩, hmem 1 (by norm_num)⟩
      (hnorm 1 (by norm_num))
    refine ⟨u, hu ▸ joined_of_re_eq rfl (Or.inl ⟨h0, ?_⟩)⟩
    show y ≤ 1 * √(9 - x ^ 2)
    rw [one_mul]
    exact (le_abs_self y).trans habs
  · obtain ⟨u, hu⟩ := exists_eq_outerCircle ⟨⟨x, -1 * √(9 - x ^ 2)⟩, hmem (-1) (by norm_num)⟩
      (hnorm (-1) (by norm_num))
    refine ⟨u, hu ▸ joined_of_re_eq rfl (Or.inr ⟨?_, (not_le.1 h0).le⟩)⟩
    show -1 * √(9 - x ^ 2) ≤ y
    have := neg_abs_le y
    linarith

/-- The pair of pants is path connected. -/
theorem pathConnectedSpace_pants : PathConnectedSpace Pants := by
  have h : ∀ z : Pants, Joined z (outerCircle 1) := by
    intro z
    obtain ⟨u, hu⟩ := exists_joined_outerCircle z
    exact hu.trans ⟨(PathConnectedSpace.somePath u 1).map outerCircle.continuous⟩
  exact ⟨⟨outerCircle 1⟩, fun z w => (h z).trans (h w).symm⟩

/-! ### The boundary tori -/

/-- The boundary of the product of the pair of pants with the circle. -/
abbrev bdry : Set (Pants × Circle) := TopManifold.boundary 3 (Pants × Circle)

/-- The point `c + u/2` of the circle about the centre `c` of a hole. -/
theorem hole_mem {c : ℂ} (hc : c = 1 ∨ c = -1) (u : Circle) :
    ‖c + (u : ℂ) / 2‖ ≤ 3 ∧ 1 / 2 ≤ ‖c + (u : ℂ) / 2 - 1‖ ∧ 1 / 2 ≤ ‖c + (u : ℂ) / 2 + 1‖ := by
  have h2 : ‖(u : ℂ) / 2‖ = 1 / 2 := by
    rw [norm_div, Circle.norm_coe]
    simp
  rcases hc with rfl | rfl
  · refine ⟨?_, ?_, ?_⟩
    · have h := norm_add_le (1 : ℂ) ((u : ℂ) / 2)
      rw [norm_one, h2] at h
      linarith
    · rw [add_sub_cancel_left, h2]
    · have h := norm_sub_norm_le (2 : ℂ) ((2 : ℂ) + (u : ℂ) / 2)
      have h7 : (2 : ℂ) - (2 + (u : ℂ) / 2) = -((u : ℂ) / 2) := by ring
      have h8 : (1 : ℂ) + (u : ℂ) / 2 + 1 = 2 + (u : ℂ) / 2 := by ring
      have h9 : ‖(2 : ℂ)‖ = 2 := by simp
      rw [h7, norm_neg, h2, h9] at h
      rw [h8]
      linarith
  · refine ⟨?_, ?_, ?_⟩
    · have h := norm_add_le (-1 : ℂ) ((u : ℂ) / 2)
      rw [norm_neg, norm_one, h2] at h
      linarith
    · have h := norm_sub_norm_le (2 : ℂ) ((2 : ℂ) - (u : ℂ) / 2)
      have h7 : (2 : ℂ) - (2 - (u : ℂ) / 2) = (u : ℂ) / 2 := by ring
      have h8 : (-1 : ℂ) + (u : ℂ) / 2 - 1 = -(2 - (u : ℂ) / 2) := by ring
      have h9 : ‖(2 : ℂ)‖ = 2 := by simp
      rw [h7, h2, h9] at h
      rw [h8, norm_neg]
      linarith
    · have h8 : (-1 : ℂ) + (u : ℂ) / 2 + 1 = (u : ℂ) / 2 := by ring
      rw [h8, h2]

/-- The torus over the circle about the centre `c` of a hole, as a map into the boundary. -/
noncomputable def holeTorus {c : ℂ} (hc : c = 1 ∨ c = -1) : C(Circle × Circle, bdry) where
  toFun q := ⟨(⟨c + (q.1 : ℂ) / 2, hole_mem hc q.1⟩, q.2), (mem_boundary_iff _).2 (by
    have h2 : ‖(q.1 : ℂ) / 2‖ = 1 / 2 := by
      rw [norm_div, Circle.norm_coe]
      simp
    rcases hc with rfl | rfl
    · refine Or.inr (Or.inl ?_)
      show ‖(1 : ℂ) + (q.1 : ℂ) / 2 - 1‖ = 1 / 2
      rw [add_sub_cancel_left, h2]
    · refine Or.inr (Or.inr ?_)
      show ‖(-1 : ℂ) + (q.1 : ℂ) / 2 + 1‖ = 1 / 2
      have h8 : (-1 : ℂ) + (q.1 : ℂ) / 2 + 1 = (q.1 : ℂ) / 2 := by ring
      rw [h8, h2])⟩
  continuous_toFun :=
    Continuous.subtype_mk ((Continuous.subtype_mk (by fun_prop) _).prodMk continuous_snd) _

/-- The torus over the outer circle, as a map into the boundary. -/
noncomputable def outerTorus : C(Circle × Circle, bdry) where
  toFun q := ⟨(outerCircle q.1, q.2), (mem_boundary_iff _).2 (Or.inl (by
    show ‖3 * (q.1 : ℂ)‖ = 3
    rw [norm_mul, Circle.norm_coe]
    simp))⟩
  continuous_toFun :=
    Continuous.subtype_mk ((outerCircle.continuous.comp continuous_fst).prodMk continuous_snd) _

/-- A boundary point over the circle about `c` lies on the torus over this circle. -/
theorem exists_eq_holeTorus {c : ℂ} (hc : c = 1 ∨ c = -1) (a : bdry)
    (ha : ‖((a : Pants × Circle).1 : ℂ) - c‖ = 1 / 2) : ∃ q, a = holeTorus hc q := by
  have h0 := coe_sub_ne_zero (a : Pants × Circle).1 hc
  refine ⟨(Circle.unitVector _ h0, (a : Pants × Circle).2),
    Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)⟩
  have h := Circle.norm_mul_unitVector _ h0
  rw [ha] at h
  show ((a : Pants × Circle).1 : ℂ) = c + (Circle.unitVector _ h0 : ℂ) / 2
  have h' : ((a : Pants × Circle).1 : ℂ) - c = (Circle.unitVector _ h0 : ℂ) / 2 :=
    h.trans (by push_cast; ring)
  rw [← h']
  ring

/-- A boundary point over the outer circle lies on the torus over this circle. -/
theorem exists_eq_outerTorus (a : bdry) (ha : ‖((a : Pants × Circle).1 : ℂ)‖ = 3) :
    ∃ q, a = outerTorus q := by
  obtain ⟨u, hu⟩ := exists_eq_outerCircle (a : Pants × Circle).1 ha
  exact ⟨(u, (a : Pants × Circle).2), Subtype.ext (Prod.ext hu rfl)⟩

/-- The base point of the torus over the circle about `c`. -/
noncomputable def holePoint {c : ℂ} (hc : c = 1 ∨ c = -1) : bdry := holeTorus hc (Circle.exp 0, 1)

/-- The base point of the torus over the outer circle. -/
noncomputable def outerPoint : bdry := outerTorus (Circle.exp 0, 1)

/-- Every boundary point is joined, inside the boundary, to one of the three base points. -/
theorem joined_base (a : bdry) :
    Joined a outerPoint ∨ Joined a (holePoint (c := 1) (Or.inl rfl)) ∨
      Joined a (holePoint (c := -1) (Or.inr rfl)) := by
  rcases (mem_boundary_iff _).1 a.2 with h | h | h
  · obtain ⟨q, rfl⟩ := exists_eq_outerTorus a h
    exact Or.inl ⟨(PathConnectedSpace.somePath q (Circle.exp 0, 1)).map outerTorus.continuous⟩
  · obtain ⟨q, rfl⟩ := exists_eq_holeTorus (c := 1) (Or.inl rfl) a h
    exact Or.inr (Or.inl ⟨(PathConnectedSpace.somePath q (Circle.exp 0, 1)).map
      (holeTorus _).continuous⟩)
  · obtain ⟨q, rfl⟩ := exists_eq_holeTorus (c := -1) (Or.inr rfl) a (by rwa [sub_neg_eq_add])
    exact Or.inr (Or.inr ⟨(PathConnectedSpace.somePath q (Circle.exp 0, 1)).map
      (holeTorus _).continuous⟩)

/-- A path in the boundary that starts over the circle about `c` stays over this circle. -/
theorem norm_sub_eq_of_path {c : ℂ} (hc : c = 1 ∨ c = -1) {a b : bdry} (l : Path a b)
    (ha : ‖((a : Pants × Circle).1 : ℂ) - c‖ = 1 / 2) (s : I) :
    ‖(((l s : bdry) : Pants × Circle).1 : ℂ) - c‖ = 1 / 2 := by
  have hcont : Continuous fun s : I => ‖(((l s : bdry) : Pants × Circle).1 : ℂ) - c‖ := by
    have h1 : Continuous fun s : I => (((l s : bdry) : Pants × Circle).1 : ℂ) :=
      continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp l.continuous))
    fun_prop
  have hval : ∀ s : I, ‖(((l s : bdry) : Pants × Circle).1 : ℂ) - c‖ = 1 / 2 ∨
      3 / 2 ≤ ‖(((l s : bdry) : Pants × Circle).1 : ℂ) - c‖ := by
    intro s
    set z := (((l s : bdry) : Pants × Circle).1 : ℂ)
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rcases (mem_boundary_iff _).1 (l s).2 with h | h | h
    · right
      have h' : ‖z‖ = 3 := h
      have hcn : ‖c‖ = 1 := by rcases hc with rfl | rfl <;> simp
      have := norm_sub_norm_le z c
      rw [h', hcn] at this
      linarith
    · have h' : ‖z - 1‖ = 1 / 2 := h
      rcases hc with rfl | rfl
      · exact Or.inl h'
      · right
        have h3 := norm_sub_norm_le (2 : ℂ) (z - (-1))
        have h4 : (2 : ℂ) - (z - (-1)) = -(z - 1) := by ring
        rw [h4, norm_neg, h', h2] at h3
        linarith
    · have h' : ‖z + 1‖ = 1 / 2 := h
      rcases hc with rfl | rfl
      · right
        have h3 := norm_sub_norm_le (2 : ℂ) (-(z - 1))
        have h4 : (2 : ℂ) - (-(z - 1)) = z + 1 := by ring
        rw [h4, norm_neg, h', h2] at h3
        linarith
      · left
        rw [sub_neg_eq_add]
        exact h'
  have hclopen : IsClopen {s : I | ‖(((l s : bdry) : Pants × Circle).1 : ℂ) - c‖ < 1} := by
    refine ⟨?_, isOpen_lt hcont continuous_const⟩
    have : {s : I | ‖(((l s : bdry) : Pants × Circle).1 : ℂ) - c‖ < 1} =
        {s : I | ‖(((l s : bdry) : Pants × Circle).1 : ℂ) - c‖ ≤ 1 / 2} := by
      ext s
      constructor
      · intro hs
        have hs' : ‖(((l s : bdry) : Pants × Circle).1 : ℂ) - c‖ < 1 := hs
        rcases hval s with h | h
        · exact h.le
        · linarith
      · intro hs
        have hs' : ‖(((l s : bdry) : Pants × Circle).1 : ℂ) - c‖ ≤ 1 / 2 := hs
        show ‖(((l s : bdry) : Pants × Circle).1 : ℂ) - c‖ < 1
        linarith
    rw [this]
    exact isClosed_le hcont continuous_const
  have huniv := hclopen.eq_univ ⟨0, by
    show ‖(((l 0 : bdry) : Pants × Circle).1 : ℂ) - c‖ < 1
    rw [l.source, ha]
    norm_num⟩
  have hs : ‖(((l s : bdry) : Pants × Circle).1 : ℂ) - c‖ < 1 := by
    have : s ∈ {s : I | ‖(((l s : bdry) : Pants × Circle).1 : ℂ) - c‖ < 1} := by
      rw [huniv]
      exact mem_univ s
    exact this
  rcases hval s with h | h
  · exact h
  · linarith

/-! ### Winding numbers about the holes -/

/-- The direction from the centre `c` of a hole, as a map of the product to the circle. -/
noncomputable def dir {c : ℂ} (hc : c = 1 ∨ c = -1) : C(Pants × Circle, Circle) :=
  Circle.unitVectorMap (fun p : Pants × Circle => (p.1 : ℂ) - c) (by fun_prop)
    (fun p => coe_sub_ne_zero p.1 hc)

/-- The winding number about the centre `c` of a hole of a class of loops of the product. -/
noncomputable def winding {c : ℂ} (hc : c = 1 ∨ c = -1) (x : Pants × Circle) :
    FundamentalGroup (Pants × Circle) x →* Multiplicative ℤ :=
  (Circle.fundamentalGroupEquiv (dir hc x)).toMonoidHom.comp (FundamentalGroup.map (dir hc) x)

/-- The winding number of a class of loops of the boundary, carried to the base point along a
path, can be computed at the starting point of the path. -/
theorem winding_transport {c : ℂ} (hc : c = 1 ∨ c = -1) {a : bdry} {x : Pants × Circle}
    (γ : Path (a : Pants × Circle) x) (l : FundamentalGroup bdry a) :
    winding hc x (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
      (FundamentalGroup.map ⟨((↑) : bdry → Pants × Circle), continuous_subtype_val⟩ a l)) =
    Circle.fundamentalGroupEquiv (dir hc a) (FundamentalGroup.map (dir hc) a
      (FundamentalGroup.map ⟨((↑) : bdry → Pants × Circle), continuous_subtype_val⟩ a l)) := by
  show Circle.fundamentalGroupEquiv _ (FundamentalGroup.map (dir hc) x _) = _
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, Circle.fundamentalGroupEquiv_transport]

end PantsCircle

namespace Circle

/-- A loop of the unit circle that stays in an open half-plane has winding number zero. -/
theorem fundamentalGroupEquiv_eq_one_of_re_pos {z : Circle} (γ : Path z z) (u₀ : Circle)
    (h : ∀ t, 0 < ((γ t : ℂ) * (starRingEnd ℂ) (u₀ : ℂ)).re) :
    fundamentalGroupEquiv z (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 := by
  have hcont : Continuous fun t : I =>
      Complex.arg ((γ t : ℂ) * (starRingEnd ℂ) (u₀ : ℂ)) + Complex.arg (u₀ : ℂ) := by
    have hc1 : Continuous fun t : I => (γ t : ℂ) * (starRingEnd ℂ) (u₀ : ℂ) := by fun_prop
    refine Continuous.add (continuous_iff_continuousAt.2 fun t => ?_) continuous_const
    exact ContinuousAt.comp (g := Complex.arg)
      (f := fun t : I => (γ t : ℂ) * (starRingEnd ℂ) (u₀ : ℂ))
      (Complex.continuousAt_arg (Or.inl (h t))) hc1.continuousAt
  have hΓ : ∀ t, Circle.exp (Complex.arg ((γ t : ℂ) * (starRingEnd ℂ) (u₀ : ℂ)) +
      Complex.arg (u₀ : ℂ)) = γ t := by
    intro t
    apply Circle.ext
    rw [Circle.coe_exp]
    push_cast
    rw [add_mul, Complex.exp_add]
    have h1 := Complex.norm_mul_exp_arg_mul_I ((γ t : ℂ) * (starRingEnd ℂ) (u₀ : ℂ))
    have h2 := Complex.norm_mul_exp_arg_mul_I (u₀ : ℂ)
    have hn1 : ‖(γ t : ℂ) * (starRingEnd ℂ) (u₀ : ℂ)‖ = 1 := by
      rw [norm_mul, RCLike.norm_conj, Circle.norm_coe, Circle.norm_coe, mul_one]
    rw [hn1, Complex.ofReal_one, one_mul] at h1
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h2
    rw [h1, h2, mul_assoc, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel,
      Circle.coe_one, mul_one]
  have := (fundamentalGroupEquiv_apply_eq_iff γ ⟨_, hcont⟩ hΓ 0).2 (by simp)
  simpa using this

end Circle

namespace PantsCircle

/-- On the torus over the circle about `d`, the direction from the centre `c` of the other hole
is trivial on the fundamental group. -/
theorem fundamentalGroupEquiv_map_dir_eq_one {c d : ℂ} (hc : c = 1 ∨ c = -1)
    (hd : d = 1 ∨ d = -1) (hcd : c ≠ d) {a : bdry}
    (ha : ‖((a : Pants × Circle).1 : ℂ) - d‖ = 1 / 2) (l : FundamentalGroup bdry a) :
    Circle.fundamentalGroupEquiv (dir hc a) (FundamentalGroup.map (dir hc) a
      (FundamentalGroup.map ⟨((↑) : bdry → Pants × Circle), continuous_subtype_val⟩ a l)) = 1 := by
  induction l using Quotient.inductionOn with
  | _ l' =>
    have hconf := norm_sub_eq_of_path hd l' ha
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · exact absurd rfl hcd
    · -- direction from `1` on the circle about `-1`: the real part is negative
      refine Circle.fundamentalGroupEquiv_eq_one_of_re_pos
        ((l'.map continuous_subtype_val).map (dir (c := 1) (Or.inl rfl)).continuous)
        (Circle.exp Real.pi) (fun t => ?_)
      set z := (((l' t : bdry) : Pants × Circle).1 : ℂ) with hz
      have h0 : z - 1 ≠ 0 := coe_sub_ne_zero _ (Or.inl rfl)
      show 0 < ((Circle.unitVector (z - 1) h0 : ℂ) * (starRingEnd ℂ) (Circle.exp Real.pi : ℂ)).re
      have hpi : (Circle.exp Real.pi : ℂ) = -1 := by
        rw [Circle.coe_exp, Complex.exp_pi_mul_I]
      have hre : (z - 1).re < 0 := by
        have h1 := hconf t
        have h2 : |(z - (-1)).re| ≤ ‖z - (-1)‖ := Complex.abs_re_le_norm _
        rw [h1] at h2
        have h3 := (abs_le.1 h2).2
        simp only [Complex.sub_re, Complex.neg_re, Complex.one_re] at h3 ⊢
        linarith
      have hn : 0 < ‖z - 1‖ := norm_pos_iff.2 h0
      rw [hpi, Circle.coe_unitVector, map_neg, map_one, mul_neg, mul_one, Complex.neg_re,
        Complex.div_ofReal_re]
      have : (z - 1).re / ‖z - 1‖ < 0 := div_neg_of_neg_of_pos hre hn
      linarith
    · -- direction from `-1` on the circle about `1`: the real part is positive
      refine Circle.fundamentalGroupEquiv_eq_one_of_re_pos
        ((l'.map continuous_subtype_val).map (dir (c := -1) (Or.inr rfl)).continuous)
        1 (fun t => ?_)
      set z := (((l' t : bdry) : Pants × Circle).1 : ℂ) with hz
      have h0 : z - (-1) ≠ 0 := coe_sub_ne_zero _ (Or.inr rfl)
      show 0 < ((Circle.unitVector (z - (-1)) h0 : ℂ) * (starRingEnd ℂ) ((1 : Circle) : ℂ)).re
      have hre : 0 < (z - (-1)).re := by
        have h1 := hconf t
        have h2 : |(z - 1).re| ≤ ‖z - 1‖ := Complex.abs_re_le_norm _
        rw [h1] at h2
        have h3 := (abs_le.1 h2).1
        simp only [Complex.sub_re, Complex.neg_re, Complex.one_re] at h3 ⊢
        linarith
      have hn : 0 < ‖z - (-1)‖ := norm_pos_iff.2 h0
      rw [Circle.coe_one, map_one, mul_one, Circle.coe_unitVector, Complex.div_ofReal_re]
      exact div_pos hre hn
    · exact absurd rfl hcd

/-- The loop on the torus over the circle about `c` that runs once around this circle. -/
noncomputable def holeLoop {c : ℂ} (hc : c = 1 ∨ c = -1) : Path (holePoint hc) (holePoint hc) :=
  ((Circle.loop 0 1).prod (Path.refl (1 : Circle))).map (holeTorus hc).continuous

/-- The loop on the torus over the outer circle that runs once around this circle. -/
noncomputable def outerLoop : Path outerPoint outerPoint :=
  ((Circle.loop 0 1).prod (Path.refl (1 : Circle))).map outerTorus.continuous

/-- The loop around the circle about `c` has winding number `1` about `c`. -/
theorem fundamentalGroupEquiv_holeLoop {c : ℂ} (hc : c = 1 ∨ c = -1) :
    Circle.fundamentalGroupEquiv (dir hc (holePoint hc)) (FundamentalGroup.map (dir hc)
      (holePoint hc) (FundamentalGroup.map
        ⟨((↑) : bdry → Pants × Circle), continuous_subtype_val⟩ (holePoint hc)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (holeLoop hc))))) =
      Multiplicative.ofAdd 1 := by
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff
    (((holeLoop hc).map continuous_subtype_val).map (dir hc).continuous)
    ⟨fun t => 0 + ((1 : ℤ) : ℝ) * t * (2 * Real.pi), by fun_prop⟩ (fun t => ?_) 1).2 (by simp)
  obtain ⟨hv, h⟩ := Circle.eq_unitVector (u := Circle.exp (0 + ((1 : ℤ) : ℝ) * t * (2 * Real.pi)))
    (v := c + (Circle.exp (0 + ((1 : ℤ) : ℝ) * t * (2 * Real.pi)) : ℂ) / 2 - c) (c := 1 / 2)
    (by norm_num) (by push_cast; ring)
  exact h

/-- The loop around the outer circle has winding number `1` about the centre of each hole. -/
theorem fundamentalGroupEquiv_outerLoop {c : ℂ} (hc : c = 1 ∨ c = -1) :
    Circle.fundamentalGroupEquiv (dir hc outerPoint) (FundamentalGroup.map (dir hc)
      outerPoint (FundamentalGroup.map
        ⟨((↑) : bdry → Pants × Circle), continuous_subtype_val⟩ outerPoint
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk outerLoop)))) =
      Multiplicative.ofAdd 1 := by
  have hcn : ‖c‖ = 1 := by rcases hc with rfl | rfl <;> simp
  have h0 : ∀ q : I × I,
      3 * (Circle.exp (0 + ((1 : ℤ) : ℝ) * (q.2 : ℝ) * (2 * Real.pi)) : ℂ) -
        ((1 - (q.1 : ℝ) : ℝ) : ℂ) * c ≠ 0 := by
    intro q hq
    have h1 : ‖3 * (Circle.exp (0 + ((1 : ℤ) : ℝ) * (q.2 : ℝ) * (2 * Real.pi)) : ℂ)‖ = 3 := by
      rw [norm_mul, Circle.norm_coe]
      simp
    have h2 : ‖((1 - (q.1 : ℝ) : ℝ) : ℂ) * c‖ ≤ 1 := by
      rw [norm_mul, hcn, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [q.1.2.1, q.1.2.2]
    rw [sub_eq_zero] at hq
    rw [hq] at h1
    linarith
  let K : C(I × I, Circle) := Circle.unitVectorMap
    (fun q : I × I => 3 * (Circle.exp (0 + ((1 : ℤ) : ℝ) * (q.2 : ℝ) * (2 * Real.pi)) : ℂ) -
      ((1 - (q.1 : ℝ) : ℝ) : ℂ) * c) (by fun_prop) h0
  have hK : ∀ r, K (r, 0) = K (r, 1) := by
    intro r
    refine Circle.unitVector_congr ?_ (h0 (r, 0)) (h0 (r, 1))
    simp
  have h := Circle.fundamentalGroupEquiv_eq_of_freeHomotopy K hK
    ((outerLoop.map continuous_subtype_val).map (dir hc).continuous) (Circle.loop 0 1)
    (fun s => ?_) (fun s => ?_)
  · exact h.trans (Circle.fundamentalGroupEquiv_loop 0 1)
  · refine Circle.unitVector_congr ?_ (coe_sub_ne_zero _ hc) (h0 (0, s))
    have h1 : ((1 - ((0 : I) : ℝ) : ℝ) : ℂ) * c = c := by simp
    show 3 * (Circle.loop 0 1 s : ℂ) - c =
      3 * (Circle.exp (0 + ((1 : ℤ) : ℝ) * (s : ℝ) * (2 * Real.pi)) : ℂ) -
        ((1 - ((0 : I) : ℝ) : ℝ) : ℂ) * c
    rw [h1]
    rfl
  · obtain ⟨hv, h⟩ := Circle.eq_unitVector (u := Circle.loop 0 1 s)
      (v := 3 * (Circle.exp (0 + ((1 : ℤ) : ℝ) * (s : ℝ) * (2 * Real.pi)) : ℂ) -
        ((1 - ((1 : I) : ℝ) : ℝ) : ℂ) * c) (c := 3) (by norm_num) (by
        have h1 : ((1 - ((1 : I) : ℝ) : ℝ) : ℂ) = 0 := by simp
        rw [h1, zero_mul, sub_zero, Complex.ofReal_ofNat]
        rfl)
    exact h

/-- Two subgroups are not conjugate if a homomorphism to a commutative group is trivial on one
of them and not on the other. -/
theorem setOf_conj_ne_of_map {G H : Type*} [Group G] [CommGroup H] (θ : G →* H)
    {K K' : Subgroup G} (hK : ∀ k ∈ K, θ k = 1) {k' : G} (hk' : k' ∈ K') (h1 : θ k' ≠ 1) :
    {L | ∃ g : G, L = K.map (MulAut.conj g).toMonoidHom} ≠
      {L | ∃ g : G, L = K'.map (MulAut.conj g).toMonoidHom} := by
  intro h
  have hmem : K' ∈ {L | ∃ g : G, L = K.map (MulAut.conj g).toMonoidHom} := by
    rw [h]
    exact ⟨1, by rw [map_one]; exact (Subgroup.map_id K').symm⟩
  obtain ⟨g, hg⟩ := hmem
  rw [hg] at hk'
  obtain ⟨k, hk, rfl⟩ := hk'
  apply h1
  show θ (g * k * g⁻¹) = 1
  rw [map_mul, map_mul, map_inv, hK k hk]
  simp

/-- **The peripheral structure of the product of the pair of pants with the circle** has exactly
three elements: the three boundary tori determine three different conjugacy classes of
subgroups. -/
theorem ncard_peripheralStructure (x : Pants × Circle) :
    (FundamentalGroup.peripheralStructureB 3 (Pants × Circle) x).ncard = 3 := by
  have := pathConnectedSpace_pants
  have γp : Path ((holePoint (c := 1) (Or.inl rfl) : bdry) : Pants × Circle) x :=
    PathConnectedSpace.somePath _ _
  have γm : Path ((holePoint (c := -1) (Or.inr rfl) : bdry) : Pants × Circle) x :=
    PathConnectedSpace.somePath _ _
  have γo : Path ((outerPoint : bdry) : Pants × Circle) x := PathConnectedSpace.somePath _ _
  set Kp := FundamentalGroup.peripheralSubgroupB bdry (holePoint (c := 1) (Or.inl rfl)) γp
  set Km := FundamentalGroup.peripheralSubgroupB bdry (holePoint (c := -1) (Or.inr rfl)) γm
  set Ko := FundamentalGroup.peripheralSubgroupB bdry outerPoint γo
  have hap : ‖(((holePoint (c := 1) (Or.inl rfl) : bdry) : Pants × Circle).1 : ℂ) - 1‖ =
      1 / 2 := by
    show ‖(1 : ℂ) + (Circle.exp 0 : ℂ) / 2 - 1‖ = 1 / 2
    simp
  have ham : ‖(((holePoint (c := -1) (Or.inr rfl) : bdry) : Pants × Circle).1 : ℂ) - (-1)‖ =
      1 / 2 := by
    show ‖(-1 : ℂ) + (Circle.exp 0 : ℂ) / 2 - (-1)‖ = 1 / 2
    simp
  have hone : Multiplicative.ofAdd (1 : ℤ) ≠ 1 := by
    intro h
    have := congrArg Multiplicative.toAdd h
    simp at this
  -- the two directions on the three tori
  have hKp_m : ∀ k ∈ Kp, winding (c := -1) (Or.inr rfl) x k = 1 := by
    intro k hk
    obtain ⟨l, rfl⟩ := FundamentalGroup.mem_peripheralSubgroup_iff.1 hk
    rw [winding_transport]
    exact fundamentalGroupEquiv_map_dir_eq_one (Or.inr rfl) (Or.inl rfl) (by norm_num) hap l
  have hKm_p : ∀ k ∈ Km, winding (c := 1) (Or.inl rfl) x k = 1 := by
    intro k hk
    obtain ⟨l, rfl⟩ := FundamentalGroup.mem_peripheralSubgroup_iff.1 hk
    rw [winding_transport]
    exact fundamentalGroupEquiv_map_dir_eq_one (Or.inl rfl) (Or.inr rfl) (by norm_num) ham l
  have hp : ∃ k ∈ Kp, winding (c := 1) (Or.inl rfl) x k ≠ 1 :=
    ⟨_, FundamentalGroup.mem_peripheralSubgroup_iff.2
      ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (holeLoop _)), rfl⟩, by
      rw [winding_transport, fundamentalGroupEquiv_holeLoop]
      exact hone⟩
  have hop : ∃ k ∈ Ko, winding (c := 1) (Or.inl rfl) x k ≠ 1 :=
    ⟨_, FundamentalGroup.mem_peripheralSubgroup_iff.2
      ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk outerLoop), rfl⟩, by
      rw [winding_transport, fundamentalGroupEquiv_outerLoop]
      exact hone⟩
  have hom : ∃ k ∈ Ko, winding (c := -1) (Or.inr rfl) x k ≠ 1 :=
    ⟨_, FundamentalGroup.mem_peripheralSubgroup_iff.2
      ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk outerLoop), rfl⟩, by
      rw [winding_transport, fundamentalGroupEquiv_outerLoop]
      exact hone⟩
  rw [Set.ncard_eq_three]
  refine ⟨{K | ∃ g, K = Kp.map (MulAut.conj g).toMonoidHom},
    {K | ∃ g, K = Km.map (MulAut.conj g).toMonoidHom},
    {K | ∃ g, K = Ko.map (MulAut.conj g).toMonoidHom}, ?_, ?_, ?_, ?_⟩
  · obtain ⟨k, hk, h1⟩ := hp
    exact (setOf_conj_ne_of_map (winding (c := 1) (Or.inl rfl) x) hKm_p hk h1).symm
  · obtain ⟨k, hk, h1⟩ := hom
    exact setOf_conj_ne_of_map (winding (c := -1) (Or.inr rfl) x) hKp_m hk h1
  · obtain ⟨k, hk, h1⟩ := hop
    exact setOf_conj_ne_of_map (winding (c := 1) (Or.inl rfl) x) hKm_p hk h1
  · ext S
    constructor
    · rintro ⟨a, γ, rfl⟩
      rcases joined_base a with h | h | h
      · obtain ⟨δ⟩ := h
        exact Or.inr (Or.inr
          (FundamentalGroup.setOf_conj_peripheralSubgroup_of_joined bdry δ γ γo))
      · obtain ⟨δ⟩ := h
        exact Or.inl (FundamentalGroup.setOf_conj_peripheralSubgroup_of_joined bdry δ γ γp)
      · obtain ⟨δ⟩ := h
        exact Or.inr (Or.inl
          (FundamentalGroup.setOf_conj_peripheralSubgroup_of_joined bdry δ γ γm))
    · rintro (rfl | rfl | rfl)
      · exact ⟨_, γp, rfl⟩
      · exact ⟨_, γm, rfl⟩
      · exact ⟨_, γo, rfl⟩

end PantsCircle
