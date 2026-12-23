import Canon.Lemmas.Jordan.Theta
import Mathlib.Geometry.Polygon.Basic
import Mathlib.Tactic

/-!
# The inside of some plane quadrilaterals

Criteria for a point to lie inside or outside a plane curve, and the inside of the unit square and
of a quadrilateral with a reflex corner.
-/

open Set Complex

namespace Published2.PlanePolygon

/-- A bounded open set whose frontier lies in `K` and which does not meet `K` is inside `K`. -/
theorem subset_inside {K U : Set ℂ} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hfr : frontier U ⊆ K) (hd : Disjoint U K) : U ⊆ Jordan.inside K := by
  refine fun a ha => ⟨fun h => hd.le_bot ⟨ha, h⟩, hb.subset ?_⟩
  have haK : a ∈ Kᶜ := fun h => hd.le_bot ⟨ha, h⟩
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hU
    ⟨a, mem_connectedComponentIn haK, ha⟩ ?_
  rintro x ⟨hx, hxK⟩
  by_contra hxU
  exact connectedComponentIn_subset _ _ hxK (hfr ⟨hx, by rwa [hU.interior_eq]⟩)

/-- A point from which a ray leaves without meeting the closed set `K` is not inside `K`. -/
theorem notMem_inside {K : Set ℂ} {a v : ℂ} (hv : v ≠ 0)
    (h : ∀ t : ℝ, 0 ≤ t → a + t • v ∉ K) : a ∉ Jordan.inside K := by
  rintro ⟨-, hb⟩
  have hsub : (fun t : ℝ => a + t • v) '' Ici 0 ⊆ connectedComponentIn Kᶜ a := by
    refine IsPreconnected.subset_connectedComponentIn
      (isPreconnected_Ici.image _ (by fun_prop)) ⟨0, by simp, by simp⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht
  obtain ⟨R, hR⟩ := (hb.subset hsub).subset_closedBall a
  have h1 := hR ⟨(|R| + 1) / ‖v‖, by simp only [mem_Ici]; positivity, rfl⟩
  simp only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    at h1
  rw [abs_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)] at h1
  linarith [le_abs_self R]

section Four

variable (a b c d : ℂ)

/-- The boundary of a quadrilateral consists of its four sides. -/
theorem mem_boundary_four {x : ℂ} :
    x ∈ (Polygon.mk ![a, b, c, d]).boundary ℝ ↔
      x ∈ segment ℝ a b ∨ x ∈ segment ℝ b c ∨ x ∈ segment ℝ c d ∨ x ∈ segment ℝ d a := by
  simp only [Polygon.boundary, Polygon.edgeSet, mem_iUnion, affineSegment_eq_segment]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    exacts [.inl hi, .inr (.inl hi), .inr (.inr (.inl hi)), .inr (.inr (.inr hi))]
  · rintro (h | h | h | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]

end Four

/-! ### The unit square -/

/-- The unit square, with corners `0`, `1`, `1 + i` and `i`. -/
def square : Polygon ℂ 4 := ⟨![0, 1, 1 + I, I]⟩

/-- The open unit square is inside. -/
theorem subset_inside_square :
    {z : ℂ | (0 < z.re ∧ z.re < 1) ∧ 0 < z.im ∧ z.im < 1} ⊆ Jordan.inside (square.boundary ℝ) := by
  have hc : IsClosed {z : ℂ | (0 ≤ z.re ∧ z.re ≤ 1) ∧ 0 ≤ z.im ∧ z.im ≤ 1} :=
    ((isClosed_le continuous_const continuous_re).inter
      (isClosed_le continuous_re continuous_const)).inter
      ((isClosed_le continuous_const continuous_im).inter
        (isClosed_le continuous_im continuous_const))
  have ho : IsOpen {z : ℂ | (0 < z.re ∧ z.re < 1) ∧ 0 < z.im ∧ z.im < 1} :=
    ((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re continuous_const)).inter
      ((isOpen_lt continuous_const continuous_im).inter
        (isOpen_lt continuous_im continuous_const))
  refine subset_inside ho ?_ ?_ ?_
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun z hz => ?_
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    rw [abs_of_pos h1, abs_of_pos h3]
    linarith
  · rintro z ⟨hz, hz'⟩
    rw [ho.interior_eq] at hz'
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := closure_minimal (t := {z : ℂ | (0 ≤ z.re ∧ z.re ≤ 1) ∧
      0 ≤ z.im ∧ z.im ≤ 1}) (fun w hw => ⟨⟨hw.1.1.le, hw.1.2.le⟩, hw.2.1.le, hw.2.2.le⟩) hc hz
    refine (mem_boundary_four _ _ _ _).2 ?_
    rcases h1.eq_or_lt with e | h1'
    · exact .inr (.inr (.inr ⟨z.im, 1 - z.im, h3, by linarith, by ring,
        Complex.ext (by simp [← e]) (by simp)⟩))
    rcases h2.eq_or_lt with e | h2'
    · exact .inr (.inl ⟨1 - z.im, z.im, by linarith, h3, by ring,
        Complex.ext (by simp [e]) (by simp)⟩)
    rcases h3.eq_or_lt with e | h3'
    · exact .inl ⟨1 - z.re, z.re, by linarith, h1, by ring,
        Complex.ext (by simp) (by simp [← e])⟩
    rcases h4.eq_or_lt with e | h4'
    · exact .inr (.inr (.inl ⟨z.re, 1 - z.re, h1, by linarith, by ring,
        Complex.ext (by simp) (by simp [e])⟩))
    exact absurd ⟨⟨h1', h2'⟩, h3', h4'⟩ hz'
  · refine disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    rcases (mem_boundary_four _ _ _ _).1 hz' with h | h | h | h <;>
      obtain ⟨s, t, hs, ht, hst, rfl⟩ := h <;> simp at h1 h2 h3 h4 <;> linarith

/-! ### A dart -/

/-- The dart with corners `3i`, `-2 - i`, `0` and `2 - i`; the corner `0` is reflex. -/
def dart : Polygon ℂ 4 := ⟨![3 * I, -2 - I, 0, 2 - I]⟩

/-- The points between the two lower and the two upper sides are inside the dart. -/
theorem subset_inside_dart :
    {z : ℂ | -|z.re| / 2 < z.im ∧ z.im < 3 - 2 * |z.re|} ⊆ Jordan.inside (dart.boundary ℝ) := by
  have hc : IsClosed {z : ℂ | -|z.re| / 2 ≤ z.im ∧ z.im ≤ 3 - 2 * |z.re|} :=
    (isClosed_le (by fun_prop) continuous_im).inter (isClosed_le continuous_im (by fun_prop))
  have ho : IsOpen {z : ℂ | -|z.re| / 2 < z.im ∧ z.im < 3 - 2 * |z.re|} :=
    (isOpen_lt (by fun_prop) continuous_im).inter (isOpen_lt continuous_im (by fun_prop))
  refine subset_inside ho ?_ ?_ ?_
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 5)).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    have h1 : |z.re| ≤ 2 := by linarith [hz.1.trans hz.2]
    have h2 : |z.im| ≤ 3 := abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2, abs_nonneg z.re]⟩
    linarith
  · rintro z ⟨hz, hz'⟩
    rw [ho.interior_eq] at hz'
    obtain ⟨h1, h2⟩ := closure_minimal (t := {z : ℂ | -|z.re| / 2 ≤ z.im ∧
      z.im ≤ 3 - 2 * |z.re|}) (fun w hw => ⟨hw.1.le, hw.2.le⟩) hc hz
    refine (mem_boundary_four _ _ _ _).2 ?_
    have h3 : |z.re| ≤ 2 := by linarith
    rcases h1.eq_or_lt with e | h1'
    · rcases abs_cases z.re with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] at e h3
      · exact .inr (.inr (.inl ⟨1 - z.re / 2, z.re / 2, by linarith, by linarith, by ring,
          Complex.ext (by simp) (by simp; linarith)⟩))
      · exact .inr (.inl ⟨-z.re / 2, 1 + z.re / 2, by linarith, by linarith, by ring,
          Complex.ext (by simp) (by simp; linarith)⟩)
    rcases h2.eq_or_lt with e | h2'
    · rcases abs_cases z.re with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] at e h3
      · exact .inr (.inr (.inr ⟨z.re / 2, 1 - z.re / 2, by linarith, by linarith, by ring,
          Complex.ext (by simp) (by simp; linarith)⟩))
      · exact .inl ⟨1 + z.re / 2, -z.re / 2, by linarith, by linarith, by ring,
          Complex.ext (by simp) (by simp; linarith)⟩
    exact absurd ⟨h1', h2'⟩ hz'
  · refine disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨h1, h2⟩ := hz
    rcases (mem_boundary_four _ _ _ _).1 hz' with h | h | h | h <;>
      obtain ⟨s, t, hs, ht, hst, rfl⟩ := h <;> simp [abs_of_nonneg, hs, ht] at h1 h2 <;>
        linarith

/-- The point `-i` between the two lower corners is not inside the dart. -/
theorem neg_I_notMem_inside_dart : -I ∉ Jordan.inside (dart.boundary ℝ) := by
  refine notMem_inside (v := -I) (by simp) fun t ht h => ?_
  rcases (mem_boundary_four _ _ _ _).1 h with h | h | h | h <;>
    obtain ⟨p, q, hp, hq, hpq, h⟩ := h <;>
    (have h1 := congrArg re h
     have h2 := congrArg im h
     simp at h1 h2
     subst_vars
     linarith)

end Published2.PlanePolygon
