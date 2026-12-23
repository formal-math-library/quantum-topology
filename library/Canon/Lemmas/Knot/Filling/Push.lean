/-
A triangle move carries a filling along.
-/
import Canon.Lemmas.Knot.Filling.Sheet
import Canon.Lemmas.PLMarkov.Book

/-!
# Pushing a filling over a triangle

Let a segment `A B` of a filled set of segments be replaced by `A C`, `C B`, with the apex `C` on
the right of the segment, at a height between those of its ends, and let the triangle meet the
other segments at most in `A` and `B`.  The old surface is raised along the fourth coordinate by a
continuous function that vanishes on the other segments, and the triangle, raised by a function
that vanishes on the two new segments, is added.  If near `A` and `B` the old surface over the
triangle is below and above these points, the result is a filling.

* `Knot.Filling.IsPush`: the hypotheses of a push.
* `Knot.Filling.IsPush.exists_filling`: the pushed filling.
-/

open Topology PolyLink Filter

noncomputable section

namespace Knot.Filling

/-- The segments after the segment from `A` to `B` is replaced by those through `C`. -/
def pushEdges (E : Set (R3 × R3)) (A B C : R3) : Set (R3 × R3) :=
  insert (A, C) (insert (C, B) (E \ {(A, B)}))

/-- The segment from `A` to `B` of the filled segments can be pushed over the triangle `A B C`. -/
structure IsPush (E : Set (R3 × R3)) (S : Set (ℂ × ℂ)) (A B C : R3) : Prop where
  /-- The segment is one of the segments. -/
  mem : (A, B) ∈ E
  /-- The apex is on the right. -/
  area : area2 A B C < 0
  /-- The apex is above the start. -/
  lt_apex : A 2 < C 2
  /-- The apex is below the end. -/
  apex_lt : C 2 < B 2
  /-- The segments at the start rise. -/
  rises_left : Rises E A
  /-- The segments at the end rise. -/
  rises_right : Rises E B
  /-- The triangle meets the other segments only in its vertices `A`, `B`, at their ends. -/
  inter : ∀ X ∈ triangle A B C, ∀ e ∈ E, e ≠ (A, B) → X ∈ segment ℝ e.1 e.2 →
    (X = A ∨ X = B) ∧ (X = e.1 ∨ X = e.2)
  /-- Over the triangle near the start the surface is below the start. -/
  low : ∀ᶠ x in 𝓝 (lift A), x ∈ S → x.1 ∈ proj '' triangle A B C →
    x.1 ∉ proj '' segment ℝ A B → x.2.re < A 2
  /-- Over the triangle near the end the surface is above the end. -/
  high : ∀ᶠ x in 𝓝 (lift B), x ∈ S → x.1 ∈ proj '' triangle A B C →
    x.1 ∉ proj '' segment ℝ A B → B 2 < x.2.re

/-! ### Coordinates over the triangle -/

variable (A B C : R3)

/-- The weight of `A` of a point over the triangle. -/
def weightA (w : ℂ) : ℝ := area2 (drop (w, 0)) B C / area2 A B C

/-- The weight of `B` of a point over the triangle. -/
def weightB (w : ℂ) : ℝ := area2 A (drop (w, 0)) C / area2 A B C

/-- The weight of `C` of a point over the triangle. -/
def weightC (w : ℂ) : ℝ := area2 A B (drop (w, 0)) / area2 A B C

/-- The point of the plane of the triangle over `w`. -/
def planePoint (w : ℂ) : R3 := weightA A B C w • A + weightB A B C w • B + weightC A B C w • C

/-- A function that is positive inside the triangle and along `A B`, and zero on `A C`, `C B`. -/
def tent (X : R3) : ℝ := max 0 (min (weightA A B C (proj X)) (weightB A B C (proj X)))

theorem continuous_weights :
    Continuous (weightA A B C) ∧ Continuous (weightB A B C) ∧ Continuous (weightC A B C) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold weightA; simp only [area2, drop_zero, drop_one]; fun_prop
  · unfold weightB; simp only [area2, drop_zero, drop_one]; fun_prop
  · unfold weightC; simp only [area2, drop_zero, drop_one]; fun_prop

theorem continuous_planePoint : Continuous (planePoint A B C) := by
  obtain ⟨h1, h2, h3⟩ := continuous_weights A B C
  unfold planePoint
  fun_prop

theorem continuous_tent : Continuous (tent A B C) := by
  obtain ⟨h1, h2, -⟩ := continuous_weights A B C
  have := continuous_proj
  unfold tent
  fun_prop

variable {A B C}

theorem weight_sum (hΔ : area2 A B C ≠ 0) (w : ℂ) :
    weightA A B C w + weightB A B C w + weightC A B C w = 1 := by
  rw [weightA, weightB, weightC, ← add_div, ← add_div, div_eq_one_iff_eq hΔ]
  simp only [area2]
  ring

theorem proj_planePoint (hΔ : area2 A B C ≠ 0) (w : ℂ) : proj (planePoint A B C w) = w := by
  have key : ∀ i : Fin 3, planePoint A B C w i * area2 A B C = area2 (drop (w, 0)) B C * A i +
      area2 A (drop (w, 0)) C * B i + area2 A B (drop (w, 0)) * C i := fun i => by
    simp only [planePoint, weightA, weightB, weightC, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
  apply Complex.ext
  · refine mul_right_cancel₀ hΔ ((key 0).trans ?_)
    simp [area2]
    ring
  · refine mul_right_cancel₀ hΔ ((key 1).trans ?_)
    simp [area2]
    ring

theorem mem_triangle_facts (hΔ : area2 A B C ≠ 0) {X : R3} (hX : X ∈ triangle A B C) :
    0 ≤ weightA A B C (proj X) ∧ 0 ≤ weightB A B C (proj X) ∧ 0 ≤ weightC A B C (proj X) ∧
      planePoint A B C (proj X) = X := by
  obtain ⟨a, b, c, ha, hb, hc, hsum, rfl⟩ := hX
  set X := a • A + b • B + c • C with hXdef
  obtain ⟨h1, h2, h3⟩ := area2_of_mem_triangle hsum hXdef
  have hp : SameProj (drop (proj X, 0)) X := ⟨by simp [proj], by simp [proj]⟩
  have ea : weightA A B C (proj X) = a := by
    rw [weightA, area2_congr hp (.refl B) (.refl C), h2, mul_div_assoc, div_self hΔ, mul_one]
  have eb : weightB A B C (proj X) = b := by
    rw [weightB, area2_congr (.refl A) hp (.refl C), h3, mul_div_assoc, div_self hΔ, mul_one]
  have ec : weightC A B C (proj X) = c := by
    rw [weightC, area2_congr (.refl A) (.refl B) hp, h1, mul_div_assoc, div_self hΔ, mul_one]
  exact ⟨ea ▸ ha, eb ▸ hb, ec ▸ hc, by rw [planePoint, ea, eb, ec]⟩

theorem planePoint_mem_iff (hΔ : area2 A B C ≠ 0) (w : ℂ) :
    planePoint A B C w ∈ triangle A B C ↔
      0 ≤ weightA A B C w ∧ 0 ≤ weightB A B C w ∧ 0 ≤ weightC A B C w := by
  refine ⟨fun h => ?_, fun h => ⟨_, _, _, h.1, h.2.1, h.2.2, weight_sum hΔ w, rfl⟩⟩
  obtain ⟨h1, h2, h3, -⟩ := mem_triangle_facts hΔ h
  rw [proj_planePoint hΔ] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

theorem mem_segments_iff (hΔ : area2 A B C ≠ 0) {X : R3} (hX : X ∈ triangle A B C) :
    (X ∈ segment ℝ A B ↔ weightC A B C (proj X) = 0) ∧
      (X ∈ segment ℝ A C ↔ weightB A B C (proj X) = 0) ∧
      (X ∈ segment ℝ C B ↔ weightA A B C (proj X) = 0) := by
  obtain ⟨ha, hb, hc, hX'⟩ := mem_triangle_facts hΔ hX
  have hs := weight_sum hΔ (proj X)
  have hp : SameProj (drop (proj X, 0)) X := ⟨by simp [proj], by simp [proj]⟩
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [weightC, area2_congr (.refl A) (.refl B) hp, area2_eq_zero_of_mem_segment h, zero_div]
  · rw [← hX']
    exact ⟨_, _, ha, hb, by linarith, by simp [planePoint, h]⟩
  · rw [weightB, area2_congr (.refl A) hp (.refl C), area2_swap A C,
      area2_eq_zero_of_mem_segment h, neg_zero, zero_div]
  · rw [← hX']
    exact ⟨_, _, ha, hc, by linarith, by simp [planePoint, h]⟩
  · have e : area2 C B X = 0 := area2_eq_zero_of_mem_segment h
    rw [weightA, area2_congr hp (.refl B) (.refl C)]
    simp only [area2] at e ⊢
    rw [div_eq_zero_iff]
    left
    linarith
  · rw [← hX']
    exact ⟨_, _, hc, hb, by linarith, by simp [planePoint, h, add_comm]⟩

/-- The three half planes on the left of the sides, in the weights. -/
theorem mem_leftHalf_iff (hΔ : area2 A B C < 0) (w : ℂ) :
    (w ∈ leftHalf A B ↔ weightC A B C w ≤ 0) ∧ (w ∈ leftHalf A C ↔ 0 ≤ weightB A B C w) ∧
      (w ∈ leftHalf C B ↔ 0 ≤ weightA A B C w) := by
  simp only [leftHalf, Set.mem_ofPred_eq, weightA, weightB, weightC,
    div_le_iff_of_neg hΔ, le_div_iff_of_neg hΔ, zero_mul]
  refine ⟨trivial, ?_, ?_⟩
  · rw [area2_swap A C (drop (w, 0))]
    constructor <;> intro h <;> linarith
  · have e : area2 C B (drop (w, 0)) = -area2 (drop (w, 0)) B C := by simp [area2]; ring
    rw [e]
    constructor <;> intro h <;> linarith

/-! ### The pushed filling -/

variable {E : Set (R3 × R3)} {S : Set (ℂ × ℂ)}

namespace IsPush

theorem endpoints_ne (h : IsPush E S A B C) : A ≠ B ∧ A ≠ C ∧ C ≠ B :=
  ⟨fun e => absurd (e ▸ h.lt_apex.trans h.apex_lt) (lt_irrefl _),
    fun e => absurd (e ▸ h.lt_apex) (lt_irrefl _), fun e => absurd (e ▸ h.apex_lt) (lt_irrefl _)⟩

theorem height_lt (h : IsPush E S A B C) {X : R3} (hX : X ∈ triangle A B C) :
    (X ≠ A → A 2 < X 2) ∧ (X ≠ B → X 2 < B 2) := by
  obtain ⟨a, b, c, ha, hb, hc, hsum, rfl⟩ := hX
  have h1 := h.lt_apex
  have h2 := h.apex_lt
  constructor <;> intro hne
  · by_contra hle
    push Not at hle
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hle
    obtain rfl : a = 1 - b - c := by linarith
    have e1 : 0 ≤ b * (B 2 - A 2) := mul_nonneg hb (by linarith)
    have e2 : 0 ≤ c * (C 2 - A 2) := mul_nonneg hc (by linarith)
    obtain ⟨rfl, rfl⟩ : b = 0 ∧ c = 0 := ⟨(mul_eq_zero.1 (le_antisymm (by linarith) e1)).resolve_right
      (by linarith), (mul_eq_zero.1 (le_antisymm (by linarith) e2)).resolve_right (by linarith)⟩
    exact hne (by simp)
  · by_contra hle
    push Not at hle
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hle
    obtain rfl : b = 1 - a - c := by linarith
    have e1 : 0 ≤ a * (B 2 - A 2) := mul_nonneg ha (by linarith)
    have e2 : 0 ≤ c * (B 2 - C 2) := mul_nonneg hc (by linarith)
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ c = 0 := ⟨(mul_eq_zero.1 (le_antisymm (by linarith) e1)).resolve_right
      (by linarith), (mul_eq_zero.1 (le_antisymm (by linarith) e2)).resolve_right (by linarith)⟩
    exact hne (by simp)

/-- **A push.**  The pushed segments have a filling whose points are either over points of the
old one, not lower in the fourth coordinate, or over the triangle. -/
theorem exists_filling (h : IsPush E S A B C) (hS : IsFilling E S) :
    ∃ S', IsFilling (pushEdges E A B C) S' ∧ ∀ y ∈ S',
      (∃ x ∈ S, x.1 = y.1 ∧ x.2.re = y.2.re ∧ x.2.im ≤ y.2.im) ∨ drop y ∈ triangle A B C := by
  classical
  have hΔ := h.area.ne
  obtain ⟨hAB, hAC, hCB⟩ := h.endpoints_ne
  set T := triangle A B C
  have hTc : IsCompact T := isCompact_triangle A B C
  have hseg : segment ℝ A B ⊆ T := segment_subset_triangle A B C
  have hAT : A ∈ T := hseg (left_mem_segment ℝ A B)
  have hBT : B ∈ T := hseg (right_mem_segment ℝ A B)
  set R : Set R3 := {A, B} ∪ carrier (E \ {(A, B)})
  have hRc : IsClosed R :=
    ((Set.toFinite {A, B}).isClosed).union (isCompact_carrier (hS.finite.sdiff)).isClosed
  have hRne : R.Nonempty := ⟨A, Or.inl (Or.inl rfl)⟩
  have hTR : ∀ X ∈ T, X ∈ R → X = A ∨ X = B := by
    rintro X hX (hX' | hX')
    · exact hX'
    · obtain ⟨e, he, hXe⟩ := mem_carrier.1 hX'
      exact (h.inter X hX e he.1 he.2 hXe).1
  -- the function by which the old surface is raised
  set g := tent A B C with hg_def
  have hg : Continuous g := continuous_tent A B C
  have hg0 : ∀ X, 0 ≤ g X := fun X => le_max_left _ _
  have hgT : ∀ X ∈ T, (g X = 0 ↔ X ∈ segment ℝ A C ∨ X ∈ segment ℝ C B) := fun X hX => by
    obtain ⟨ha, hb, -, -⟩ := mem_triangle_facts hΔ hX
    rw [(mem_segments_iff hΔ hX).2.1, (mem_segments_iff hΔ hX).2.2, hg_def, tent,
      max_eq_right (le_min ha hb)]
    constructor
    · intro h0
      rcases min_choice (weightA A B C (proj X)) (weightB A B C (proj X)) with hc | hc <;>
        rw [hc] at h0
      · exact Or.inr h0
      · exact Or.inl h0
    · rintro (h0 | h0) <;> rw [h0]
      · exact min_eq_right ha
      · exact min_eq_left hb
  have hgA : g A = 0 := (hgT A hAT).2 (Or.inl (left_mem_segment ℝ A C))
  have hgB : g B = 0 := (hgT B hBT).2 (Or.inr (right_mem_segment ℝ C B))
  let φ : R3 → ℝ := fun X =>
    g X * (Metric.infDist X R / (Metric.infDist X R + Metric.infDist X T))
  have hφ0 : ∀ X, 0 ≤ φ X := fun X => mul_nonneg (hg0 X)
    (div_nonneg Metric.infDist_nonneg (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg))
  have hφg : ∀ X, φ X ≤ g X := fun X =>
    mul_le_of_le_one_right (hg0 X) (div_le_one_of_le₀ (le_add_of_nonneg_right Metric.infDist_nonneg)
      (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg))
  have hzero : ∀ X, Metric.infDist X R + Metric.infDist X T = 0 → g X = 0 := fun X h0 => by
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg Metric.infDist_nonneg Metric.infDist_nonneg).1 h0
    rcases hTR X ((hTc.isClosed.mem_iff_infDist_zero ⟨A, hAT⟩).2 h2)
      ((hRc.mem_iff_infDist_zero hRne).2 h1) with rfl | rfl
    · exact hgA
    · exact hgB
  have hφR : ∀ X ∈ R, φ X = 0 := fun X hX => by
    simp [φ, Metric.infDist_zero_of_mem hX]
  have hφT : ∀ X ∈ T, φ X = g X := fun X hX => by
    by_cases h0 : Metric.infDist X R = 0
    · have : g X = 0 := hzero X (by rw [h0, Metric.infDist_zero_of_mem hX, add_zero])
      simp [φ, this]
    · simp [φ, Metric.infDist_zero_of_mem hX, div_self h0]
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun X => by
    by_cases h0 : Metric.infDist X R + Metric.infDist X T = 0
    · have hgX := hzero X h0
      have hφX : φ X = 0 := le_antisymm (hgX ▸ hφg X) (hφ0 X)
      rw [ContinuousAt, hφX]
      exact squeeze_zero hφ0 hφg (hgX ▸ hg.tendsto X)
    · exact hg.continuousAt.mul ((Metric.continuous_infDist_pt R).continuousAt.div
        ((Metric.continuous_infDist_pt R).add (Metric.continuous_infDist_pt T)).continuousAt h0)
  -- the two parts of the new surface
  let τ : R3 → ℂ × ℂ := fun X => shear g (lift X)
  have hτc : Continuous τ := (continuous_shear hg).comp continuous_lift
  have hτd : ∀ X, drop (τ X) = X := fun X => by simp [τ]
  have hτim : ∀ X, (τ X).2.im = g X := fun X => by simp [τ]
  have hτ1 : ∀ X, (τ X).1 = proj X := fun X => rfl
  set Old := shear φ '' S
  set New := τ '' T
  have hOc : IsClosed Old := (hS.isCompact.image (continuous_shear hφc)).isClosed
  have hNc : IsClosed New := (hTc.image hτc).isClosed
  have hOld : ∀ {y}, y ∉ New → ∀ᶠ z in 𝓝 y, z ∈ Old ↔ z ∈ Old ∪ New := fun hy => by
    filter_upwards [hNc.isOpen_compl.mem_nhds hy] with z hz
    exact ⟨Or.inl, fun h' => h'.resolve_right hz⟩
  have hNew : ∀ {y}, y ∉ Old → ∀ᶠ z in 𝓝 y, z ∈ New ↔ z ∈ Old ∪ New := fun hy => by
    filter_upwards [hOc.isOpen_compl.mem_nhds hy] with z hz
    exact ⟨Or.inr, fun h' => h'.resolve_left hz⟩
  have hmeet : ∀ X ∈ T, τ X ∈ Old → X ∈ segment ℝ A B := by
    rintro X hX ⟨x, hx, hxy⟩
    have hdX : drop x = X := by rw [← drop_shear (φ := φ), hxy, hτd]
    have him : x.2.im = 0 := by
      have := congrArg (fun z : ℂ × ℂ => z.2.im) hxy
      rw [shear_im, hτim, hdX, hφT X hX] at this
      linarith
    obtain ⟨e, he, hXe⟩ := mem_carrier.1 (hdX ▸ hS.drop_mem hx him)
    by_cases heq : e = (A, B)
    · subst heq
      exact hXe
    · rcases (h.inter X hX e he heq hXe).1 with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
  have hseam : ∀ X ∈ segment ℝ A B, τ X = shear φ (lift X) ∧ lift X ∈ S := fun X hX =>
    ⟨Prod.ext rfl (Complex.ext (by simp [τ]) (by simp [τ, hφT X (hseg hX)])),
      hS.lift_mem (mem_carrier.2 ⟨_, h.mem, hX⟩)⟩
  -- a sheet of the triangle
  have hnewSheet : ∀ X ∈ T, ∀ H : Set ℂ, ∀ U ∈ 𝓝 (proj X),
      (∀ w ∈ U, planePoint A B C w ∈ T ↔ w ∈ H) → SheetAt New (τ X) H := by
    intro X hX H U hU hUH
    refine ⟨fun w => (τ (planePoint A B C w)).2, U, hU, Set.univ, univ_mem,
      (continuous_snd.comp (hτc.comp (continuous_planePoint A B C))).continuousOn, ?_,
      fun w hw p _ => ⟨?_, ?_⟩⟩
    · show (τ (planePoint A B C (proj X))).2 = _
      rw [(mem_triangle_facts hΔ hX).2.2.2]
    · rintro ⟨Y, hY, hYw⟩
      obtain rfl : proj Y = w := (hτ1 Y).symm.trans (congrArg Prod.fst hYw)
      have e := (mem_triangle_facts hΔ hY).2.2.2
      refine ⟨(hUH _ hw).1 (by rwa [e]), ?_⟩
      show p = (τ (planePoint A B C (proj Y))).2
      rw [e, hYw]
    · rintro ⟨hwH, rfl⟩
      exact ⟨_, (hUH w hw).2 hwH, Prod.ext ((hτ1 _).trans (proj_planePoint hΔ w)) rfl⟩
  obtain ⟨hcA, hcB, hcC⟩ := continuous_weights A B C
  -- inner points
  have hinner : ∀ y ∈ Old ∪ New, 0 < y.2.im → SheetAt (Old ∪ New) y Set.univ ∨
      ∃ x ∈ S, 0 < x.2.im ∧ shear φ x = y ∧ y ∉ New := by
    intro y hy hpos
    by_cases hyN : y ∈ New
    · obtain ⟨X, hX, rfl⟩ := hyN
      left
      rw [hτim] at hpos
      obtain ⟨ha, hb, hc, hXe⟩ := mem_triangle_facts hΔ hX
      obtain ⟨hsAB, hsAC, hsCB⟩ := mem_segments_iff hΔ hX
      have ha' : 0 < weightA A B C (proj X) :=
        ha.lt_of_ne fun e => hpos.ne' ((hgT X hX).2 (Or.inr (hsCB.2 e.symm)))
      have hb' : 0 < weightB A B C (proj X) :=
        hb.lt_of_ne fun e => hpos.ne' ((hgT X hX).2 (Or.inl (hsAC.2 e.symm)))
      have hpos' : ∀ᶠ w in 𝓝 (proj X), 0 < weightA A B C w ∧ 0 < weightB A B C w :=
        (continuousAt_const.eventually_lt hcA.continuousAt ha').and
          (continuousAt_const.eventually_lt hcB.continuousAt hb')
      rcases hc.eq_or_lt with hc0 | hc0
      · -- the seam
        have hXAB := hsAB.2 hc0.symm
        have hXopen : X ∈ openSegment ℝ A B :=
          mem_openSegment_of_ne_left_right
            (fun e => hpos.ne' (e.symm ▸ hgA)) (fun e => hpos.ne' (e.symm ▸ hgB)) hXAB
        have hold : SheetAt Old (τ X) (leftHalf A B) := by
          rw [(hseam X hXAB).1]
          exact (hS.edge _ h.mem X hXopen).shear hφc
        have hnew : SheetAt New (τ X) {w | 0 ≤ weightC A B C w} :=
          hnewSheet X hX _ _ hpos' fun w hw =>
            (planePoint_mem_iff hΔ w).trans
              ⟨fun h' => h'.2.2, fun h' => ⟨hw.1.le, hw.2.le, h'⟩⟩
        refine hold.union hnew ?_ (isClosed_le continuous_const hcC) ?_ ?_
        · rw [show leftHalf A B = {w | weightC A B C w ≤ 0} from
            Set.ext fun w => (mem_leftHalf_iff h.area w).1]
          exact isClosed_le hcC continuous_const
        · exact Eventually.of_forall fun w =>
            (le_total (weightC A B C w) 0).imp (mem_leftHalf_iff h.area w).1.2 id
        · obtain ⟨N, hN, hinj⟩ := hold.exists_injective
          have hcl : ∀ᶠ z in 𝓝 (τ X), τ (planePoint A B C z.1) ∈ N := by
            refine (hτc.comp ((continuous_planePoint A B C).comp continuous_fst)).continuousAt
              |>.preimage_mem_nhds ?_
            simpa [Function.comp, hτ1, hXe] using hN
          filter_upwards [hcl, hN, continuous_fst.continuousAt.eventually hpos'] with z hz hzN hz'
            hzH
          have h0 : weightC A B C z.1 = 0 :=
            le_antisymm ((mem_leftHalf_iff h.area _).1.1 hzH.1) hzH.2
          have hY : planePoint A B C z.1 ∈ T :=
            (planePoint_mem_iff hΔ _).2 ⟨hz'.1.le, hz'.2.le, h0.ge⟩
          have hYs : planePoint A B C z.1 ∈ segment ℝ A B :=
            (mem_segments_iff hΔ hY).1.2 (by rwa [proj_planePoint hΔ])
          have hYold : τ (planePoint A B C z.1) ∈ Old :=
            ⟨_, (hseam _ hYs).2, (hseam _ hYs).1.symm⟩
          have hfst : (τ (planePoint A B C z.1)).1 = z.1 := (hτ1 _).trans (proj_planePoint hΔ _)
          have hτz : τ (planePoint A B C z.1) = (z.1, (τ (planePoint A B C z.1)).2) :=
            Prod.ext hfst rfl
          constructor
          · intro hzO
            refine ⟨_, hY, Prod.ext hfst ?_⟩
            exact (hinj z.1 z.2 _ hzO hzN (hτz ▸ hYold) (hτz ▸ hz)).symm
          · rintro ⟨Y, hY', rfl⟩
            rw [hτ1, (mem_triangle_facts hΔ hY').2.2.2] at hYold
            exact hYold
      · -- inside the triangle
        have hnot : τ X ∉ Old := fun hO => hc0.ne' (hsAB.1 (hmeet X hX hO))
        refine (hnewSheet X hX Set.univ _ (hpos'.and
          (continuousAt_const.eventually_lt hcC.continuousAt hc0)) fun w hw => ?_).congr (hNew hnot)
        exact iff_of_true ((planePoint_mem_iff hΔ w).2 ⟨hw.1.1.le, hw.1.2.le, hw.2.le⟩) trivial
    · obtain ⟨x, hx, rfl⟩ := hy.resolve_right hyN
      rcases (hS.im_nonneg x hx).eq_or_lt with h0 | h0
      · exfalso
        rw [shear_im, ← h0, zero_add] at hpos
        obtain ⟨e, he, hXe⟩ := mem_carrier.1 (hS.drop_mem hx h0.symm)
        by_cases heq : e = (A, B)
        · subst heq
          exact hyN ⟨drop x, hseg hXe, by rw [(hseam _ hXe).1, lift_drop h0.symm]⟩
        · exact hpos.ne' (hφR _ (Or.inr (mem_carrier.2 ⟨e, ⟨he, heq⟩, hXe⟩)))
      · exact Or.inr ⟨x, hx, h0, rfl, hyN⟩
  -- the old segments away from the triangle
  have hfixed : ∀ X ∈ R, shear φ (lift X) = lift X := fun X hX =>
    Prod.ext rfl (Complex.ext (by simp) (by simp [hφR X hX]))
  have hnotNew : ∀ X, X ∉ T → lift X ∉ New := fun X hX ⟨Y, hY, hYX⟩ => hX <| by
    have := congrArg drop hYX
    rw [hτd, drop_lift] at this
    exact this ▸ hY
  have hRold : ∀ e ∈ E, e ≠ (A, B) → segment ℝ e.1 e.2 ⊆ R := fun e he hne X hX =>
    Or.inr (mem_carrier.2 ⟨e, ⟨he, hne⟩, hX⟩)
  have hrises : ∀ v, Rises E v → Rises (pushEdges E A B C) v := by
    intro v hv e he hev
    rcases Set.mem_insert_iff.1 he with rfl | he
    · exact h.lt_apex
    rcases Set.mem_insert_iff.1 he with rfl | he
    · exact h.apex_lt
    · exact hv e he.1 hev
  refine ⟨Old ∪ New, ⟨((hS.finite.sdiff).insert _).insert _,
    (hS.isCompact.image (continuous_shear hφc)).union (hTc.image hτc), ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro y (⟨x, hx, rfl⟩ | ⟨X, -, rfl⟩)
    · rw [shear_im]
      linarith [hS.im_nonneg x hx, hφ0 (drop x)]
    · rw [hτim]
      exact hg0 X
  · -- the boundary
    apply Set.eq_of_subset_of_subset
    · rintro y ⟨hy, hy0⟩
      suffices hd : drop y ∈ carrier (pushEdges E A B C) from ⟨_, hd, lift_drop hy0⟩
      rcases hy with ⟨x, hx, rfl⟩ | ⟨X, hX, rfl⟩
      · rw [shear_im] at hy0
        obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (hS.im_nonneg x hx) (hφ0 _)).1 hy0
        obtain ⟨e, he, hXe⟩ := mem_carrier.1 (hS.drop_mem hx h1)
        rw [drop_shear]
        by_cases heq : e = (A, B)
        · subst heq
          rw [hφT _ (hseg hXe)] at h2
          rcases (hgT _ (hseg hXe)).1 h2 with h' | h'
          · exact mem_carrier.2 ⟨(A, C), Or.inl rfl, h'⟩
          · exact mem_carrier.2 ⟨(C, B), Or.inr (Or.inl rfl), h'⟩
        · exact mem_carrier.2 ⟨e, Or.inr (Or.inr ⟨he, heq⟩), hXe⟩
      · rw [hτim] at hy0
        rw [hτd]
        rcases (hgT X hX).1 hy0 with h' | h'
        · exact mem_carrier.2 ⟨(A, C), Or.inl rfl, h'⟩
        · exact mem_carrier.2 ⟨(C, B), Or.inr (Or.inl rfl), h'⟩
    · rintro _ ⟨X, hX, rfl⟩
      obtain ⟨e, he, hXe⟩ := mem_carrier.1 hX
      refine ⟨?_, lift_snd_im X⟩
      have hside : X ∈ T → g X = 0 → lift X ∈ Old ∪ New := fun hXT h0 =>
        Or.inr ⟨X, hXT, Prod.ext rfl (Complex.ext (by simp [τ]) (by simp [τ, h0]))⟩
      rcases Set.mem_insert_iff.1 he with rfl | he
      · exact hside (segment_left_subset_triangle A B C hXe)
          ((hgT X (segment_left_subset_triangle A B C hXe)).2 (Or.inl hXe))
      rcases Set.mem_insert_iff.1 he with rfl | he
      · exact hside (segment_right_subset_triangle A B C hXe)
          ((hgT X (segment_right_subset_triangle A B C hXe)).2 (Or.inr hXe))
      · exact Or.inl ⟨_, hS.lift_mem (mem_carrier.2 ⟨e, he.1, hXe⟩),
          hfixed X (hRold e he.1 he.2 hXe)⟩
  · -- inner points
    intro y hy hpos
    rcases hinner y hy hpos with hs | ⟨x, hx, hx0, rfl, hyN⟩
    · exact Or.inl hs
    · exact (hS.inner x hx hx0).imp (fun hs => (hs.shear hφc).congr (hOld hyN))
        fun hb => (hb.shear hφc).congr (hOld hyN)
  · refine (hS.finite_branch.image (shear φ)).subset ?_
    rintro y ⟨hy, hpos, hns⟩
    rcases hinner y hy hpos with hs | ⟨x, hx, hx0, rfl, hyN⟩
    · exact absurd hs hns
    · exact ⟨x, ⟨hx, hx0, fun hs => hns ((hs.shear hφc).congr (hOld hyN))⟩, rfl⟩
  · -- the segments
    intro e he X hX
    have hXs := openSegment_subset_segment ℝ _ _ hX
    have hside : ∀ (H : Set ℂ) (U : Set ℂ), X ∈ T → X ∉ segment ℝ A B → g X = 0 →
        U ∈ 𝓝 (proj X) → (∀ w ∈ U, planePoint A B C w ∈ T ↔ w ∈ H) →
        SheetAt (Old ∪ New) (lift X) H := by
      intro H U hXT hnAB h0 hU hUH
      have e : τ X = lift X := Prod.ext rfl (Complex.ext (by simp [τ]) (by simp [τ, h0]))
      have := (hnewSheet X hXT H U hU hUH).congr (hNew fun hO => hnAB (hmeet X hXT hO))
      rwa [e] at this
    rcases Set.mem_insert_iff.1 he with rfl | he
    · have hXT := segment_left_subset_triangle A B C hXs
      obtain ⟨s, hs0, hs1, hXe⟩ := mem_openSegment_iff.1 hX
      obtain ⟨h1, -, h3⟩ := area2_of_mem_triangle (A := A) (B := B) (C := C) (p := X)
        (a := 1 - s) (b := 0) (c := s) (by ring) (by rw [hXe]; module)
      have hp : SameProj (drop (proj X, 0)) X := ⟨by simp [proj], by simp [proj]⟩
      have hwc : weightC A B C (proj X) = s := by
        rw [weightC, area2_congr (.refl A) (.refl B) hp, h1, mul_div_assoc, div_self hΔ, mul_one]
      have hwb : weightB A B C (proj X) = 0 := (mem_segments_iff hΔ hXT).2.1.1 hXs
      have hwa : 0 < weightA A B C (proj X) := by linarith [weight_sum hΔ (proj X)]
      refine hside _ _ hXT (fun hAB' => hs0.ne' (hwc ▸ (mem_segments_iff hΔ hXT).1.1 hAB'))
        ((hgT X hXT).2 (Or.inl hXs)) ((continuousAt_const.eventually_lt hcA.continuousAt hwa).and
          (continuousAt_const.eventually_lt hcC.continuousAt (hwc.symm ▸ hs0))) fun w hw => ?_
      rw [planePoint_mem_iff hΔ, (mem_leftHalf_iff h.area w).2.1]
      exact ⟨fun h' => h'.2.1, fun h' => ⟨hw.1.le, h', hw.2.le⟩⟩
    rcases Set.mem_insert_iff.1 he with rfl | he
    · have hXT := segment_right_subset_triangle A B C hXs
      obtain ⟨s, hs0, hs1, hXe⟩ := mem_openSegment_iff.1 hX
      obtain ⟨h1, -, h3⟩ := area2_of_mem_triangle (A := A) (B := B) (C := C) (p := X)
        (a := 0) (b := s) (c := 1 - s) (by ring) (by rw [hXe]; module)
      have hp : SameProj (drop (proj X, 0)) X := ⟨by simp [proj], by simp [proj]⟩
      have hwc : weightC A B C (proj X) = 1 - s := by
        rw [weightC, area2_congr (.refl A) (.refl B) hp, h1, mul_div_assoc, div_self hΔ, mul_one]
      have hwb : weightB A B C (proj X) = s := by
        rw [weightB, area2_congr (.refl A) hp (.refl C), h3, mul_div_assoc, div_self hΔ, mul_one]
      refine hside _ _ hXT (fun hAB' => by linarith [(mem_segments_iff hΔ hXT).1.1 hAB'])
        ((hgT X hXT).2 (Or.inr hXs)) ((continuousAt_const.eventually_lt hcB.continuousAt
          (hwb.symm ▸ hs0)).and (continuousAt_const.eventually_lt hcC.continuousAt
          (hwc.symm ▸ sub_pos.2 hs1))) fun w hw => ?_
      rw [planePoint_mem_iff hΔ, (mem_leftHalf_iff h.area w).2.2]
      exact ⟨fun h' => h'.1, fun h' => ⟨h', hw.1.le, hw.2.le⟩⟩
    · have hXT : X ∉ T := fun hXT => by
        obtain ⟨h1, h2⟩ := h.inter X hXT e he.1 he.2 hXs
        have hne : e.1 ≠ e.2 := fun heq => by
          rw [heq, openSegment_same, Set.mem_singleton_iff] at hX
          rcases h1 with h1 | h1 <;> subst h1
          · exact absurd (h.rises_left e he.1 (Or.inr hX.symm)) (by rw [heq]; exact lt_irrefl _)
          · exact absurd (h.rises_right e he.1 (Or.inr hX.symm)) (by rw [heq]; exact lt_irrefl _)
        rcases h2 with h2 | h2 <;> subst h2
        · exact hne (left_mem_openSegment_iff.1 hX)
        · exact hne (right_mem_openSegment_iff.1 hX)
      have := ((hS.edge e he.1 X hX).shear hφc).congr
        (hOld (by rw [hfixed X (hRold e he.1 he.2 hXs)]; exact hnotNew X hXT))
      rwa [hfixed X (hRold e he.1 he.2 hXs)] at this
  · -- the vertices
    have hend : ∀ v, (v = A ∨ v = B) → GermAt (Old ∪ New) (pushEdges E A B C) v := by
      intro v hv
      obtain ⟨hvR, hrv, s, hs, hTs, hside⟩ : v ∈ R ∧ Rises E v ∧ ∃ s : ℝ, s * s = 1 ∧
          (∀ X ∈ T, X ≠ v → 0 < (X 2 - v 2) * s) ∧ ∀ᶠ x in 𝓝 (lift v), x ∈ S →
            x.1 ∈ proj '' T → x.1 ∉ proj '' segment ℝ A B → (x.2.re - v 2) * s < 0 := by
        rcases hv with rfl | rfl
        · refine ⟨Or.inl (Or.inl rfl), h.rises_left, 1, one_mul 1, fun X hX hne => ?_, ?_⟩
          · linarith [(h.height_lt hX).1 hne]
          · filter_upwards [h.low] with x hx h1 h2 h3
            linarith [hx h1 h2 h3]
        · refine ⟨Or.inl (Or.inr rfl), h.rises_right, -1, by norm_num, fun X hX hne => ?_, ?_⟩
          · linarith [(h.height_lt hX).2 hne]
          · filter_upwards [h.high] with x hx h1 h2 h3
            linarith [hx h1 h2 h3]
      obtain ⟨N, hN, hgerm⟩ := hS.germ (A, B) h.mem v hv
      have hback : Filling.shear (-φ) (lift v) = lift v := by
        conv_lhs => rw [← hfixed v hvR, shear_neg_shear]
      have hM : ∀ᶠ y in 𝓝 (lift v), shear (-φ) y ∈ N ∧ lift (drop y) ∈ N ∧
          (shear (-φ) y ∈ S → y.1 ∈ proj '' T → y.1 ∉ proj '' segment ℝ A B →
            (y.2.re - v 2) * s < 0) := by
        have h1 : ∀ᶠ y in 𝓝 (lift v), shear (-φ) y ∈ N :=
          (continuous_shear hφc.neg).continuousAt.preimage_mem_nhds (hback.symm ▸ hN)
        have h2 : ∀ᶠ y in 𝓝 (lift v), lift (drop y) ∈ N :=
          (continuous_lift.comp continuous_drop).continuousAt.preimage_mem_nhds
            (by simpa [Function.comp] using hN)
        have h3 := (continuous_shear hφc.neg).continuousAt.eventually
          (show ∀ᶠ x in 𝓝 (shear (-φ) (lift v)), _ from hback.symm ▸ hside)
        filter_upwards [h1, h2, h3] with y g1 g2 g3
        exact ⟨g1, g2, fun a b c => by simpa using g3 a (by simpa using b) (by simpa using c)⟩
      obtain ⟨M, hM, hMy⟩ := eventually_iff_exists_mem.1 hM
      refine ⟨M, hM, fun w p p' hp hpM hp' hpM' hne => ⟨?_, hrises v hrv⟩⟩
      -- a point near the vertex is old, or on the far side over the triangle
      have hcase : ∀ q, (w, q) ∈ Old ∪ New → (w, q) ∈ M →
          ((∃ x ∈ S, x ∈ N ∧ shear φ x = (w, q)) ∧
            (w ∈ proj '' T → w ∉ proj '' segment ℝ A B → (q.re - v 2) * s < 0)) ∨
          (∃ X ∈ T, τ X = (w, q) ∧ X ∉ segment ℝ A B ∧ 0 < (q.re - v 2) * s ∧
            w ∈ proj '' T ∧ w ∉ proj '' segment ℝ A B) := by
        intro q hq hqM
        obtain ⟨g1, g2, g3⟩ := hMy _ hqM
        by_cases hO : (w, q) ∈ Old
        · exact Or.inl ⟨⟨_, mem_image_shear.1 hO, g1, shear_shear_neg _⟩, g3 (mem_image_shear.1 hO)⟩
        · obtain ⟨X, hX, hXq⟩ := hq.resolve_left hO
          have hXAB : X ∉ segment ℝ A B := fun hXs =>
            hO ⟨_, (hseam X hXs).2, (hseam X hXs).1.symm.trans hXq⟩
          have hX2 : X 2 = q.re := by
            have := congrArg (fun z : ℂ × ℂ => z.2.re) hXq
            simpa [τ] using this
          have hw : proj X = w := congrArg Prod.fst hXq
          refine Or.inr ⟨X, hX, hXq, hXAB, hX2 ▸ hTs X hX ?_, ⟨X, hX, hw⟩, ?_⟩
          · rintro rfl
            rcases hv with rfl | rfl
            · exact hXAB (left_mem_segment ℝ _ _)
            · exact hXAB (right_mem_segment ℝ _ _)
          · rintro ⟨Y, hY, hYw⟩
            apply hXAB
            rwa [← (mem_triangle_facts hΔ hX).2.2.2, hw, ← hYw,
              (mem_triangle_facts hΔ (hseg hY)).2.2.2]
      have hprod : ∀ a b : ℝ, a * s < 0 → 0 < b * s → a * b < 0 := fun a b h1 h2 => by
        have := mul_neg_of_neg_of_pos h1 h2
        nlinarith
      rcases hcase p hp hpM with ⟨⟨x, hx, hxN, hxp⟩, hneg⟩ | ⟨X, hX, hXp, -, hpos, hwT, hwAB⟩ <;>
        rcases hcase p' hp' hpM' with
          ⟨⟨x', hx', hxN', hxp'⟩, hneg'⟩ | ⟨X', hX', hXp', -, hpos', hwT', hwAB'⟩
      · obtain ⟨ex, ex'⟩ : x.2.re = p.re ∧ x'.2.re = p'.re :=
          ⟨by simpa using congrArg (fun z : ℂ × ℂ => z.2.re) hxp,
            by simpa using congrArg (fun z : ℂ × ℂ => z.2.re) hxp'⟩
        have hw : x.1 = w ∧ x'.1 = w := ⟨congrArg Prod.fst hxp, congrArg Prod.fst hxp'⟩
        obtain ⟨a, u⟩ := x
        obtain ⟨a', u'⟩ := x'
        obtain ⟨rfl, rfl⟩ := hw
        have huu : u ≠ u' := fun e => hne <| by
          subst e
          exact congrArg Prod.snd (hxp.symm.trans hxp')
        have := (hgerm _ u u' hx hxN hx' hxN' huu).1
        simp only at ex ex'
        rwa [ex, ex'] at this
      · exact hprod _ _ (hneg hwT' hwAB') hpos'
      · rw [mul_comm]
        exact hprod _ _ (hneg' hwT hwAB) hpos
      · exfalso
        have : X = X' := by
          rw [← (mem_triangle_facts hΔ hX).2.2.2, ← (mem_triangle_facts hΔ hX').2.2.2,
            ← hτ1, ← hτ1, hXp, hXp']
        subst this
        exact hne (congrArg Prod.snd (hXp.symm.trans hXp'))
    have hC : GermAt (Old ∪ New) (pushEdges E A B C) C := by
      have hCT : C ∈ T := segment_left_subset_triangle A B C (right_mem_segment ℝ A C)
      have hgC : g C = 0 := (hgT C hCT).2 (Or.inl (right_mem_segment ℝ A C))
      have e : τ C = lift C := Prod.ext rfl (Complex.ext (by simp [τ]) (by simp [τ, hgC]))
      have hnot : lift C ∉ Old := fun hO => by
        have hCAB := hmeet C hCT (e.symm ▸ hO)
        exact hΔ (area2_eq_zero_of_mem_segment hCAB)
      refine ⟨Oldᶜ, hOc.isOpen_compl.mem_nhds hnot, fun w p p' hp hpN hp' hpN' hne => ?_⟩
      obtain ⟨X, hX, hXp⟩ := hp.resolve_left hpN
      obtain ⟨X', hX', hXp'⟩ := hp'.resolve_left hpN'
      have : X = X' := by
        rw [← (mem_triangle_facts hΔ hX).2.2.2, ← (mem_triangle_facts hΔ hX').2.2.2, ← hτ1,
          ← hτ1, hXp, hXp']
      subst this
      exact absurd (congrArg Prod.snd (hXp.symm.trans hXp')) hne
    intro e he v hv
    rcases Set.mem_insert_iff.1 he with rfl | he
    · rcases hv with rfl | rfl
      · exact hend _ (Or.inl rfl)
      · exact hC
    rcases Set.mem_insert_iff.1 he with rfl | he
    · rcases hv with rfl | rfl
      · exact hC
      · exact hend _ (Or.inr rfl)
    have hvs : v ∈ segment ℝ e.1 e.2 := by
      rcases hv with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
    by_cases hvT : v ∈ T
    · exact hend v (h.inter v hvT e he.1 he.2 hvs).1
    obtain ⟨N, hN, hgerm⟩ := hS.germ e he.1 v hv
    have hfx := hfixed v (hRold e he.1 he.2 hvs)
    have hback : Filling.shear (-φ) (lift v) = lift v := by
      conv_lhs => rw [← hfx, shear_neg_shear]
    refine ⟨shear (-φ) ⁻¹' N ∩ Newᶜ, inter_mem
      ((continuous_shear hφc.neg).continuousAt.preimage_mem_nhds (hback.symm ▸ hN))
      (hNc.isOpen_compl.mem_nhds (hnotNew v hvT)), fun w p p' hp hpN hp' hpN' hne => ?_⟩
    have h1 := mem_image_shear.1 (hp.resolve_right hpN.2)
    have h2 := mem_image_shear.1 (hp'.resolve_right hpN'.2)
    obtain ⟨h3, h4⟩ := hgerm w (Filling.shear (-φ) (w, p)).2 (Filling.shear (-φ) (w, p')).2 h1
      hpN.1 h2 hpN'.1 fun e' => hne <| by
        have e'' : Filling.shear (-φ) (w, p) = Filling.shear (-φ) (w, p') := Prod.ext rfl e'
        exact congrArg Prod.snd (shear_injective e'')
    exact ⟨by simpa using h3, hrises v h4⟩
  · rintro y (⟨x, hx, rfl⟩ | ⟨X, hX, rfl⟩)
    · exact Or.inl ⟨x, hx, rfl, (shear_re x).symm, by rw [shear_im]; linarith [hφ0 (drop x)]⟩
    · exact Or.inr (by rwa [hτd])

end IsPush

end Knot.Filling
