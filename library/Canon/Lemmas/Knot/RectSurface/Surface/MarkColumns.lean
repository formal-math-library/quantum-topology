/-
Lemmas only: the marks of one column and of one row of the doubled lines of a spine.
-/
import Canon.Lemmas.Knot.RectSurface.Surface.TileLines

/-!
# Columns and rows of marks

The column of a point determines its line and its side, and on a line through a vertex its side of
the vertex; so it is locally constant.  A column holds at most two marks, and two different marks
of a column have their rows on different lines.  The same holds for rows.

* `Knot.SpineModel.IsColumn.of_isPreconnected`, `Knot.SpineModel.IsRow.of_isPreconnected`.
* `Knot.SpineModel.IsRectilinear.column_two`, `Knot.SpineModel.IsRectilinear.row_two`: at most
  two marks.
* `Knot.SpineModel.IsRectilinear.column_lines_ne`, `Knot.SpineModel.IsRectilinear.row_lines_ne`:
  two marks are on different lines.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Real Topology

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ} {d : SpineData} {r : ℕ → Rail} {η : ℝ} {k : ℕ}

theorem offsetX_eq_imp {c : Prop} {s s' sy sy' : Bool}
    (he : offsetX c s sy = offsetX c s' sy') : s = s' ∧ (c → sy = sy') := by
  simp only [offsetX] at he
  by_cases hc : c <;> cases s <;> cases s' <;> cases sy <;> cases sy' <;> simp [hc] at he ⊢ <;>
    norm_num at he

theorem offsetY_eq_imp {c : Prop} {s s' sx sx' : Bool}
    (he : offsetY c sx s = offsetY c sx' s') : s = s' ∧ (c → sx = sx') := by
  simp only [offsetY] at he
  by_cases hc : c <;> cases s <;> cases s' <;> cases sx <;> cases sx' <;> simp [hc] at he ⊢ <;>
    norm_num at he

theorem jointSide_jointSide (k : ℕ) (i : ℤ) (s : Bool) :
    jointSide d r k i (jointSide d r k i s) = s := by
  unfold jointSide
  split_ifs <;> simp

open scoped Classical in
theorem IsColumn.exists_rep (hη : IsGap g r η) (h : IsRectilinear g a δ d r)
    {P : EuclideanSpace ℝ (Fin 3)} {A : ℝ} (hA : IsColumn g d r η P A) :
    ∃ k < 2 * g, ∃ q S SY, A = lineX r η k q S SY ∧ ∀ Q, IsColumn g d r η Q A →
      |Q 0 - (r k).X q| < η ∧ Q 0 ≠ (r k).X q ∧ decide ((r k).X q < Q 0) = S ∧
        (HasVertexV r k q → Q 1 ≠ d.p (k - 1) 1 ∧ decide (d.p (k - 1) 1 < Q 1) = SY) := by
  obtain ⟨k, hk, q, -, -, -, hrep⟩ := hA
  refine ⟨k, hk, q, _, _, hrep, fun Q ⟨j, hj, q', h1, h2, h3, e⟩ => ?_⟩
  rw [hrep] at e
  obtain ⟨rfl, hd, hX⟩ := hη.eq_of_X_near h hk hj
    (abs_sub_lt_of_offset_eq hη e (isOffset_offsetX _ _ _) (isOffset_offsetX _ _ _))
  have hiff := h.hasVertexV_congr hk hd
  rw [← hX, ← propext hiff] at e
  obtain ⟨hs, hsy⟩ := offsetX_eq_imp (mul_left_cancel₀ hη.pos.ne' (add_left_cancel e))
  rw [← hX] at h1 h2
  exact ⟨h1, h2, hs.symm, fun hv => ⟨h3 (hiff.1 hv), (hsy hv).symm⟩⟩

open scoped Classical in
theorem IsRow.exists_rep (hη : IsGap g r η) (h : IsRectilinear g a δ d r)
    {P : EuclideanSpace ℝ (Fin 3)} {B : ℝ} (hB : IsRow g d r η P B) :
    ∃ k < 2 * g, ∃ q SX S, B = lineY g r η k q SX S ∧ ∀ Q, IsRow g d r η Q B →
      |Q 1 - (r k).Y q| < η ∧ Q 1 ≠ (r k).Y q ∧ decide ((r k).Y q < Q 1) = S ∧
        (HasVertexH g r k q → Q 0 ≠ d.p k 0 ∧ decide (d.p k 0 < Q 0) = SX) := by
  obtain ⟨k, hk, q, -, -, -, hrep⟩ := hB
  refine ⟨k, hk, q, _, _, hrep, fun Q ⟨j, hj, q', h1, h2, h3, e⟩ => ?_⟩
  rw [hrep] at e
  obtain ⟨rfl, hd, hY⟩ := hη.eq_of_Y_near h hk hj
    (abs_sub_lt_of_offset_eq hη e (isOffset_offsetY _ _ _) (isOffset_offsetY _ _ _))
  have hiff := h.hasVertexH_congr hk hd
  rw [← hY, ← propext hiff] at e
  obtain ⟨hs, hsx⟩ := offsetY_eq_imp (mul_left_cancel₀ hη.pos.ne' (add_left_cancel e))
  rw [← hY] at h1 h2
  exact ⟨h1, h2, hs.symm, fun hv => ⟨h3 (hiff.1 hv), (hsx hv).symm⟩⟩

theorem eventually_lt_iff {f : ℝ → ℝ} (hf : Continuous f) {c t : ℝ} (hne : f t ≠ c) :
    ∀ᶠ s in 𝓝 t, f s ≠ c ∧ (c < f s ↔ c < f t) := by
  rcases hne.lt_or_gt with hlt | hgt
  · filter_upwards [hf.continuousAt.eventually_lt continuousAt_const hlt] with s hs
    exact ⟨hs.ne, iff_of_false hs.not_gt hlt.not_gt⟩
  · filter_upwards [continuousAt_const.eventually_lt hf.continuousAt hgt] with s hs
    exact ⟨hs.ne', iff_of_true hs hgt⟩

theorem IsColumn.eventually {P : ℝ → EuclideanSpace ℝ (Fin 3)} (hP : Continuous P) {t A : ℝ}
    (hA : IsColumn g d r η (P t) A) : ∀ᶠ s in 𝓝 t, IsColumn g d r η (P s) A := by
  obtain ⟨k, hk, q, h1, h2, h3, hA'⟩ := hA
  have hc : ∀ i, Continuous fun s => P s i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hP
  have e1 := ((hc 0).sub continuous_const).abs.continuousAt.eventually_lt
    (continuousAt_const (y := η)) h1
  have e2 := eventually_lt_iff (hc 0) h2
  by_cases hv : HasVertexV r k q
  · filter_upwards [e1, e2, eventually_lt_iff (hc 1) (h3 hv)] with s s1 s2 s3
    refine ⟨k, hk, q, s1, s2.1, fun _ => s3.1, ?_⟩
    simp only [hA', s2.2, s3.2]
  · filter_upwards [e1, e2] with s s1 s2
    refine ⟨k, hk, q, s1, s2.1, fun hv' => absurd hv' hv, ?_⟩
    simp only [hA', s2.2, offsetX, hv, if_false]

theorem IsRow.eventually {P : ℝ → EuclideanSpace ℝ (Fin 3)} (hP : Continuous P) {t B : ℝ}
    (hB : IsRow g d r η (P t) B) : ∀ᶠ s in 𝓝 t, IsRow g d r η (P s) B := by
  obtain ⟨k, hk, q, h1, h2, h3, hB'⟩ := hB
  have hc : ∀ i, Continuous fun s => P s i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hP
  have e1 := ((hc 1).sub continuous_const).abs.continuousAt.eventually_lt
    (continuousAt_const (y := η)) h1
  have e2 := eventually_lt_iff (hc 1) h2
  by_cases hv : HasVertexH g r k q
  · filter_upwards [e1, e2, eventually_lt_iff (hc 0) (h3 hv)] with s s1 s2 s3
    refine ⟨k, hk, q, s1, s2.1, fun _ => s3.1, ?_⟩
    simp only [hB', s2.2, s3.2]
  · filter_upwards [e1, e2] with s s1 s2
    refine ⟨k, hk, q, s1, s2.1, fun hv' => absurd hv' hv, ?_⟩
    simp only [hB', s2.2, offsetY, hv, if_false]

/-- A locally constant relation with unique values is constant on connected sets. -/
theorem rel_of_isPreconnected {R : ℝ → ℝ → Prop} (hR : ∀ t A, R t A → ∀ᶠ s in 𝓝 t, R s A)
    (huniq : ∀ t A A', R t A → R t A' → A = A') {I : Set ℝ} (hI : IsPreconnected I)
    (hex : ∀ s ∈ I, ∃ A, R s A) {s t A : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hA : R s A) : R t A := by
  have hU : IsOpen {x | R x A} := isOpen_iff_mem_nhds.2 fun x hx => hR x A hx
  have hV : IsOpen {x | ∃ A', A' ≠ A ∧ R x A'} := isOpen_iff_mem_nhds.2 fun x ⟨A', hne, hx⟩ => by
    filter_upwards [hR x A' hx] with y hy using ⟨A', hne, hy⟩
  have hdisj : Disjoint {x | R x A} {x | ∃ A', A' ≠ A ∧ R x A'} :=
    Set.disjoint_left.2 fun x hx ⟨A', hne, hx'⟩ => hne (huniq x A' A hx' hx)
  have hcov : I ⊆ {x | R x A} ∪ {x | ∃ A', A' ≠ A ∧ R x A'} := fun x hx => by
    obtain ⟨A', hA'⟩ := hex x hx
    by_cases e : A' = A
    exacts [Or.inl (e ▸ hA'), Or.inr ⟨A', e, hA'⟩]
  exact hI.subset_left_of_subset_union hU hV hdisj hcov ⟨s, hs, hA⟩ ht

/-- The column is constant where there is one. -/
theorem IsColumn.of_isPreconnected (hη : IsGap g r η) (h : IsRectilinear g a δ d r)
    {P : ℝ → EuclideanSpace ℝ (Fin 3)} (hP : Continuous P) {I : Set ℝ} (hI : IsPreconnected I)
    (hex : ∀ s ∈ I, ∃ A, IsColumn g d r η (P s) A) {s t A : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (hA : IsColumn g d r η (P s) A) : IsColumn g d r η (P t) A :=
  rel_of_isPreconnected (R := fun x A => IsColumn g d r η (P x) A)
    (fun _ _ hx => hx.eventually hP) (fun _ _ _ h1 h2 => h1.unique hη h h2) hI hex hs ht hA

/-- The row is constant where there is one. -/
theorem IsRow.of_isPreconnected (hη : IsGap g r η) (h : IsRectilinear g a δ d r)
    {P : ℝ → EuclideanSpace ℝ (Fin 3)} (hP : Continuous P) {I : Set ℝ} (hI : IsPreconnected I)
    (hex : ∀ s ∈ I, ∃ B, IsRow g d r η (P s) B) {s t B : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (hB : IsRow g d r η (P s) B) : IsRow g d r η (P t) B :=
  rel_of_isPreconnected (R := fun x B => IsRow g d r η (P x) B)
    (fun _ _ hx => hx.eventually hP) (fun _ _ _ h1 h2 => h1.unique hη h h2) hI hex hs ht hB

theorem finite_marks (h : IsRectilinear g a δ d r) :
    (xMarks g d r η ∪ oMarks g d r η).Finite := by
  rw [xMarks_eq h, oMarks_eq h]
  exact (toFinite _).union (toFinite _)

theorem xMarks_nonempty (hg : 0 < g) : (xMarks g d r η).Nonempty := by
  by_cases hs : 0 < d.A 0 0 * d.B 0 1
  · exact ⟨_, Or.inr ⟨0, by omega, true, true, by simp [IsQuadrantX, hs], rfl⟩⟩
  · exact ⟨_, Or.inr ⟨0, by omega, true, false, by simp [IsQuadrantX, hs], rfl⟩⟩

namespace IsRectilinear

variable (h : IsRectilinear g a δ d r) (hr : IsRoots g a) (hδ : 0 ≤ δ) (hη : IsGap g r η)

include h hr hδ hη

/-- A column has two possible marks, with rows on different lines. -/
theorem exists_marks_column (hk : k < 2 * g) (q : ℤ) (S SY : Bool) :
    ∃ M₁ M₂ : ℝ × ℝ, ∃ k₁ < 2 * g, ∃ k₂ < 2 * g, ∃ q₁ q₂ o₁ o₂, IsOffset o₁ ∧ IsOffset o₂ ∧
      M₁.2 = (r k₁).Y q₁ + η * o₁ ∧ M₂.2 = (r k₂).Y q₂ + η * o₂ ∧
      (r k₁).Y q₁ ≠ (r k₂).Y q₂ ∧
      ∀ M ∈ xMarks g d r η ∪ oMarks g d r η, M.1 = lineX r η k q S SY → M = M₁ ∨ M = M₂ := by
  have hR := h.rail k hk
  -- the joint marks of the column
  have hjoint : ∀ j i s, j < 2 * g → (jointMark g d r η j i s).1 = lineX r η k q S SY →
      ∃ b : Bool, jointMark g d r η j i s = jointMark g d r η k (jointIndex q b) S ∧
        (HasVertexV r k q → vertSide d r k (jointIndex q b) = SY) := by
    intro j i s hj e
    rw [jointMark_eq] at e
    obtain ⟨rfl, ⟨n, hn⟩, -⟩ := hη.eq_of_X_near h hj hk
      (abs_sub_lt_of_offset_eq hη e (isOffset_offsetX _ _ _) (isOffset_offsetX _ _ _))
    have hper := h.jointMark_add hj (η := η) i (-n) s
    have hb : i + -n * (2 * ((r j).m : ℤ)) = 2 * q ∨
        i + -n * (2 * ((r j).m : ℤ)) = 2 * q + 1 := by
      rw [vertOf] at hn
      have : -n * (2 * ((r j).m : ℤ)) = -2 * (((r j).m : ℤ) * n) := by ring
      omega
    obtain ⟨b, hb⟩ : ∃ b, i + -n * (2 * ((r j).m : ℤ)) = jointIndex q b := by
      rcases hb with hb | hb
      exacts [⟨false, hb.trans (by simp [jointIndex])⟩, ⟨true, hb.trans (by simp [jointIndex])⟩]
    rw [hb] at hper
    have hv : vertOf (jointIndex q b) = q := by
      cases b <;> simp [jointIndex, vertOf_two_mul, vertOf_two_mul_add_one]
    have e' : (jointMark g d r η j (jointIndex q b) s).1 = lineX r η j q S SY := by
      rw [hper]; exact e
    rw [jointMark_eq, hv] at e'
    obtain ⟨rfl, hsy⟩ := offsetX_eq_imp (mul_left_cancel₀ hη.pos.ne' (add_left_cancel e'))
    exact ⟨b, hper.symm, hsy⟩
  -- the quadrant marks of the column
  have hquad : ∀ l sx sy, l + 1 < 2 * g → (quadrantMark d η l sx sy).1 = lineX r η k q S SY →
      HasVertexV r k q ∧ l = k - 1 ∧ sx = S ∧ sy = SY := by
    intro l sx sy hl e
    obtain ⟨q', hq', -⟩ := h.existsUnique_hasVertexV hδ hl
    rw [quadrantMark, ← (h.vertex_vertical_side hr hδ hl hq').1] at e
    obtain ⟨rfl, hd, hX⟩ := hη.eq_of_X_near h hl hk
      (abs_sub_lt_of_offset_eq hη e (isOffset_offsetX _ _ _) (isOffset_offsetX _ _ _))
    have hv := (h.hasVertexV_congr hl hd).1 hq'
    rw [hX, lineX, propext (iff_true_intro hv)] at e
    obtain ⟨rfl, hsy⟩ := offsetX_eq_imp (mul_left_cancel₀ hη.pos.ne' (add_left_cancel e))
    exact ⟨hv, by omega, rfl, hsy trivial⟩
  by_cases hv : HasVertexV r k q
  · -- one joint and one quadrant
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by have := hv.1; omega⟩
    obtain ⟨q', hq', -⟩ := h.existsUnique_hasVertexH hδ hk
    have hside : vertSide d r (l + 1) (2 * q + 1) = !vertSide d r (l + 1) (2 * q) := by
      simp only [vertSide, add_tsub_cancel_right, (hR.start_vertI q).2, (hR.end_vertI q).2]
      rcases (h.vertex_vertical_side hr hδ hk hv).2 with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
      · simp [h1.not_gt, h2]
      · simp [h1.not_gt, h2]
    obtain ⟨b₀, hb₀⟩ : ∃ b, ∀ b', vertSide d r (l + 1) (jointIndex q b') = SY → b' = b := by
      refine ⟨!(vertSide d r (l + 1) (2 * q) == SY), fun b' hb' => ?_⟩
      cases b' <;> simp [jointIndex] at hb' ⊢ <;> simp [← hb', hside]
    refine ⟨jointMark g d r η (l + 1) (jointIndex q b₀) S, quadrantMark d η l S SY,
      l + 1, hk, l, by omega, horOf (jointIndex q b₀), q', _, _, isOffset_offsetY _ _ _,
      isOffset_offsetY True S SY, rfl, ?_, fun e => ?_, ?_⟩
    · rw [(h.vertex_horizontal_side hr hδ hk hq').1]; rfl
    · have := (h.inj_Y (l + 1) hk l (by omega) _ _ e).1
      omega
    · rintro M ((⟨j, hj, i, s, -, rfl⟩ | ⟨j, hj, sx, sy, -, rfl⟩) |
        (⟨j, hj, i, s, -, rfl⟩ | ⟨j, hj, sx, sy, -, rfl⟩)) e
      all_goals first
        | (obtain ⟨b, hb, hb'⟩ := hjoint j i s hj e
           exact Or.inl (by rw [hb, hb₀ b (hb' hv)]))
        | (obtain ⟨-, e1, rfl, rfl⟩ := hquad j sx sy hj e
           exact Or.inr (by rw [show j = l by omega]))
  · refine ⟨jointMark g d r η k (jointIndex q false) S, jointMark g d r η k (jointIndex q true) S,
      k, hk, k, hk, horOf (jointIndex q false), horOf (jointIndex q true), _, _,
      isOffset_offsetY _ _ _, isOffset_offsetY _ _ _, rfl, rfl, ?_, ?_⟩
    · simpa [jointIndex, horOf_two_mul, horOf_two_mul_add_one] using hR.Y_ne q
    · rintro M ((⟨j, hj, i, s, -, rfl⟩ | ⟨j, hj, sx, sy, -, rfl⟩) |
        (⟨j, hj, i, s, -, rfl⟩ | ⟨j, hj, sx, sy, -, rfl⟩)) e
      all_goals first
        | (obtain ⟨b, hb, -⟩ := hjoint j i s hj e
           cases b
           exacts [Or.inl hb, Or.inr hb])
        | exact absurd (hquad j sx sy hj e).1 hv

/-- A row has two possible marks, with columns on different lines. -/
theorem exists_marks_row (hk : k < 2 * g) (q : ℤ) (SX S : Bool) :
    ∃ M₁ M₂ : ℝ × ℝ, ∃ k₁ < 2 * g, ∃ k₂ < 2 * g, ∃ q₁ q₂ o₁ o₂, IsOffset o₁ ∧ IsOffset o₂ ∧
      M₁.1 = (r k₁).X q₁ + η * o₁ ∧ M₂.1 = (r k₂).X q₂ + η * o₂ ∧
      (r k₁).X q₁ ≠ (r k₂).X q₂ ∧
      ∀ M ∈ xMarks g d r η ∪ oMarks g d r η, M.2 = lineY g r η k q SX S → M = M₁ ∨ M = M₂ := by
  have hR := h.rail k hk
  -- the joint marks of the row
  have hjoint : ∀ j i s, j < 2 * g → (jointMark g d r η j i s).2 = lineY g r η k q SX S →
      ∃ b : Bool, jointMark g d r η j i s = jointMark g d r η k (jointIndex q b + 1)
          (jointSide d r k (jointIndex q b + 1) S) ∧
        (HasVertexH g r k q → horSide d r k (jointIndex q b + 1) = SX) := by
    intro j i s hj e
    rw [jointMark_eq] at e
    obtain ⟨rfl, ⟨n, hn⟩, -⟩ := hη.eq_of_Y_near h hj hk
      (abs_sub_lt_of_offset_eq hη e (isOffset_offsetY _ _ _) (isOffset_offsetY _ _ _))
    have hper := h.jointMark_add hj (η := η) i (-n) s
    have hb : i + -n * (2 * ((r j).m : ℤ)) = 2 * q + 1 ∨
        i + -n * (2 * ((r j).m : ℤ)) = 2 * q + 2 := by
      rw [horOf] at hn
      have : -n * (2 * ((r j).m : ℤ)) = -2 * (((r j).m : ℤ) * n) := by ring
      omega
    obtain ⟨b, hb⟩ : ∃ b, i + -n * (2 * ((r j).m : ℤ)) = jointIndex q b + 1 := by
      rcases hb with hb | hb
      exacts [⟨false, hb.trans (by simp [jointIndex])⟩,
        ⟨true, hb.trans (by simp [jointIndex]; ring)⟩]
    rw [hb] at hper
    have hv : horOf (jointIndex q b + 1) = q := by
      cases b <;> simp [jointIndex, horOf]; omega
    have e' : (jointMark g d r η j (jointIndex q b + 1) s).2 = lineY g r η j q SX S := by
      rw [hper]; exact e
    rw [jointMark_eq, hv] at e'
    obtain ⟨hs, hsx⟩ := offsetY_eq_imp (mul_left_cancel₀ hη.pos.ne' (add_left_cancel e'))
    refine ⟨b, ?_, hsx⟩
    rw [← hper, ← hs, jointSide_jointSide]
  -- the quadrant marks of the row
  have hquad : ∀ l sx sy, l + 1 < 2 * g → (quadrantMark d η l sx sy).2 = lineY g r η k q SX S →
      HasVertexH g r k q ∧ l = k ∧ sx = SX ∧ sy = S := by
    intro l sx sy hl e
    obtain ⟨q', hq', -⟩ := h.existsUnique_hasVertexH hδ hl
    rw [quadrantMark, ← (h.vertex_horizontal_side hr hδ hl hq').1] at e
    obtain ⟨rfl, hd, hY⟩ := hη.eq_of_Y_near h (by omega) hk
      (abs_sub_lt_of_offset_eq hη e (isOffset_offsetY _ _ _) (isOffset_offsetY _ _ _))
    have hv := (h.hasVertexH_congr hk hd).1 hq'
    rw [hY, lineY, propext (iff_true_intro hv)] at e
    obtain ⟨rfl, hsx⟩ := offsetY_eq_imp (mul_left_cancel₀ hη.pos.ne' (add_left_cancel e))
    exact ⟨hv, rfl, hsx trivial, rfl⟩
  by_cases hv : HasVertexH g r k q
  · -- one joint and one quadrant
    obtain ⟨q', hq', -⟩ := h.existsUnique_hasVertexV hδ hv.1
    have hend : d.c k ((r k).τ (2 * q + 1 + 1)) 0 = (r k).X (q + 1) := by
      rw [show 2 * q + 1 + 1 = 2 * (q + 1) by ring]
      exact (hR.start_vertI (q + 1)).1
    have hside : horSide d r k (2 * q + 1 + 1) = !horSide d r k (2 * q + 1) := by
      simp only [horSide, hend, (hR.end_vertI q).1]
      rcases (h.vertex_horizontal_side hr hδ hv.1 hv).2 with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
      · simp [h1.not_gt, h2]
      · simp [h1.not_gt, h2]
    obtain ⟨b₀, hb₀⟩ : ∃ b, ∀ b', horSide d r k (jointIndex q b' + 1) = SX → b' = b := by
      refine ⟨!(horSide d r k (2 * q + 1) == SX), fun b' hb' => ?_⟩
      cases b' <;> simp [jointIndex] at hb' ⊢ <;> simp [← hb', hside]
    refine ⟨jointMark g d r η k (jointIndex q b₀ + 1)
        (jointSide d r k (jointIndex q b₀ + 1) S), quadrantMark d η k SX S,
      k, hk, k + 1, hv.1, vertOf (jointIndex q b₀ + 1), q', _, _, isOffset_offsetX _ _ _,
      isOffset_offsetX True SX S, rfl, ?_, fun e => ?_, ?_⟩
    · rw [(h.vertex_vertical_side hr hδ hv.1 hq').1]; rfl
    · have := (h.inj_X k hk (k + 1) hv.1 _ _ e).1
      omega
    · rintro M ((⟨j, hj, i, s, -, rfl⟩ | ⟨j, hj, sx, sy, -, rfl⟩) |
        (⟨j, hj, i, s, -, rfl⟩ | ⟨j, hj, sx, sy, -, rfl⟩)) e
      all_goals first
        | (obtain ⟨b, hb, hb'⟩ := hjoint j i s hj e
           exact Or.inl (by rw [hb, hb₀ b (hb' hv)]))
        | (obtain ⟨-, rfl, rfl, rfl⟩ := hquad j sx sy hj e
           exact Or.inr rfl)
  · refine ⟨jointMark g d r η k (jointIndex q false + 1)
        (jointSide d r k (jointIndex q false + 1) S),
      jointMark g d r η k (jointIndex q true + 1) (jointSide d r k (jointIndex q true + 1) S),
      k, hk, k, hk, vertOf (jointIndex q false + 1), vertOf (jointIndex q true + 1), _, _,
      isOffset_offsetX _ _ _, isOffset_offsetX _ _ _, rfl, rfl, ?_, ?_⟩
    · have e : 2 * q + 1 + 1 = 2 * (q + 1) := by ring
      simpa [jointIndex, vertOf_two_mul, vertOf_two_mul_add_one, e] using hR.X_ne q
    · rintro M ((⟨j, hj, i, s, -, rfl⟩ | ⟨j, hj, sx, sy, -, rfl⟩) |
        (⟨j, hj, i, s, -, rfl⟩ | ⟨j, hj, sx, sy, -, rfl⟩)) e
      all_goals first
        | (obtain ⟨b, hb, -⟩ := hjoint j i s hj e
           cases b
           exacts [Or.inl hb, Or.inr hb])
        | exact absurd (hquad j sx sy hj e).1 hv

omit hη in
theorem exists_lineX_eq {M : ℝ × ℝ} (hM : M ∈ xMarks g d r η ∪ oMarks g d r η) :
    ∃ k < 2 * g, ∃ q S SY, M.1 = lineX r η k q S SY := by
  rcases hM with (⟨j, hj, i, s, -, rfl⟩ | ⟨j, hj, sx, sy, -, rfl⟩) |
    (⟨j, hj, i, s, -, rfl⟩ | ⟨j, hj, sx, sy, -, rfl⟩)
  all_goals first
    | exact ⟨j, hj, vertOf i, s, _, rfl⟩
    | (obtain ⟨q', hq', -⟩ := h.existsUnique_hasVertexV hδ hj
       exact ⟨j + 1, hj, q', sx, sy, by
        rw [lineX, (h.vertex_vertical_side hr hδ hj hq').1, propext (iff_true_intro hq')]; rfl⟩)

omit hη in
theorem exists_lineY_eq {M : ℝ × ℝ} (hM : M ∈ xMarks g d r η ∪ oMarks g d r η) :
    ∃ k < 2 * g, ∃ q SX S, M.2 = lineY g r η k q SX S := by
  rcases hM with (⟨j, hj, i, s, -, rfl⟩ | ⟨j, hj, sx, sy, -, rfl⟩) |
    (⟨j, hj, i, s, -, rfl⟩ | ⟨j, hj, sx, sy, -, rfl⟩)
  all_goals first
    | exact ⟨j, hj, horOf i, _, _, rfl⟩
    | (obtain ⟨q', hq', -⟩ := h.existsUnique_hasVertexH hδ hj
       exact ⟨j, by omega, q', sx, sy, by
        rw [lineY, (h.vertex_horizontal_side hr hδ hj hq').1, propext (iff_true_intro hq')]; rfl⟩)

/-- **A column holds at most two marks.** -/
theorem column_two {M M' M'' : ℝ × ℝ} (hM : M ∈ xMarks g d r η ∪ oMarks g d r η)
    (hM' : M' ∈ xMarks g d r η ∪ oMarks g d r η) (hM'' : M'' ∈ xMarks g d r η ∪ oMarks g d r η)
    (e : M'.1 = M.1) (e' : M''.1 = M.1) : M = M' ∨ M = M'' ∨ M' = M'' := by
  obtain ⟨k, hk, q, S, SY, he⟩ := h.exists_lineX_eq hr hδ hM
  obtain ⟨M₁, M₂, -, -, -, -, -, -, -, -, -, -, -, -, -, hall⟩ :=
    h.exists_marks_column hr hδ hη hk q S SY
  rcases hall M hM he with rfl | rfl <;> rcases hall M' hM' (e.trans he) with rfl | rfl <;>
    rcases hall M'' hM'' (e'.trans he) with rfl | rfl <;> simp

/-- **A row holds at most two marks.** -/
theorem row_two {M M' M'' : ℝ × ℝ} (hM : M ∈ xMarks g d r η ∪ oMarks g d r η)
    (hM' : M' ∈ xMarks g d r η ∪ oMarks g d r η) (hM'' : M'' ∈ xMarks g d r η ∪ oMarks g d r η)
    (e : M'.2 = M.2) (e' : M''.2 = M.2) : M = M' ∨ M = M'' ∨ M' = M'' := by
  obtain ⟨k, hk, q, SX, S, he⟩ := h.exists_lineY_eq hr hδ hM
  obtain ⟨M₁, M₂, -, -, -, -, -, -, -, -, -, -, -, -, -, hall⟩ :=
    h.exists_marks_row hr hδ hη hk q SX S
  rcases hall M hM he with rfl | rfl <;> rcases hall M' hM' (e.trans he) with rfl | rfl <;>
    rcases hall M'' hM'' (e'.trans he) with rfl | rfl <;> simp

/-- **Two marks of a column have rows on different lines.** -/
theorem column_lines_ne {M M' : ℝ × ℝ} (hM : M ∈ xMarks g d r η ∪ oMarks g d r η)
    (hM' : M' ∈ xMarks g d r η ∪ oMarks g d r η) (hne : M ≠ M') (e : M'.1 = M.1)
    {j j' : ℕ} (hj : j < 2 * g) (hj' : j' < 2 * g) {l l' : ℤ} {o o' : ℝ} (ho : IsOffset o)
    (ho' : IsOffset o') (el : M.2 = (r j).Y l + η * o) (el' : M'.2 = (r j').Y l' + η * o') :
    (r j).Y l ≠ (r j').Y l' := by
  obtain ⟨k, hk, q, S, SY, he⟩ := h.exists_lineX_eq hr hδ hM
  obtain ⟨M₁, M₂, k₁, hk₁, k₂, hk₂, q₁, q₂, o₁, o₂, ho₁, ho₂, e₁, e₂, hY, hall⟩ :=
    h.exists_marks_column hr hδ hη hk q S SY
  have key : ∀ {M : ℝ × ℝ} {j i : ℕ} {l p : ℤ} {o u : ℝ}, j < 2 * g → i < 2 * g → IsOffset o →
      IsOffset u → M.2 = (r j).Y l + η * o → M.2 = (r i).Y p + η * u → (r j).Y l = (r i).Y p :=
    fun hj hi ho hu f1 f2 => (hη.eq_of_Y_near h hj hi
      (abs_sub_lt_of_offset_eq hη (f1.symm.trans f2) ho hu)).2.2
  rcases hall M hM he with rfl | rfl <;> rcases hall M' hM' (e.trans he) with rfl | rfl
  · exact absurd rfl hne
  · rw [key hj hk₁ ho ho₁ el e₁, key hj' hk₂ ho' ho₂ el' e₂]; exact hY
  · rw [key hj hk₂ ho ho₂ el e₂, key hj' hk₁ ho' ho₁ el' e₁]; exact hY.symm
  · exact absurd rfl hne

/-- **Two marks of a row have columns on different lines.** -/
theorem row_lines_ne {M M' : ℝ × ℝ} (hM : M ∈ xMarks g d r η ∪ oMarks g d r η)
    (hM' : M' ∈ xMarks g d r η ∪ oMarks g d r η) (hne : M ≠ M') (e : M'.2 = M.2)
    {j j' : ℕ} (hj : j < 2 * g) (hj' : j' < 2 * g) {l l' : ℤ} {o o' : ℝ} (ho : IsOffset o)
    (ho' : IsOffset o') (el : M.1 = (r j).X l + η * o) (el' : M'.1 = (r j').X l' + η * o') :
    (r j).X l ≠ (r j').X l' := by
  obtain ⟨k, hk, q, SX, S, he⟩ := h.exists_lineY_eq hr hδ hM
  obtain ⟨M₁, M₂, k₁, hk₁, k₂, hk₂, q₁, q₂, o₁, o₂, ho₁, ho₂, e₁, e₂, hX, hall⟩ :=
    h.exists_marks_row hr hδ hη hk q SX S
  have key : ∀ {M : ℝ × ℝ} {j i : ℕ} {l p : ℤ} {o u : ℝ}, j < 2 * g → i < 2 * g → IsOffset o →
      IsOffset u → M.1 = (r j).X l + η * o → M.1 = (r i).X p + η * u → (r j).X l = (r i).X p :=
    fun hj hi ho hu f1 f2 => (hη.eq_of_X_near h hj hi
      (abs_sub_lt_of_offset_eq hη (f1.symm.trans f2) ho hu)).2.2
  rcases hall M hM he with rfl | rfl <;> rcases hall M' hM' (e.trans he) with rfl | rfl
  · exact absurd rfl hne
  · rw [key hj hk₁ ho ho₁ el e₁, key hj' hk₂ ho' ho₂ el' e₂]; exact hX
  · rw [key hj hk₂ ho ho₂ el e₂, key hj' hk₁ ho' ho₁ el' e₁]; exact hX.symm
  · exact absurd rfl hne

end IsRectilinear

end Knot.SpineModel

end
