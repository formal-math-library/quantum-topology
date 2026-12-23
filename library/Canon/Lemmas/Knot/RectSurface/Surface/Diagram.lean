/-
Lemmas only: the grid diagram of a loop switched at the marks of a spine.
-/
import Canon.Lemmas.Grid.SeparatedRectilinear
import Canon.Lemmas.Knot.RectSurface.Surface.MarkColumns
import Canon.Lemmas.Knot.RectSurface.Surface.SwitchTimes

/-!
# The diagram of a switched loop

Cut a switched loop at its crossings of the plane.  Each part above the plane has a column and
each part below has a row, and the pairs of adjacent ones are the marks.  Two parts with different
columns are separated by their first coordinates, or at a vertex by their second ones, in the
order of the marks; so the loop is isotopic to a link in grid position for the diagram of the
marks.

* `Knot.SpineModel.IsRectilinear.column_separated`,
  `Knot.SpineModel.IsRectilinear.row_separated`: the separations.
* `Knot.SpineModel.IsSwitched.exists_diagram`: the diagram.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ} {d : SpineData} {r : ℕ → Rail} {η : ℝ}

/-- Differences of points within `2η` of two values at least `8η` apart have the same sign. -/
theorem mul_pos_of_near {A B u u' v v' : ℝ} (hη : 0 < η) (h : 8 * η ≤ |A - B|)
    (hu : |u - A| ≤ 2 * η) (hu' : |u' - B| ≤ 2 * η) (hv : |v - A| ≤ 2 * η)
    (hv' : |v' - B| ≤ 2 * η) : 0 < (u - u') * (v - v') := by
  rw [abs_le] at hu hu' hv hv'
  rcases le_abs.1 h with h | h
  · exact mul_pos (by linarith) (by linarith)
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

theorem abs_line_sub_le (hη : 0 < η) {Y o : ℝ} (ho : IsOffset o) : |Y + η * o - Y| ≤ 2 * η := by
  rw [add_sub_cancel_left, abs_mul, abs_of_pos hη]
  nlinarith [ho.abs_le]

/-- Which coordinate separates two different sides of vertical lines. -/
theorem offsetX_cases {c : Prop} {s s' t t' : Bool} (h : offsetX c s t ≠ offsetX c s' t') :
    (s = true ∧ s' = false ∧ offsetX c s' t' < offsetX c s t) ∨
      (s = false ∧ s' = true ∧ offsetX c s t < offsetX c s' t') ∨
      (c ∧ t = true ∧ t' = false ∧ offsetY True s' false < offsetY True s true) ∨
      (c ∧ t = false ∧ t' = true ∧ offsetY True s false < offsetY True s' true) := by
  simp only [offsetX, offsetY] at h ⊢
  by_cases hc : c <;> cases s <;> cases s' <;> cases t <;> cases t' <;> simp [hc] at h ⊢

/-- Which coordinate separates two different sides of horizontal lines. -/
theorem offsetY_cases {c : Prop} {s s' t t' : Bool} (h : offsetY c t s ≠ offsetY c t' s') :
    (s = true ∧ s' = false ∧ offsetY c t' s' < offsetY c t s) ∨
      (s = false ∧ s' = true ∧ offsetY c t s < offsetY c t' s') ∨
      (c ∧ t = true ∧ t' = false ∧ offsetX True false s' < offsetX True true s) ∨
      (c ∧ t = false ∧ t' = true ∧ offsetX True false s < offsetX True true s') := by
  simp only [offsetX, offsetY] at h ⊢
  by_cases hc : c <;> cases s <;> cases s' <;> cases t <;> cases t' <;> simp [hc] at h ⊢

namespace IsRectilinear

variable (h : IsRectilinear g a δ d r) (hr : IsRoots g a) (hδ : 0 ≤ δ) (hη : IsGap g r η)

include h hr hδ hη

/-- The rows beside a vertex lie on the sides of the points. -/
theorem row_beside_vertex {l : ℕ} (hl : l + 1 < 2 * g) {P : EuclideanSpace ℝ (Fin 3)} {B : ℝ}
    (hB : IsRow g d r η P B) :
    (d.p l 1 < P 1 → d.p l 1 + η * offsetY True (decide (d.p l 0 < P 0)) true ≤ B) ∧
      (P 1 < d.p l 1 → B ≤ d.p l 1 + η * offsetY True (decide (d.p l 0 < P 0)) false) := by
  obtain ⟨j, hj, q', h1, -, -, rfl⟩ := hB
  obtain ⟨q₀, hq₀, -⟩ := h.existsUnique_hasVertexH hδ hl
  have e₀ := (h.vertex_horizontal_side hr hδ hl hq₀).1
  by_cases he : (r j).Y q' = (r l).Y q₀
  · obtain ⟨rfl, hd⟩ := h.inj_Y j hj l (by omega) _ _ he
    have hv := (h.hasVertexH_congr hj hd).2 hq₀
    rw [propext (iff_true_intro hv), he, e₀]
    exact ⟨fun hy => le_of_eq (by rw [decide_eq_true hy]),
      fun hy => le_of_eq (by rw [decide_eq_false hy.not_gt])⟩
  · have hgap := hη.gap_Y j hj l (by omega) _ _ he
    rw [e₀] at hgap
    obtain ⟨h1, h1'⟩ := abs_lt.1 h1
    have ho := fun c s t => abs_le.1 (abs_line_sub_le (Y := 0) hη.pos (isOffset_offsetY c s t))
    simp only [zero_add, sub_zero] at ho
    constructor <;> intro hy <;> rcases le_abs.1 hgap with hg | hg <;>
      linarith [hη.pos, (ho (HasVertexH g r j q') (decide (d.p j 0 < P 0))
        (decide ((r j).Y q' < P 1))).1, (ho (HasVertexH g r j q') (decide (d.p j 0 < P 0))
        (decide ((r j).Y q' < P 1))).2, (ho True (decide (d.p l 0 < P 0)) true).1,
        (ho True (decide (d.p l 0 < P 0)) true).2, (ho True (decide (d.p l 0 < P 0)) false).1,
        (ho True (decide (d.p l 0 < P 0)) false).2]

/-- The columns beside a vertex lie on the sides of the points. -/
theorem column_beside_vertex {l : ℕ} (hl : l + 1 < 2 * g) {P : EuclideanSpace ℝ (Fin 3)}
    {A : ℝ} (hA : IsColumn g d r η P A) :
    (d.p l 0 < P 0 → d.p l 0 + η * offsetX True true (decide (d.p l 1 < P 1)) ≤ A) ∧
      (P 0 < d.p l 0 → A ≤ d.p l 0 + η * offsetX True false (decide (d.p l 1 < P 1))) := by
  obtain ⟨j, hj, q', h1, -, -, rfl⟩ := hA
  obtain ⟨q₀, hq₀, -⟩ := h.existsUnique_hasVertexV hδ hl
  have e₀ := (h.vertex_vertical_side hr hδ hl hq₀).1
  by_cases he : (r j).X q' = (r (l + 1)).X q₀
  · obtain ⟨rfl, hd⟩ := h.inj_X j hj (l + 1) hl _ _ he
    have hv := (h.hasVertexV_congr hj hd).2 hq₀
    rw [propext (iff_true_intro hv), he, e₀, add_tsub_cancel_right]
    exact ⟨fun hy => le_of_eq (by rw [decide_eq_true hy]),
      fun hy => le_of_eq (by rw [decide_eq_false hy.not_gt])⟩
  · have hgap := hη.gap_X j hj (l + 1) hl _ _ he
    rw [e₀] at hgap
    obtain ⟨h1, h1'⟩ := abs_lt.1 h1
    have ho := fun c s t => abs_le.1 (abs_line_sub_le (Y := 0) hη.pos (isOffset_offsetX c s t))
    simp only [zero_add, sub_zero] at ho
    constructor <;> intro hy <;> rcases le_abs.1 hgap with hg | hg <;>
      linarith [hη.pos, (ho (HasVertexV r j q') (decide ((r j).X q' < P 0))
        (decide (d.p (j - 1) 1 < P 1))).1, (ho (HasVertexV r j q') (decide ((r j).X q' < P 0))
        (decide (d.p (j - 1) 1 < P 1))).2, (ho True true (decide (d.p l 1 < P 1))).1,
        (ho True true (decide (d.p l 1 < P 1))).2, (ho True false (decide (d.p l 1 < P 1))).1,
        (ho True false (decide (d.p l 1 < P 1))).2]

/-- **Points of two columns are separated by one of the coordinates.** -/
theorem column_separated {I I' : Set (EuclideanSpace ℝ (Fin 3))} {U U' : Set ℝ} {A A' : ℝ}
    (hA : ∀ P ∈ I, IsColumn g d r η P A) (hA' : ∀ P ∈ I', IsColumn g d r η P A') (hne : A ≠ A')
    (hU : ∀ u ∈ U, ∃ P ∈ I, IsRow g d r η P u) (hU' : ∀ u ∈ U', ∃ P ∈ I', IsRow g d r η P u) :
    (∀ P ∈ I, ∀ P' ∈ I', 0 < (A - A') * (P 0 - P' 0)) ∨
      ∀ u ∈ U, ∀ u' ∈ U', ∀ P ∈ I, ∀ P' ∈ I', 0 < (u - u') * (P 1 - P' 1) := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
  · simp
  rcases I'.eq_empty_or_nonempty with rfl | ⟨P₁, hP₁⟩
  · simp
  obtain ⟨k, hk, q, S, SY, eA, hrep⟩ := (hA P₀ hP₀).exists_rep hη h
  obtain ⟨k', hk', q', S', SY', eA', hrep'⟩ := (hA' P₁ hP₁).exists_rep hη h
  simp only [lineX] at eA eA'
  by_cases he : (r k).X q = (r k').X q'
  swap
  · refine Or.inl fun P hP P' hP' => ?_
    have hp := (hrep P (hA P hP)).1
    have hp' := (hrep' P' (hA' P' hP')).1
    have hgap := hη.gap_X k hk k' hk' q q' he
    refine mul_pos_of_near hη.pos hgap ?_ ?_ (by linarith [hη.pos]) (by linarith [hη.pos])
    · rw [eA]; exact abs_line_sub_le hη.pos (isOffset_offsetX _ _ _)
    · rw [eA']; exact abs_line_sub_le hη.pos (isOffset_offsetX _ _ _)
  obtain ⟨rfl, hd⟩ := h.inj_X k hk k' hk' _ _ he
  have hiff := h.hasVertexV_congr hk hd
  rw [← propext hiff, ← he] at eA'
  have hside : ∀ P ∈ I, (S = true → (r k).X q < P 0) ∧ (S = false → P 0 < (r k).X q) := by
    intro P hP
    obtain ⟨-, h2, h3, -⟩ := hrep P (hA P hP)
    exact ⟨fun e => of_decide_eq_true (h3.trans e),
      fun e => h2.lt_or_gt.resolve_right (of_decide_eq_false (h3.trans e))⟩
  have hside' : ∀ P ∈ I', (S' = true → (r k).X q < P 0) ∧ (S' = false → P 0 < (r k).X q) := by
    intro P hP
    obtain ⟨-, h2, h3, -⟩ := hrep' P (hA' P hP)
    rw [← he] at h2 h3
    exact ⟨fun e => of_decide_eq_true (h3.trans e),
      fun e => h2.lt_or_gt.resolve_right (of_decide_eq_false (h3.trans e))⟩
  rcases offsetX_cases (c := HasVertexV r k q) (s := S) (s' := S') (t := SY) (t' := SY')
    (fun e => hne (by rw [eA, eA', e])) with
    ⟨hs, hs', ho⟩ | ⟨hs, hs', ho⟩ | ⟨hv, ht, ht', ho⟩ | ⟨hv, ht, ht', ho⟩
  · refine Or.inl fun P hP P' hP' => mul_pos ?_ ?_
    · rw [eA, eA']; nlinarith [hη.pos]
    · linarith [(hside P hP).1 hs, (hside' P' hP').2 hs']
  · refine Or.inl fun P hP P' hP' => mul_pos_of_neg_of_neg ?_ ?_
    · rw [eA, eA']; nlinarith [hη.pos]
    · linarith [(hside P hP).2 hs, (hside' P' hP').1 hs']
  all_goals
    refine Or.inr fun u hu u' hu' P hP P' hP' => ?_
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by have := hv.1; omega⟩
    have e₀ := (h.vertex_vertical_side hr hδ hk hv).1
    simp only [add_tsub_cancel_right] at hrep hrep'
    have hab : ∀ Q ∈ I, (SY = true → d.p l 1 < Q 1) ∧ (SY = false → Q 1 < d.p l 1) ∧
        decide (d.p l 0 < Q 0) = S := by
      intro Q hQ
      obtain ⟨-, -, h3, h4⟩ := hrep Q (hA Q hQ)
      obtain ⟨h4, h5⟩ := h4 hv
      exact ⟨fun e => of_decide_eq_true (h5.trans e),
        fun e => h4.lt_or_gt.resolve_right (of_decide_eq_false (h5.trans e)), e₀ ▸ h3⟩
    have hab' : ∀ Q ∈ I', (SY' = true → d.p l 1 < Q 1) ∧ (SY' = false → Q 1 < d.p l 1) ∧
        decide (d.p l 0 < Q 0) = S' := by
      intro Q hQ
      obtain ⟨-, -, h3, h4⟩ := hrep' Q (hA' Q hQ)
      obtain ⟨h4, h5⟩ := h4 (hiff.1 hv)
      exact ⟨fun e => of_decide_eq_true (h5.trans e),
        fun e => h4.lt_or_gt.resolve_right (of_decide_eq_false (h5.trans e)),
        (he.symm.trans e₀) ▸ h3⟩
    obtain ⟨Q, hQ, hrow⟩ := hU u hu
    obtain ⟨Q', hQ', hrow'⟩ := hU' u' hu'
    have hu₁ := h.row_beside_vertex hr hδ hη hk hrow
    have hu₂ := h.row_beside_vertex hr hδ hη hk hrow'
    rw [(hab Q hQ).2.2] at hu₁
    rw [(hab' Q' hQ').2.2] at hu₂
  · refine mul_pos ?_ ?_
    · nlinarith [hη.pos, hu₁.1 ((hab Q hQ).1 ht), hu₂.2 ((hab' Q' hQ').2.1 ht')]
    · linarith [(hab P hP).1 ht, (hab' P' hP').2.1 ht']
  · refine mul_pos_of_neg_of_neg ?_ ?_
    · nlinarith [hη.pos, hu₁.2 ((hab Q hQ).2.1 ht), hu₂.1 ((hab' Q' hQ').1 ht')]
    · linarith [(hab P hP).2.1 ht, (hab' P' hP').1 ht']

/-- **Points of two rows are separated by one of the coordinates.** -/
theorem row_separated {I I' : Set (EuclideanSpace ℝ (Fin 3))} {U U' : Set ℝ} {B B' : ℝ}
    (hB : ∀ P ∈ I, IsRow g d r η P B) (hB' : ∀ P ∈ I', IsRow g d r η P B') (hne : B ≠ B')
    (hU : ∀ u ∈ U, ∃ P ∈ I, IsColumn g d r η P u)
    (hU' : ∀ u ∈ U', ∃ P ∈ I', IsColumn g d r η P u) :
    (∀ P ∈ I, ∀ P' ∈ I', 0 < (B - B') * (P 1 - P' 1)) ∨
      ∀ u ∈ U, ∀ u' ∈ U', ∀ P ∈ I, ∀ P' ∈ I', 0 < (u - u') * (P 0 - P' 0) := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
  · simp
  rcases I'.eq_empty_or_nonempty with rfl | ⟨P₁, hP₁⟩
  · simp
  obtain ⟨k, hk, q, SX, S, eB, hrep⟩ := (hB P₀ hP₀).exists_rep hη h
  obtain ⟨k', hk', q', SX', S', eB', hrep'⟩ := (hB' P₁ hP₁).exists_rep hη h
  simp only [lineY] at eB eB'
  by_cases he : (r k).Y q = (r k').Y q'
  swap
  · refine Or.inl fun P hP P' hP' => ?_
    have hp := (hrep P (hB P hP)).1
    have hp' := (hrep' P' (hB' P' hP')).1
    have hgap := hη.gap_Y k hk k' hk' q q' he
    refine mul_pos_of_near hη.pos hgap ?_ ?_ (by linarith [hη.pos]) (by linarith [hη.pos])
    · rw [eB]; exact abs_line_sub_le hη.pos (isOffset_offsetY _ _ _)
    · rw [eB']; exact abs_line_sub_le hη.pos (isOffset_offsetY _ _ _)
  obtain ⟨rfl, hd⟩ := h.inj_Y k hk k' hk' _ _ he
  have hiff := h.hasVertexH_congr hk hd
  rw [← propext hiff, ← he] at eB'
  have hside : ∀ P ∈ I, (S = true → (r k).Y q < P 1) ∧ (S = false → P 1 < (r k).Y q) := by
    intro P hP
    obtain ⟨-, h2, h3, -⟩ := hrep P (hB P hP)
    exact ⟨fun e => of_decide_eq_true (h3.trans e),
      fun e => h2.lt_or_gt.resolve_right (of_decide_eq_false (h3.trans e))⟩
  have hside' : ∀ P ∈ I', (S' = true → (r k).Y q < P 1) ∧ (S' = false → P 1 < (r k).Y q) := by
    intro P hP
    obtain ⟨-, h2, h3, -⟩ := hrep' P (hB' P hP)
    rw [← he] at h2 h3
    exact ⟨fun e => of_decide_eq_true (h3.trans e),
      fun e => h2.lt_or_gt.resolve_right (of_decide_eq_false (h3.trans e))⟩
  rcases offsetY_cases (c := HasVertexH g r k q) (s := S) (s' := S') (t := SX) (t' := SX')
    (fun e => hne (by rw [eB, eB', e])) with
    ⟨hs, hs', ho⟩ | ⟨hs, hs', ho⟩ | ⟨hv, ht, ht', ho⟩ | ⟨hv, ht, ht', ho⟩
  · refine Or.inl fun P hP P' hP' => mul_pos ?_ ?_
    · rw [eB, eB']; nlinarith [hη.pos]
    · linarith [(hside P hP).1 hs, (hside' P' hP').2 hs']
  · refine Or.inl fun P hP P' hP' => mul_pos_of_neg_of_neg ?_ ?_
    · rw [eB, eB']; nlinarith [hη.pos]
    · linarith [(hside P hP).2 hs, (hside' P' hP').1 hs']
  all_goals
    refine Or.inr fun u hu u' hu' P hP P' hP' => ?_
    have e₀ := (h.vertex_horizontal_side hr hδ hv.1 hv).1
    have hab : ∀ Q ∈ I, (SX = true → d.p k 0 < Q 0) ∧ (SX = false → Q 0 < d.p k 0) ∧
        decide (d.p k 1 < Q 1) = S := by
      intro Q hQ
      obtain ⟨-, -, h3, h4⟩ := hrep Q (hB Q hQ)
      obtain ⟨h4, h5⟩ := h4 hv
      exact ⟨fun e => of_decide_eq_true (h5.trans e),
        fun e => h4.lt_or_gt.resolve_right (of_decide_eq_false (h5.trans e)), e₀ ▸ h3⟩
    have hab' : ∀ Q ∈ I', (SX' = true → d.p k 0 < Q 0) ∧ (SX' = false → Q 0 < d.p k 0) ∧
        decide (d.p k 1 < Q 1) = S' := by
      intro Q hQ
      obtain ⟨-, -, h3, h4⟩ := hrep' Q (hB' Q hQ)
      obtain ⟨h4, h5⟩ := h4 (hiff.1 hv)
      exact ⟨fun e => of_decide_eq_true (h5.trans e),
        fun e => h4.lt_or_gt.resolve_right (of_decide_eq_false (h5.trans e)),
        (he.symm.trans e₀) ▸ h3⟩
    obtain ⟨Q, hQ, hcol⟩ := hU u hu
    obtain ⟨Q', hQ', hcol'⟩ := hU' u' hu'
    have hu₁ := h.column_beside_vertex hr hδ hη hv.1 hcol
    have hu₂ := h.column_beside_vertex hr hδ hη hv.1 hcol'
    rw [(hab Q hQ).2.2] at hu₁
    rw [(hab' Q' hQ').2.2] at hu₂
  · refine mul_pos ?_ ?_
    · nlinarith [hη.pos, hu₁.1 ((hab Q hQ).1 ht), hu₂.2 ((hab' Q' hQ').2.1 ht')]
    · linarith [(hab P hP).1 ht, (hab' P' hP').2.1 ht']
  · refine mul_pos_of_neg_of_neg ?_ ?_
    · nlinarith [hη.pos, hu₁.2 ((hab Q hQ).2.1 ht), hu₂.1 ((hab' Q' hQ').1 ht')]
    · linarith [(hab P hP).2.1 ht, (hab' P' hP').1 ht']

end IsRectilinear

/-- A nowhere vanishing derivative has the sign of the difference at the ends. -/
theorem mul_deriv_pos_of_ne_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {u v w s : ℝ}
    (h0 : ∀ t ∈ Ioo u v, deriv f t ≠ 0) (hs : s ∈ Ioo u v) (hw : 0 < w * (f v - f u)) :
    0 < w * deriv f s := by
  have huv : u < v := hs.1.trans hs.2
  obtain ⟨c, hc, e⟩ := exists_deriv_eq_slope f huv hf.continuous.continuousOn
    (hf.differentiable (by simp)).differentiableOn
  have hfv : 0 < w * deriv f c := by
    rw [e, ← mul_div_assoc]
    exact div_pos hw (sub_pos.2 huv)
  have hcont : Continuous fun t => w * deriv f t :=
    continuous_const.mul (hf.continuous_deriv (by simp))
  have hw0 : w ≠ 0 := fun e => by simp [e] at hw
  exact (pos_iff_pos_of_ne_zero hcont fun t ht =>
    mul_ne_zero hw0 (h0 t (ordConnected_Ioo.uIcc_subset hc hs ht))).1 hfv

/-- **The marks of a switched knot form a grid diagram presenting it.** -/
theorem IsSwitched.exists_diagram (hr : IsRoots g a) (hδ : 0 ≤ δ)
    (h : IsRectilinear g a δ d r) (hη : IsGap g r η)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hS : IsSwitched g d r η (L 0)) :
    ∃ (n : ℕ) (G : Grid.Diagram n) (α β : Fin n → ℝ) (start : Fin 1 → Fin n)
      (L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      0 < n ∧ StrictMono α ∧ StrictMono β ∧
      range (fun i => (α i, β (G.X i))) = xMarks g d r η ∧
      range (fun i => (α i, β (G.O i))) = oMarks g d r η ∧
      G.IsGridLink L' start ∧ L'.IsotopicB L := by
  have hdiff : Differentiable ℝ (L 0) := hS.smooth.differentiable (by simp)
  have hco : ∀ i t, deriv (fun s => L 0 s i) t = deriv (L 0) t i := fun i t =>
    (Rail.hasDerivAt_coord (hdiff t) i).deriv
  have hcont : ∀ i, ContDiff ℝ ∞ fun s => L 0 s i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hS.smooth
  -- the times of the crossings
  have hzne : ∀ θ, L 0 θ 2 = 0 → deriv (fun s => L 0 s 2) θ ≠ 0 := fun θ hθ => by
    obtain ⟨M, -, -, hM | hM⟩ := hS.switch θ hθ <;> rw [hco]
    exacts [hM.1.ne', hM.1.ne]
  obtain ⟨M₀, hM₀⟩ := xMarks_nonempty (d := d) (r := r) (η := η) hr.genus_pos
  obtain ⟨θ₀, hθ₀, hθ₀', -⟩ := hS.exists_x M₀ hM₀
  obtain ⟨p, τ, hp, hτ, hτper, hrange, hd, hpos, hneg⟩ := exists_switch_times
    ((hcont 2).differentiable (by simp)) (fun t => congrArg (· 2) (hS.periodic t)) hzne
    ⟨θ₀, hθ₀, by rw [hco]; exact hθ₀'⟩
  simp only [hco] at hd
  have hzero : ∀ i, L 0 (τ i) 2 = 0 := fun i => hrange.subset (mem_range_self i)
  have hτint : ∀ i n : ℤ, τ (i + 2 * p * n) = τ i + n * (2 * π) := by
    intro i n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show i + 2 * (p : ℤ) * ((n : ℤ) + 1) = i + 2 * p * n + 2 * p by ring, hτper, ih]
      push_cast
      ring
    | pred n ih =>
      have e := hτper (i + 2 * p * (-(n : ℤ) - 1))
      rw [show i + 2 * (p : ℤ) * (-(n : ℤ) - 1) + 2 * p = i + 2 * p * -(n : ℤ) by ring, ih] at e
      push_cast at e ⊢
      linarith
  -- the columns and rows
  have hup : ∀ q, ∀ s ∈ Icc (τ (2 * q)) (τ (2 * q + 1)), 0 ≤ L 0 s 2 := by
    intro q s hs
    rcases eq_or_lt_of_le hs.1 with rfl | h1
    · exact (hzero _).ge
    rcases eq_or_lt_of_le hs.2 with rfl | h2
    · exact (hzero _).ge
    exact (hpos q s ⟨h1, h2⟩).le
  have hdown : ∀ q, ∀ s ∈ Icc (τ (2 * q + 1)) (τ (2 * q + 2)), L 0 s 2 ≤ 0 := by
    intro q s hs
    rcases eq_or_lt_of_le hs.1 with rfl | h1
    · exact (hzero _).le
    rcases eq_or_lt_of_le hs.2 with rfl | h2
    · exact (hzero _).le
    exact (hneg q s ⟨h1, h2⟩).le
  choose A hA using fun q => hS.column (τ (2 * q)) (hzero _).ge
  choose B hB using fun q => hS.row (τ (2 * q + 1)) (hzero _).le
  have hcol : ∀ q, ∀ s ∈ Icc (τ (2 * q)) (τ (2 * q + 1)), IsColumn g d r η (L 0 s) (A q) :=
    fun q s hs => IsColumn.of_isPreconnected hη h hdiff.continuous isPreconnected_Icc
      (fun x hx => hS.column x (hup q x hx)) (left_mem_Icc.2 (hτ (lt_add_one _)).le) hs (hA q)
  have hrow : ∀ q, ∀ s ∈ Icc (τ (2 * q + 1)) (τ (2 * q + 2)), IsRow g d r η (L 0 s) (B q) :=
    fun q s hs => IsRow.of_isPreconnected hη h hdiff.continuous isPreconnected_Icc
      (fun x hx => hS.row x (hdown q x hx))
      (left_mem_Icc.2 (hτ.monotone (by omega))) hs (hB q)
  have hA' : ∀ q, IsColumn g d r η (L 0 (τ (2 * q + 1))) (A q) := fun q =>
    hcol q _ (right_mem_Icc.2 (hτ (lt_add_one _)).le)
  have hB' : ∀ q, IsRow g d r η (L 0 (τ (2 * q))) (B (q - 1)) := fun q => by
    have := hrow (q - 1) _ (right_mem_Icc.2 (hτ.monotone (by omega)))
    rwa [show 2 * (q - 1) + 2 = 2 * q by ring] at this
  have hX : ∀ q, (A q, B (q - 1)) ∈ xMarks g d r η := fun q => by
    obtain ⟨⟨x, y⟩, hx, hy, hM | hM⟩ := hS.switch _ (hzero (2 * q))
    · rw [(hA q).unique hη h hx, (hB' q).unique hη h hy]
      exact hM.2
    · exact absurd (hd q).1 hM.1.not_gt
  have hO : ∀ q, (A q, B q) ∈ oMarks g d r η := fun q => by
    obtain ⟨⟨x, y⟩, hx, hy, hM | hM⟩ := hS.switch _ (hzero (2 * q + 1))
    · exact absurd (hd q).2 hM.1.not_gt
    · rw [(hA' q).unique hη h hx, (hB q).unique hη h hy]
      exact hM.2
  -- equal marks
  have hinj : ∀ {i j : ℤ} {x y x' y' : ℝ}, IsColumn g d r η (L 0 (τ i)) x →
      IsRow g d r η (L 0 (τ i)) y → IsColumn g d r η (L 0 (τ j)) x' →
      IsRow g d r η (L 0 (τ j)) y' → (x, y) = (x', y') → ∃ n : ℤ, i = j + 2 * p * n := by
    intro i j x y x' y' h1 h2 h3 h4 e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨n, hn⟩ := hS.inj _ _ (x, y) (hzero i) (hzero j) h1 h2 h3 h4
    exact ⟨n, hτ.injective (by rw [hn, hτint])⟩
  have hneV : ∀ q, (A q, B (q - 1)) ≠ (A q, B q) := fun q e => by
    obtain ⟨n, hn⟩ := hinj (hA q) (hB' q) (hA' q) (hB q) e
    rw [mul_assoc] at hn
    omega
  have hneH : ∀ q, (A q, B q) ≠ (A (q + 1), B q) := fun q e => by
    obtain ⟨n, hn⟩ := hinj (hA' q) (hB q) (hA (q + 1))
      (by simpa using hB' (q + 1)) e
    rw [mul_assoc] at hn
    omega
  have hperP : ∀ q q', (p : ℤ) ∣ q - q' → ∀ i, L 0 (τ (2 * q + i)) = L 0 (τ (2 * q' + i)) := by
    rintro q q' ⟨n, hn⟩ i
    rw [show 2 * q + i = 2 * q' + i + 2 * p * n by linarith, hτint]
    exact hS.periodic.int_mul n _
  have hAiff : ∀ q q', A q = A q' ↔ (p : ℤ) ∣ q - q' := by
    intro q q'
    refine ⟨fun e => ?_, fun hd' => ?_⟩
    · rcases h.column_two hr hδ hη (Or.inl (hX q)) (Or.inr (hO q)) (Or.inl (hX q')) rfl e.symm
        with e' | e' | e'
      · exact absurd e' (hneV q)
      · obtain ⟨n, hn⟩ := hinj (hA q) (hB' q) (hA q') (hB' q') e'
        exact ⟨n, by rw [mul_assoc] at hn; omega⟩
      · obtain ⟨n, hn⟩ := hinj (hA' q) (hB q) (hA q') (hB' q') e'
        rw [mul_assoc] at hn
        omega
    · have e := hperP q q' hd' 0
      simp only [add_zero] at e
      exact (hA q).unique hη h (e ▸ hA q')
  have hBiff : ∀ q q', B q = B q' ↔ (p : ℤ) ∣ q - q' := by
    intro q q'
    refine ⟨fun e => ?_, fun hd' => ?_⟩
    · rcases h.row_two hr hδ hη (Or.inr (hO q))
        (Or.inl (show (A (q + 1), B q) ∈ xMarks g d r η by simpa using hX (q + 1)))
        (Or.inr (hO q')) rfl e.symm with e' | e' | e'
      · exact absurd e' (hneH q)
      · obtain ⟨n, hn⟩ := hinj (hA' q) (hB q) (hA' q') (hB q') e'
        exact ⟨n, by rw [mul_assoc] at hn; omega⟩
      · obtain ⟨n, hn⟩ := hinj (hA (q + 1)) (by simpa using hB' (q + 1)) (hA' q') (hB q') e'
        rw [mul_assoc] at hn
        omega
    · exact (hB q).unique hη h ((hperP q q' hd' 1).symm ▸ hB q')
  -- the directions
  have hV : ∀ q, ∀ s ∈ Ioo (τ (2 * q)) (τ (2 * q + 1)),
      0 < (B q - B (q - 1)) * deriv (fun t => L 0 t 1) s := by
    intro q s hs
    refine mul_deriv_pos_of_ne_zero (hcont 1)
      (fun t ht => by rw [hco]; exact hS.deriv_one t (hpos q t ht)) hs ?_
    obtain ⟨j, hj, l, h1, -, -, e⟩ := hB q
    obtain ⟨j', hj', l', h1', -, -, e'⟩ := hB' q
    have hne := h.column_lines_ne hr hδ hη (Or.inr (hO q)) (Or.inl (hX q)) (hneV q).symm rfl
      hj hj' (isOffset_offsetY _ _ _) (isOffset_offsetY _ _ _) e e'
    refine mul_pos_of_near hη.pos (hη.gap_Y j hj j' hj' l l' hne) ?_ ?_ ?_ ?_
    · rw [e]; exact abs_line_sub_le hη.pos (isOffset_offsetY _ _ _)
    · rw [e']; exact abs_line_sub_le hη.pos (isOffset_offsetY _ _ _)
    · linarith [hη.pos]
    · linarith [hη.pos]
  have hH : ∀ q, ∀ s ∈ Ioo (τ (2 * q + 1)) (τ (2 * q + 2)),
      0 < (A (q + 1) - A q) * deriv (fun t => L 0 t 0) s := by
    intro q s hs
    refine mul_deriv_pos_of_ne_zero (hcont 0)
      (fun t ht => by rw [hco]; exact hS.deriv_zero t (hneg q t ht)) hs ?_
    have hA2 : IsColumn g d r η (L 0 (τ (2 * q + 2))) (A (q + 1)) := by
      simpa [mul_add] using hA (q + 1)
    obtain ⟨j, hj, l, h1, -, -, e⟩ := hA2
    obtain ⟨j', hj', l', h1', -, -, e'⟩ := hA' q
    have hne := h.row_lines_ne hr hδ hη
      (Or.inl (show (A (q + 1), B q) ∈ xMarks g d r η by simpa using hX (q + 1)))
      (Or.inr (hO q)) (hneH q).symm rfl hj hj' (isOffset_offsetX _ _ _) (isOffset_offsetX _ _ _)
      e e'
    refine mul_pos_of_near hη.pos (hη.gap_X j hj j' hj' l l' hne) ?_ ?_ ?_ ?_
    · rw [e]; exact abs_line_sub_le hη.pos (isOffset_offsetX _ _ _)
    · rw [e']; exact abs_line_sub_le hη.pos (isOffset_offsetX _ _ _)
    · linarith [hη.pos]
    · linarith [hη.pos]
  -- the separations
  have hsepV : ∀ q q', ¬ (p : ℤ) ∣ q - q' →
      (∀ s ∈ Icc (τ (2 * q)) (τ (2 * q + 1)), ∀ s' ∈ Icc (τ (2 * q')) (τ (2 * q' + 1)),
        0 < (A q - A q') * (L 0 s 0 - L 0 s' 0)) ∨
      ∀ u ∈ ({B (q - 1), B q} : Set ℝ), ∀ u' ∈ ({B (q' - 1), B q'} : Set ℝ),
        ∀ s ∈ Icc (τ (2 * q)) (τ (2 * q + 1)), ∀ s' ∈ Icc (τ (2 * q')) (τ (2 * q' + 1)),
          0 < (u - u') * (L 0 s 1 - L 0 s' 1) := by
    intro q q' hqq
    have hend : ∀ q, ∀ u ∈ ({B (q - 1), B q} : Set ℝ),
        ∃ P ∈ L 0 '' Icc (τ (2 * q)) (τ (2 * q + 1)), IsRow g d r η P u := by
      rintro q u (rfl | rfl)
      exacts [⟨_, mem_image_of_mem _ (left_mem_Icc.2 (hτ (lt_add_one _)).le), hB' q⟩,
        ⟨_, mem_image_of_mem _ (right_mem_Icc.2 (hτ (lt_add_one _)).le), hB q⟩]
    refine Or.imp (fun H s hs s' hs' => H _ (mem_image_of_mem _ hs) _ (mem_image_of_mem _ hs'))
      (fun H u hu u' hu' s hs s' hs' =>
        H u hu u' hu' _ (mem_image_of_mem _ hs) _ (mem_image_of_mem _ hs'))
      (h.column_separated hr hδ hη (forall_mem_image.2 (hcol q)) (forall_mem_image.2 (hcol q'))
        (fun e => hqq ((hAiff q q').1 e)) (hend q) (hend q'))
  have hsepH : ∀ q q', ¬ (p : ℤ) ∣ q - q' →
      (∀ s ∈ Ioo (τ (2 * q + 1)) (τ (2 * q + 2)),
        ∀ s' ∈ Ioo (τ (2 * q' + 1)) (τ (2 * q' + 2)),
          0 < (B q - B q') * (L 0 s 1 - L 0 s' 1)) ∨
      ∀ u ∈ ({A q, A (q + 1)} : Set ℝ), ∀ u' ∈ ({A q', A (q' + 1)} : Set ℝ),
        ∀ s ∈ Ioo (τ (2 * q + 1)) (τ (2 * q + 2)),
          ∀ s' ∈ Ioo (τ (2 * q' + 1)) (τ (2 * q' + 2)),
            0 < (u - u') * (L 0 s 0 - L 0 s' 0) := by
    intro q q' hqq
    have hend : ∀ q, ∀ u ∈ ({A q, A (q + 1)} : Set ℝ),
        ∃ P ∈ L 0 '' Icc (τ (2 * q + 1)) (τ (2 * q + 2)), IsColumn g d r η P u := by
      rintro q u (rfl | rfl)
      exacts [⟨_, mem_image_of_mem _ (left_mem_Icc.2 (hτ.monotone (by omega))), hA' q⟩,
        ⟨_, mem_image_of_mem _ (right_mem_Icc.2 (hτ.monotone (by omega))),
          by simpa [mul_add] using hA (q + 1)⟩]
    refine Or.imp
      (fun H s hs s' hs' => H _ (mem_image_of_mem _ (Ioo_subset_Icc_self hs)) _
        (mem_image_of_mem _ (Ioo_subset_Icc_self hs')))
      (fun H u hu u' hu' s hs s' hs' => H u hu u' hu' _
        (mem_image_of_mem _ (Ioo_subset_Icc_self hs)) _
        (mem_image_of_mem _ (Ioo_subset_Icc_self hs')))
      (h.row_separated hr hδ hη (forall_mem_image.2 (hrow q)) (forall_mem_image.2 (hrow q'))
        (fun e => hqq ((hBiff q q').1 e)) (hend q) (hend q'))
  -- the diagram
  obtain ⟨n, G, α, β, col, L', hn, hα, hβ, hαcol, hβO, hβX, -, -, hsurj, hlink, hiso⟩ :=
    Grid.Diagram.exists_isGridLink_isotopic_of_separated L (fun _ => p) (fun _ => τ)
      (fun _ => A) (fun _ => B) (fun _ => hp) (fun _ => hτ) (fun _ => hτper)
      (fun c c' q q' => by simp [hAiff, Subsingleton.elim c c'])
      (fun c c' q q' => by simp [hBiff, Subsingleton.elim c c'])
      (fun c i => by rw [Subsingleton.elim c 0]; exact hzero i)
      (fun c q => by simp only [Subsingleton.elim c 0, hco]; exact hd q)
      (fun c q s hs => by rw [Subsingleton.elim c 0]; exact ⟨hV q s hs, hpos q s hs⟩)
      (fun c q s hs => by rw [Subsingleton.elim c 0]; exact ⟨hH q s hs, hneg q s hs⟩)
      (fun c c' q q' hne => by
        rw [Subsingleton.elim c 0, Subsingleton.elim c' 0] at hne ⊢
        exact hsepV q q' fun hd' => hne ⟨rfl, hd'⟩)
      (fun c c' q q' hne => by
        rw [Subsingleton.elim c 0, Subsingleton.elim c' 0] at hne ⊢
        exact hsepH q q' fun hd' => hne ⟨rfl, hd'⟩)
  refine ⟨n, G, α, β, fun c => col c 0, L', hn one_pos, hα, hβ, ?_, ?_, hlink, hiso⟩
  · refine Subset.antisymm (range_subset_iff.2 fun i => ?_) fun M hM => ?_
    · obtain ⟨c, q, rfl⟩ := hsurj i
      simp only [hαcol, hβX]
      exact hX q
    · obtain ⟨θ, hθ, hθ', hx, hy⟩ := hS.exists_x M hM
      obtain ⟨i, rfl⟩ := hrange.superset hθ
      obtain ⟨q, rfl | rfl⟩ := Int.even_or_odd' i
      · exact ⟨col 0 q, by simp only [hαcol, hβX, (hA q).unique hη h hx,
          (hB' q).unique hη h hy]⟩
      · exact absurd (hd q).2 hθ'.not_gt
  · refine Subset.antisymm (range_subset_iff.2 fun i => ?_) fun M hM => ?_
    · obtain ⟨c, q, rfl⟩ := hsurj i
      simp only [hαcol, hβO]
      exact hO q
    · obtain ⟨θ, hθ, hθ', hx, hy⟩ := hS.exists_o M hM
      obtain ⟨i, rfl⟩ := hrange.superset hθ
      obtain ⟨q, rfl | rfl⟩ := Int.even_or_odd' i
      · exact absurd (hd q).1 hθ'.not_gt
      · exact ⟨col 0 q, by simp only [hαcol, hβO, (hA' q).unique hη h hx,
          (hB q).unique hη h hy]⟩

end Knot.SpineModel

end
