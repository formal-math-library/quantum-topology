/-
The charts at the crossings of a code in its glued squares.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Regions
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.FloerAnalysis.IND.Chart
import Canon.Lemmas.FloerAnalysis.LSP.DiscFamilies

/-!
# Charts at the crossings

The chart of the glued squares at a crossing, enlarged four times, has the quarter of radius `1/4`
of each big square there as the quarter of the unit disc at the end of that square.  The curves of
a set of ends are the axes of their ends in it.

## Main definitions

* `FloerTheory.BorderedUniqueness.Realise.crossingChart`: the chart at a crossing.

## Main results

* `FloerTheory.BorderedUniqueness.Realise.crossingChart_spec`: it is adapted and onto the unit disc.
* `FloerTheory.BorderedUniqueness.Realise.symm_mem_curveSet_iff`: the curves in it.
* `FloerTheory.BorderedUniqueness.Realise.areCoherentlyOriented_crossingChart`: one orientation.
-/

noncomputable section

open Set Function Equiv Metric Complex HeegaardFloer
open scoped Manifold ContDiff

namespace FloerTheory.BorderedUniqueness.Realise

variable {m : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
variable (he : Involutive edge) (σ : Perm (Fin m × ZMod 4))

/-- The chart at a crossing exists. -/
theorem exists_crossingChart (p : Fin m) :
    ∃ χ : OpenPartialHomeomorph (codeSquares he σ).Space ℂ, (codeSquares he σ).IsAdapted χ ∧
      χ.target = ball 0 1 ∧ ∀ (j : ZMod 4) (w : ℂ), 0 ≤ w.re → 0 ≤ w.im → ‖w‖ < 1 →
        bigPt (facePerm edge he) σ (p, j) (w / 4) ∈ χ.source ∧
          χ (bigPt (facePerm edge he) σ (p, j) (w / 4)) = turn j * w := by
  set S := codeSquares he σ
  set c : Sub m × ZMod 4 := (((p, 0), 0), 0)
  obtain ⟨e, hea, hes, het, hee⟩ := S.exists_vert_chart c (r := 1 / 4) (by norm_num) (by norm_num)
  have hrot : ∀ j : ℕ, S.rot^[j] c = (((p, (j : ZMod 4)), 0), 0) := by
    intro j
    induction j with
    | zero => simp [c]
    | succ j ih =>
      rw [iterate_succ_apply', ih, rot_zero, sideMap_symm_zero]
      simp
  have hord : S.order c = 4 := order_crossing (p, 0)
  refine ⟨e.transHomeomorph (Homeomorph.mulLeft₀ 4 (by norm_num)),
    hea.transHomeomorph (a := 4) (b := 0) (by norm_num) (fun w => by simp), ?_, ?_⟩
  · rw [OpenPartialHomeomorph.transHomeomorph_target, het, hord]
    ext z
    simp
  intro j w hre him hw
  have hre1 := (abs_re_le_norm w).trans_lt hw
  have him1 := (abs_im_le_norm w).trans_lt hw
  rw [abs_lt] at hre1 him1
  set z : ℂ := vertex 0 + w / 4 with hz
  have hzs : z ∈ square := by
    rw [(cornerCoord_re_im 0 z).1]
    have : cornerCoord 0 z = w / 4 := by simp [cornerCoord, z, turn_zero]
    rw [this]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> linarith
  have hbig : bigPt (facePerm edge he) σ (p, j) (w / 4) = S.pt ⟨((p, j), 0), ⟨z, hzs⟩⟩ := by
    rw [← bigPt_toBig (p, j) 0 hzs]
    congr 1
    simp [toBig, z, vertex, sidePoint, turn_zero]
    ring
  set i : Fin (S.order c) := ⟨j.val, by rw [hord]; exact ZMod.val_lt j⟩
  have hci : S.cornerAt c i = (((p, j), 0), 0) := by
    rw [SquareGluing.cornerAt, hrot]
    simp [i]
  have hd : (⟨((p, j), 0), ⟨z, hzs⟩⟩ : S.Point) ∈
      S.openDisc (S.cornerAt c i).1 (vertex (S.cornerAt c i).2) (1 / 4) := by
    refine ⟨by rw [hci], ?_⟩
    rw [hci, Complex.dist_eq]
    simp only [z, add_sub_cancel_left, norm_div, Complex.norm_ofNat]
    linarith
  rw [hbig]
  refine ⟨?_, ?_⟩
  · rw [OpenPartialHomeomorph.transHomeomorph_source, hes]
    exact mem_image_of_mem _ (mem_iUnion.2 ⟨i, hd⟩)
  · rw [OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply,
      hee i _ (S.openDisc_subset_disc _ _ _ hd), SquareGluing.vertFun,
      show (i : ℕ) = j.val from rfl, hord, hci, SquareGluing.branch_four]
    simp [cornerCoord, z, turn]
    ring

/-- The chart at a crossing. -/
def crossingChart (p : Fin m) : OpenPartialHomeomorph (codeSquares he σ).Space ℂ :=
  (exists_crossingChart he σ p).choose

theorem crossingChart_spec (p : Fin m) :
    (codeSquares he σ).IsAdapted (crossingChart he σ p) ∧
      (crossingChart he σ p).target = ball 0 1 ∧
      ∀ (j : ZMod 4) (w : ℂ), 0 ≤ w.re → 0 ≤ w.im → ‖w‖ < 1 →
        bigPt (facePerm edge he) σ (p, j) (w / 4) ∈ (crossingChart he σ p).source ∧
          crossingChart he σ p (bigPt (facePerm edge he) σ (p, j) (w / 4)) = turn j * w :=
  (exists_crossingChart he σ p).choose_spec

variable {he σ}

theorem symm_turn_mul (p : Fin m) (j : ZMod 4) {w : ℂ} (hre : 0 ≤ w.re) (him : 0 ≤ w.im)
    (hw : ‖w‖ < 1) :
    (crossingChart he σ p).symm (turn j * w) = bigPt (facePerm edge he) σ (p, j) (w / 4) := by
  obtain ⟨h1, h2⟩ := (crossingChart_spec he σ p).2.2 j w hre him hw
  rw [← h2, (crossingChart he σ p).left_inv h1]

theorem symm_zero (p : Fin m) :
    (crossingChart he σ p).symm 0 = bigPt (facePerm edge he) σ (p, 0) 0 := by
  simpa using symm_turn_mul (he := he) (σ := σ) p 0 (w := 0) le_rfl le_rfl (by simp)

theorem turn_mul_re_im (j : ZMod 4) (w : ℂ) :
    ((turn j * w).re = if j = 0 then w.re else if j = 1 then -w.im else if j = 2 then -w.re
      else w.im) ∧
    ((turn j * w).im = if j = 0 then w.im else if j = 1 then w.re else if j = 2 then -w.im
      else -w.re) := by
  rcases zmod_four_cases j with rfl | rfl | rfl | rfl <;>
    simp +decide [turn_zero, turn_one, turn_two, turn_three]

/-- Every number is in one of the four closed quadrants. -/
theorem exists_quadrant (z : ℂ) : ∃ j : ZMod 4, ∃ w : ℂ, 0 ≤ w.re ∧ 0 ≤ w.im ∧ ‖w‖ = ‖z‖ ∧
    z = turn j * w := by
  have h : ∀ j : ZMod 4, turn j * (turn (-j) * z) = z := fun j => by
    rw [← mul_assoc, ← turn_add, add_neg_cancel, turn_zero, one_mul]
  have hn : ∀ j : ZMod 4, ‖turn j * z‖ = ‖z‖ := fun j => by rw [norm_mul, norm_turn, one_mul]
  have hm : ∀ j : ZMod 4, ∀ a b : ℝ, (turn (-j) * z).re = a → (turn (-j) * z).im = b → 0 ≤ a →
      0 ≤ b → ∃ w : ℂ, 0 ≤ w.re ∧ 0 ≤ w.im ∧ ‖w‖ = ‖z‖ ∧ z = turn j * w :=
    fun j a b ha hb ha' hb' => ⟨turn (-j) * z, ha ▸ ha', hb ▸ hb', hn _, (h j).symm⟩
  rcases le_total 0 z.re with h1 | h1 <;> rcases le_total 0 z.im with h2 | h2
  · exact ⟨0, hm 0 z.re z.im (by simp [turn_zero]) (by simp [turn_zero]) h1 h2⟩
  · refine ⟨3, hm 3 (-z.im) z.re ?_ ?_ (by linarith) h1⟩ <;>
      simp [show -(3 : ZMod 4) = 1 from rfl, turn_one]
  · refine ⟨1, hm 1 z.im (-z.re) ?_ ?_ h2 (by linarith)⟩ <;>
      simp [show -(1 : ZMod 4) = 3 from rfl, turn_three]
  · refine ⟨2, hm 2 (-z.re) (-z.im) ?_ ?_ (by linarith) (by linarith)⟩ <;>
      simp [show -(2 : ZMod 4) = 2 from rfl, turn_two]

/-- Near a crossing every point is in a big square there. -/
theorem exists_of_mem_source {p : Fin m} {x : (codeSquares he σ).Space}
    (hx : x ∈ (crossingChart he σ p).source) : ∃ j : ZMod 4, ∃ w : ℂ, 0 ≤ w.re ∧ 0 ≤ w.im ∧
      ‖w‖ < 1 ∧ x = bigPt (facePerm edge he) σ (p, j) (w / 4) ∧
        crossingChart he σ p x = turn j * w := by
  have hx' := (crossingChart he σ p).map_source hx
  obtain ⟨-, htgt, -⟩ := crossingChart_spec he σ p
  rw [htgt, mem_ball_zero_iff] at hx'
  obtain ⟨j, w, hre, him, hn, hz⟩ := exists_quadrant (crossingChart he σ p x)
  refine ⟨j, w, hre, him, hn ▸ hx', ?_, hz⟩
  rw [← symm_turn_mul p j hre him (hn ▸ hx'), ← hz, (crossingChart he σ p).left_inv hx]

theorem quarter_mem_bigSquare {w : ℂ} (hre : 0 ≤ w.re) (him : 0 ≤ w.im) (hw : ‖w‖ < 1) :
    w / 4 ∈ bigSquare := by
  have hre1 := (abs_re_le_norm w).trans_lt hw
  have him1 := (abs_im_le_norm w).trans_lt hw
  rw [abs_lt] at hre1 him1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> linarith

/-- In the chart at a crossing the curves of a set of ends are the axes of the ends there. -/
theorem symm_mem_curveSet_iff {D : Set (Fin m × ZMod 4)} (hD : ∀ d ∈ D, edge d ∈ D)
    (h2 : ∀ d ∈ D, (d.1, d.2 + 2) ∈ D) {p : Fin m} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (crossingChart he σ p).symm z ∈ curveSet he σ D ↔
      (z.im = 0 ∧ (p, 0) ∈ D) ∨ (z.re = 0 ∧ (p, 1) ∈ D) := by
  obtain ⟨j, w, hre, him, hn, rfl⟩ := exists_quadrant z
  rw [mem_ball_zero_iff, ← hn] at hz
  rw [symm_turn_mul p j hre him hz, mem_curveSet_iff hD h2 (quarter_mem_bigSquare hre him hz)]
  have htwo : ∀ i : ZMod 4, (p, i + 2) ∈ D ↔ (p, i) ∈ D := fun i => ⟨fun h => by
    have := h2 _ h
    rwa [add_assoc, show (2 : ZMod 4) + 2 = 0 from rfl, add_zero] at this, h2 (p, i)⟩
  have h20 := htwo 0
  have h31 := htwo 1
  rw [zero_add] at h20
  rw [show (1 : ZMod 4) + 2 = 3 from rfl] at h31
  obtain ⟨hr, hi⟩ := turn_mul_re_im j w
  rw [hr, hi]
  rcases zmod_four_cases j with rfl | rfl | rfl | rfl <;>
    simp +decide [h20, h31, show (1 : ZMod 4) + 1 = 2 from rfl,
      show (2 : ZMod 4) + 1 = 3 from rfl, show (3 : ZMod 4) + 1 = 0 from rfl, or_comm]

/-- The quarters of the chart at a crossing are in the big squares there. -/
theorem cornerSet_crossingChart (p : Fin m) (j : ZMod 4) :
    cornerSet (FloerAnalysis.CornerChart.onUniv (crossingChart he σ p)) j =
      (fun w => bigPt (facePerm edge he) σ (p, j) (w / 4)) ''
        {w | 0 < w.re ∧ 0 < w.im ∧ ‖w‖ < 1} := by
  have hsec : ∀ z : ℂ, z ∈ sector j ↔ ∃ w : ℂ, 0 < w.re ∧ 0 < w.im ∧ ‖w‖ < 1 ∧ z = turn j * w := by
    intro z
    have h1 : (-I) ^ j.val * turn j = 1 := by simp [turn, ← mul_pow]
    constructor
    · rintro ⟨hn, hre, him⟩
      refine ⟨z * (-I) ^ j.val, hre, him, by simpa using hn, ?_⟩
      rw [mul_left_comm, mul_comm (turn j), h1, mul_one]
    · rintro ⟨w, hre, him, hn, rfl⟩
      have h3 : turn j * w * (-I) ^ j.val = w := by
        rw [mul_right_comm, mul_comm (turn j), h1, one_mul]
      exact ⟨by simpa [norm_turn] using hn, h3.symm ▸ hre, h3.symm ▸ him⟩
  ext x
  simp only [cornerSet, mem_image, hsec, FloerAnalysis.CornerChart.onUniv_symm_apply, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨w, hre, him, hn, rfl⟩, rfl⟩
    exact ⟨w, ⟨hre, him, hn⟩, (symm_turn_mul p j hre.le him.le hn).symm⟩
  · rintro ⟨w, ⟨hre, him, hn⟩, rfl⟩
    exact ⟨_, ⟨w, hre, him, hn, rfl⟩, symm_turn_mul p j hre.le him.le hn⟩

/-- The charts at the crossings induce one orientation. -/
theorem areCoherentlyOriented_crossingChart [PreconnectedSpace (codeSquares he σ).Space] :
    AreCoherentlyOriented fun p =>
      FloerAnalysis.CornerChart.onUniv (crossingChart he σ p) := by
  refine FloerAnalysis.LSP.areCoherentlyOriented_of_isPositive (fun p q hq => ?_)
    fun p => (crossingChart_spec he σ p).2.1
  have hmem := IsManifold.subset_maximalAtlas (I := 𝓘(ℂ)) (n := ω)
    ((codeSquares he σ).mem_atlas_iff.2 (crossingChart_spec he σ p).1)
  have hd := FloerAnalysis.ChartChange.hasStrictDerivAt (IsManifold.chart_mem_maximalAtlas q)
    hmem (mem_chart_source ℂ q) hq
  exact ⟨_, hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ,
    FloerAnalysis.Cells.area_mul_pos (FloerAnalysis.ChartChange.deriv_ne_zero
      (IsManifold.chart_mem_maximalAtlas q) hmem (mem_chart_source ℂ q) hq)⟩

end FloerTheory.BorderedUniqueness.Realise

end
