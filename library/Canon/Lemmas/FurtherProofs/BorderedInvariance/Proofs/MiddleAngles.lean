/-
Bordered diagrams whose ends are at the middles of the sides of the polygon.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.DiagramCurves
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SideFrames
import Canon.Lemmas.FurtherProofs.BorderedInvariance.MatchedAdmissible
import Canon.Lemmas.FurtherProofs.BorderedInvariance.Proofs.TurnedDiagram

/-!
# Middle angles

The diagram with turned ends represents the manifolds that the diagram represents.  So every
diagram is identified with one that represents the same manifolds and whose arcs leave the puncture
at the middle angles of the polygon.

## Main results

* `FurtherProofs.BorderedInvariance.EndTurn.represents_iff`: the turned diagram represents the
  same manifolds.
* `FurtherProofs.BorderedInvariance.exists_middleAngles`: diagrams with the middle angles.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric BorderedFloer BorderedFloer.PointedMatchedCircle FloerAnalysis
  Sutured

noncomputable section

namespace FurtherProofs.BorderedInvariance

universe u

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {b : Fin (4 * k) → ℝ} {Y : Type u} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
  {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y}

omit [T2Space Y] in
/-- A frame with the first two vectors combined by a matrix of positive determinant is positive
when the frame is. -/
theorem isPositiveFrame_combine {p : Y} {x y u : TangentSpace (𝓡∂ 3) p}
    (h : IsPositiveFrame o p ![x, y, u]) {a b c d : ℝ} (hd : 0 < a * d - b * c) :
    IsPositiveFrame o p ![a • x + b • y, c • x + d • y, u] := by
  have hrot : ∀ x y u : TangentSpace (𝓡∂ 3) p, frameDet ![x, y, u] = frameDet ![u, x, y] :=
    FloerTheory.BorderedSides.spaceDet_rotate
  rw [isPositiveFrame_iff_det, hrot] at h ⊢
  rw [frameDet_combine, mul_left_comm]
  exact mul_pos hd h

namespace EndMatch

variable {H' : AnalyticBorderedDiagram Z} (e : EndMatch H H')

omit [T2Space Y] in
/-- A surface parametrised through an orientation preserving map keeps its coorientation. -/
theorem isCooriented_comp {g : H.Surface → Y} {S : Set Y} (h : H.IsCooriented o g S)
    (hg : ∀ x ≠ H.puncture, MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 3) g x) :
    H'.IsCooriented o (g ∘ e.map.symm) S := by
  intro x hx
  set y := e.map.symm x with hy
  have hyp : y ≠ H.puncture := fun h' => hx (e.symm.map_eq_puncture_iff.1 h')
  obtain ⟨γ, B, hγ0, hγS, hγd, h2, h0, h1, hor⟩ := h y hyp
  have hm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.map.symm x :=
    (e.contMDiffAt_symm hx).mdifferentiableAt (by simp)
  set A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.map.symm x with hA
  have hdet : 0 < A.det := e.symm.positive x hx
  let D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g y
  have hchain : ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (g ∘ e.map.symm) x v :
      EuclideanSpace ℝ (Fin 3)) = (A v).re • D 1 + (A v).im • D Complex.I := fun v => by
    have hv : A v = (A v).re • (1 : ℂ) + (A v).im • Complex.I :=
      Complex.ext (by simp) (by simp)
    refine (DFunLike.congr_fun (mfderiv_comp (f := e.map.symm) (g := g) x (hg y hyp) hm) v).trans
      ((congrArg D hv).trans ?_)
    rw [map_add, map_smul, map_smul]
  have hpos : IsPositiveFrame o (g y) ![mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g y (1 : ℂ),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) g y Complex.I,
      (mfderiv 𝓘(ℝ) (𝓡∂ 3) γ 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))] :=
    ⟨B, fun i => by
      obtain ⟨i, rfl⟩ := (finCongr finrank_euclideanSpace_fin.symm).surjective i
      fin_cases i
      exacts [h0, h1, h2], hor⟩
  obtain ⟨B', hB', hor'⟩ := isPositiveFrame_combine hpos (a := (A 1).re) (b := (A 1).im)
    (c := (A Complex.I).re) (d := (A Complex.I).im) (by
      rw [det_eq_im_conj_mul] at hdet
      simpa [Complex.mul_im] using hdet)
  refine ⟨γ, B', hγ0, hγS, hγd, hB' _, ?_, ?_, hor'⟩
  · exact (hB' _).trans (hchain 1).symm
  · exact (hB' _).trans (hchain Complex.I).symm

/-- **An identification that near the puncture changes only the directions** and the scale keeps
the manifolds that the diagram represents. -/
theorem represents {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (hpolar : ∀ t, AnalyticBorderedDiagram.IsTurn H.angle t →
      ∃ t', AnalyticBorderedDiagram.IsTurn H'.angle t' ∧ ∀ a ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ico 0 ε,
        e.map (H.endChart.symm ((s * r : ℝ) * Complex.exp (t a * Complex.I))) =
          H'.endChart.symm (r * Complex.exp (t' a * Complex.I)))
    (h : H.Represents o φ) : H'.Represents o φ := by
  obtain ⟨hM, g, Hα, Hβ, t, hsmooth, hemb, ht, hcont, hU, hI, hbd, hfβ, hfα, hdβ, hdα, hdarc,
    hco⟩ := h
  obtain ⟨t', ht', hpolar⟩ := hpolar t ht
  have hne : ∀ x ≠ H'.puncture, e.map.symm x ≠ H.puncture := fun x hx h' =>
    hx (e.symm.map_eq_puncture_iff.1 h')
  have hback : ∀ s, (g ∘ e.map.symm) '' (e.map '' s) = g '' s := fun s => by
    rw [image_comp]
    exact congrArg (g '' ·) (e.map.toEquiv.symm_image_image s)
  have hpc : e.map '' {H.puncture}ᶜ = {H'.puncture}ᶜ := by
    rw [image_compl_eq e.map.bijective, image_singleton, e.map_puncture]
  have hS : (g ∘ e.map.symm) '' {H'.puncture}ᶜ = g '' {H.puncture}ᶜ := by
    rw [← hpc, hback]
  have hgenus : H'.alphaCount = H.alphaCount := (Fin.equiv_iff_eq.1 ⟨e.alphaPerm⟩).symm
  have hg : ∀ x ≠ H'.puncture, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ (g ∘ e.map.symm) x := fun x hx =>
    (hsmooth _ (hne x hx)).2.1.comp x (e.contMDiffAt_symm hx)
  refine ⟨hM, g ∘ e.map.symm, Hα, Hβ, t', fun x hx => ⟨(hsmooth _ (hne x hx)).1, hg x hx, ?_⟩, ?_,
    ht', continuousOn_of_locally_continuousOn fun v hv => ?_, hU, ?_, hbd, ?_, ?_, fun j => ?_,
    fun i => ?_, fun i => ?_,
    e.isCooriented_comp hco fun x hx => (hsmooth x hx).2.1.mdifferentiableAt (by simp)⟩
  · rw [mfderiv_comp (f := e.map.symm) (g := g) x
      ((hsmooth _ (hne x hx)).2.1.mdifferentiableAt (by simp))
      ((e.contMDiffAt_symm hx).mdifferentiableAt (by simp))]
    exact (hsmooth _ (hne x hx)).2.2.comp ((fun (L : ℂ →L[ℝ] ℂ) (hd : L.det ≠ 0) =>
      (L.toContinuousLinearEquivOfDetNeZero hd).injective) _ (e.symm.positive x hx).ne')
  · exact hemb.comp (e.map.symm.subtype fun x =>
      (not_congr e.symm.map_eq_puncture_iff).symm).isEmbedding
  · rcases hv.2.1.eq_or_lt with h0 | h0
    · refine ⟨{w | w.2 < min ε s⁻¹}, isOpen_lt continuous_snd continuous_const,
        h0.symm.trans_lt (lt_min hε (inv_pos.2 hs)), ?_⟩
      refine (hcont.comp (f := fun w : ℝ × ℝ => (w.1, s * w.2)) (by fun_prop) fun w hw =>
        ⟨hw.1.1, mul_nonneg hs.le hw.1.2.1, ?_⟩).congr fun w hw => ?_
      · exact (lt_inv_mul_iff₀ hs).1 ((lt_min_iff.1 hw.2).2.trans_eq (mul_one _).symm)
      · simp only [comp_apply, mul_eq_zero, hs.ne', false_or]
        refine if_congr Iff.rfl rfl (congrArg g ?_)
        rw [← hpolar _ hw.1.1 _ ⟨hw.1.2.1, (lt_min_iff.1 hw.2).1⟩, Homeomorph.symm_apply_apply]
    · refine ⟨{w | 0 < w.2}, isOpen_lt continuous_const continuous_snd, h0, ?_⟩
      have hn : ∀ w : ℝ × ℝ, 0 < w.2 →
          ‖(w.2 : ℂ) * Complex.exp ((t' w.1 : ℂ) * Complex.I)‖ = w.2 := fun w hw => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hw.le]
      have hp : ContinuousOn (fun w : ℝ × ℝ => (w.2 : ℂ) *
          Complex.exp ((t' w.1 : ℂ) * Complex.I)) (Icc 0 1 ×ˢ Ico 0 1 ∩ {w | 0 < w.2}) := by
        refine (Complex.continuous_ofReal.comp continuous_snd).continuousOn.mul ?_
        exact Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn
          (ht'.1.comp continuousOn_fst fun w hw => hw.1.1)).mul continuousOn_const)
      have htgt : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 ∩ {w : ℝ × ℝ | 0 < w.2},
          (w.2 : ℂ) * Complex.exp ((t' w.1 : ℂ) * Complex.I) ∈ H'.endChart.target := fun w hw => by
        rw [H'.endChart_spec.2.2.1, mem_ball_zero_iff, hn w hw.2]
        exact hw.1.2.2
      have hgc : ContinuousOn (g ∘ e.map.symm) {H'.puncture}ᶜ := fun x hx =>
        (hg x hx).continuousAt.continuousWithinAt
      refine (hgc.comp (H'.endChart.continuousOn_symm.comp hp htgt) fun w hw h => ?_).congr
        fun w hw => if_neg (ne_of_gt hw.2)
      have h1 := H'.endChart.right_inv (htgt w hw)
      have h2 : H'.endChart.symm _ = H'.puncture := h
      rw [h2, H'.endChart_spec.2.1] at h1
      have h3 := hn w hw.2
      rw [← h1, norm_zero] at h3
      exact hw.2.ne h3
  · rw [hS]
    exact hI
  · rw [hS, show H'.genus = H.genus from congrArg (k + ·) hgenus]
    exact hfβ
  · rw [hS, show H'.genus = H.genus from congrArg (k + ·) hgenus]
    exact hfα
  · obtain ⟨j, rfl⟩ := e.betaPerm.surjective j
    rw [hS, ← e.beta_image, hback]
    exact hdβ j
  · obtain ⟨i, rfl⟩ := e.alphaPerm.surjective i
    rw [hS, ← e.alpha_image, hback]
    exact hdα i
  · rw [hS, ← e.arc_image, ← e.map_puncture, ← image_singleton, ← image_sdiff e.map.injective,
      hback]
    exact hdarc i

end EndMatch

/-- **The turned diagram represents the manifolds of the diagram** and no others. -/
theorem EndTurn.represents_iff (T : EndTurn H b) (hb : StrictAnti b) :
    (T.diagram hb).Represents o φ ↔ H.Represents o φ := by
  have hI : ∀ {a : Fin (4 * k) → ℝ} {t : ℝ → ℝ}, AnalyticBorderedDiagram.IsTurn a t →
      ∀ x ∈ Icc (0 : ℝ) 1, t x ∈ Icc (-(2 * π)) 0 := fun ht x hx =>
    ⟨ht.2.2.2.1 ▸ ht.2.1.antitoneOn hx (right_mem_Icc.2 zero_le_one) hx.2,
      ht.2.2.1 ▸ ht.2.1.antitoneOn (left_mem_Icc.2 zero_le_one) hx hx.1⟩
  have hT : ∀ r ∈ Ico (0 : ℝ) 1, ∀ α ∈ Icc (-(2 * π)) 0,
      T.map (H.endChart.symm ((1 / 2 * r : ℝ) * Complex.exp (α * Complex.I))) =
        (T.diagram hb).endChart.symm (r * Complex.exp (T.turn α * Complex.I)) := fun r hr α hα => by
    refine (T.map_polar _ ⟨by linarith [hr.1], by linarith [hr.2]⟩ α hα).trans ?_
    refine Eq.trans ?_ (H.shrunkChart_symm_apply half_mem.1.ne' _).symm
    rw [Complex.ofReal_mul, mul_assoc]
  have hinj := T.strictMono_turn.injective
  refine ⟨(T.endMatch hb).symm.represents two_pos one_half_pos fun t ht => ?_,
    (T.endMatch hb).represents half_mem.1 one_pos fun t ht => ⟨T.turn ∘ t, ?_,
      fun a ha r hr => hT r hr _ (hI ht a ha)⟩⟩
  · have hex : ∀ a ∈ Icc (0 : ℝ) 1, ∃ α ∈ Icc (-(2 * π)) 0, T.turn α = t a := fun a ha =>
      intermediate_value_Icc (by linarith [Real.two_pi_pos]) T.continuous_turn.continuousOn
        (by rw [T.turn_full, T.turn_zero]; exact hI ht a ha)
    choose! t' ht' hTt using hex
    have hTe := T.strictMono_turn.isEmbedding_of_ordConnected
      (isPreconnected_range T.continuous_turn).ordConnected
    refine ⟨t', ⟨hTe.isInducing.continuousOn_iff.2 (ht.1.congr hTt), fun x hx y hy h =>
      T.strictMono_turn.lt_iff_lt.1 (hTt x hx ▸ hTt y hy ▸ ht.2.1 hx hy h), hinj ?_, hinj ?_,
      fun q => hinj ?_⟩, fun a ha r hr => ?_⟩
    · rw [hTt 0 (left_mem_Icc.2 zero_le_one), ht.2.2.1, T.turn_zero]
    · rw [hTt 1 (right_mem_Icc.2 zero_le_one), ht.2.2.2.1, T.turn_full]
    · have hq : (q : ℝ) + 1 ≤ (4 * k : ℕ) := by exact_mod_cast q.2
      have h0 : (0 : ℝ) ≤ q := q.1.cast_nonneg
      rw [hTt _ ⟨by positivity, div_le_one_of_le₀ (by linarith) (by linarith)⟩, ht.2.2.2.2 q,
        T.turn_angle]
      rfl
    · rw [← hTt a ha, ← hT (2 * r) ⟨by linarith [hr.1], by linarith [hr.2]⟩ _ (ht' a ha), one_div,
        inv_mul_cancel_left₀ two_ne_zero]
      exact T.map.symm_apply_apply _
  · exact ⟨T.continuous_turn.comp_continuousOn ht.1, T.strictMono_turn.comp_strictAntiOn ht.2.1,
      (congrArg T.turn ht.2.2.1).trans T.turn_zero, (congrArg T.turn ht.2.2.2.1).trans T.turn_full,
      fun q => (congrArg T.turn (ht.2.2.2.2 q)).trans (T.turn_angle q)⟩

/-- The middle angles are between the directions of the basepoint. -/
theorem neg_midAngle_mem (q : Fin (4 * k)) : -midAngle q ∈ Ioo (-(2 * π)) 0 :=
  ⟨neg_lt_neg (midAngle_mem q).2, neg_neg_of_pos (midAngle_mem q).1⟩

/-- **Every diagram is identified with one with the middle angles** that represents the same
manifolds. -/
theorem exists_middleAngles (H : AnalyticBorderedDiagram Z) :
    ∃ H₁ : AnalyticBorderedDiagram Z, (∀ q, H₁.angle q = -midAngle q) ∧ Nonempty (EndMatch H H₁) ∧
      (H.IsProvinciallyAdmissible → H₁.IsProvinciallyAdmissible) ∧
      ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
        [IsManifold (𝓡∂ 3) ∞ Y] (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y),
        H.Represents o φ → H₁.Represents o φ := by
  obtain ⟨T⟩ := nonempty_endTurn H strictMono_midAngle.neg neg_midAngle_mem
  exact ⟨T.diagram strictMono_midAngle.neg, fun _ => rfl, ⟨T.endMatch _⟩,
    (T.endMatch _).isProvinciallyAdmissible, fun _ _ _ _ _ _ _ => (T.represents_iff _).2⟩

end FurtherProofs.BorderedInvariance

end
