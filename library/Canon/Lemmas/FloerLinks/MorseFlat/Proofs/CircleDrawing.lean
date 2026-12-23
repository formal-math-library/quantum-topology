/-
A drawn link with one round circle more, drawn with a diamond more.
-/
import Canon.Bridge.Proofs.Knot.Movie.BornPlane
import Canon.Lemmas.FloerLinks.FlatMap.Diamond
import Canon.Lemmas.FloerLinks.MorseFlat.DiscMove
import Canon.Lemmas.FoamCategories.Lasagna.PlaneBends

/-!
# A drawing with one circle more

If a link consists of the components of a drawn link and of one horizontal round circle in a disc
that the drawing misses, it is drawn with one diamond more, run in the direction of the circle.

## Main results

* `FloerLinks.MorseFlat.exists_circleAngle`: the parameter of a round component by the angle.
* `FloerLinks.MorseFlat.exists_draws_addDiamond`: the drawing.
-/

open Set FoamCat Real
open FoamCat.RoundCircle FoamCat.DrawnCurves
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.MorseFlat

variable {m : ℕ} {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
  {c : ℝ × ℝ} {r l R z : ℝ} {j₀ : Fin m}

/-- Two points of a horizontal component with the same projection are equal. -/
theorem eq_of_planeProj_eq {x y : EuclideanSpace ℝ (Fin 3)} (h : planeProj x = planeProj y)
    (hz : x 2 = y 2) : x = y := by
  ext k
  fin_cases k
  exacts [congrArg Prod.fst h, congrArg Prod.snd h, hz]

/-- A round component is run through monotonically in the angle. -/
theorem exists_circleAngle (hR : 0 < R)
    (hcirc : ∀ t, L' j₀ t 2 = z ∧ eucl (planeProj (L' j₀ t) - c) = R) :
    ∃ v : ℝ → ℝ, Continuous v ∧ (StrictMono v ∨ StrictAnti v) ∧
      ∀ α, planeProj (L' j₀ (v α)) = c + R • (cos α, sin α) := by
  set K := L'.toPeriodOne
  set U := Knot.unknot.toPeriodOne
  set o : EuclideanSpace ℝ (Fin 3) := !₂[c.1, c.2, z]
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => o + R • U.curve (0 : Fin 1) t
  have hd : ∀ t, HasDerivAt γ (R • deriv (U.curve (0 : Fin 1)) t) t := fun t =>
    ((((U.smooth (0 : Fin 1)).differentiable (by simp) t).hasDerivAt).const_smul R).const_add o
  have hcurve : ∀ t, U.curve (0 : Fin 1) t = !₂[cos (2 * π * t), sin (2 * π * t), 0] := fun t => rfl
  have hsub : range (K.curve j₀) ⊆ range γ := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨hz, he⟩ := hcirc (2 * π * t)
    set p := planeProj (L' j₀ (2 * π * t)) - c with hp
    set w : ℂ := ⟨p.1 / R, p.2 / R⟩
    have hw : ‖w‖ = 1 := by
      rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]
      have h2 := eucl_sq p
      rw [he] at h2
      field_simp
      linarith
    have hw0 : w ≠ 0 := fun e => by simp [e] at hw
    refine ⟨w.arg / (2 * π), eq_of_planeProj_eq ?_ ?_⟩
    · show planeProj (o + R • U.curve (0 : Fin 1) (w.arg / (2 * π))) = planeProj (L' j₀ (2 * π * t))
      rw [hcurve, mul_div_cancel₀ _ (by positivity), Complex.cos_arg hw0, Complex.sin_arg, hw,
        div_one, div_one, eq_add_of_sub_eq hp.symm]
      have hRne := hR.ne'
      ext <;> simp [o, w, planeProj] <;> field_simp <;> ring
    · show (o + R • U.curve (0 : Fin 1) (w.arg / (2 * π))) 2 = L' j₀ (2 * π * t) 2
      simp [o, hcurve, hz]
  obtain ⟨b, g, hg⟩ := Canon.exists_circleReparam (K.smooth j₀)
    (contDiff_const.add ((U.smooth (0 : Fin 1)).const_smul R)) (K.periodic j₀)
    (fun t => by simp [U.periodic (0 : Fin 1) t]) (K.deriv_ne_zero j₀)
    (fun t => by rw [(hd t).deriv]; exact smul_ne_zero hR.ne' (U.deriv_ne_zero (0 : Fin 1) t))
    (fun u w e => (K.eq_imp _ _ u w e).2)
    (fun u w e => (U.eq_imp (0 : Fin 1) (0 : Fin 1) u w
      (smul_right_injective _ hR.ne' (add_left_cancel e))).2) hsub
  have hgc : Continuous g.symm.toFun := g.symm.smooth.continuous
  have key : ∀ α, K.curve j₀ (if b then -g.symm.toFun (α / (2 * π)) else g.symm.toFun (α / (2 * π)))
      = γ (α / (2 * π)) := fun α => by
    rw [hg]
    exact congrArg γ (g.toFun_symm _)
  refine ⟨fun α => 2 * π * if b then -g.symm.toFun (α / (2 * π)) else g.symm.toFun (α / (2 * π)),
    ?_, ?_, fun α => ?_⟩
  · cases b <;>
      exact continuous_const.mul (by first
        | exact hgc.comp (continuous_id.div_const _)
        | exact (hgc.comp (continuous_id.div_const _)).neg)
  · have hmono : StrictMono fun α => g.symm.toFun (α / (2 * π)) := fun x y hxy =>
      g.symm.strictMono (div_lt_div_of_pos_right hxy (by positivity))
    cases b
    · exact .inl fun x y hxy => mul_lt_mul_of_pos_left (hmono hxy) (by positivity)
    · exact .inr fun x y hxy => mul_lt_mul_of_pos_left (neg_lt_neg (hmono hxy)) (by positivity)
  · have e : L' j₀ (2 * π * if b then -g.symm.toFun (α / (2 * π))
        else g.symm.toFun (α / (2 * π))) = γ (α / (2 * π)) := key α
    rw [e]
    show planeProj (o + R • U.curve (0 : Fin 1) (α / (2 * π))) = _
    rw [hcurve, mul_div_cancel₀ _ (by positivity)]
    ext <;> simp [o, planeProj]

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {D : GlFoam.DrawnDiagram} {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {P : Diagram.PlaneDiagram m}
  {eC : Fin n → Fin m} {φ : Fin n → ℝ → ℝ}

/-- **The drawing with a diamond more.** -/
theorem exists_draws_addDiamond (hOK : RadiiOK r l R) (hl : 0 < l)
    (hDl : MissesDisc D (roundDisc c l)) (hDr : MissesDisc D (roundDisc c r))
    (hdraw : Draws D L h) (hfix : EqOn h id (roundDisc c r)) (hP : P.IsProjectionOf L')
    (hφ : ∀ i, Diagram.IsCircleReparam (φ i)) (hlink : ∀ i t, L' (eC i) (φ i t) = L i t)
    (hall : ∀ j, j = j₀ ∨ j ∈ range eC)
    (hcirc : ∀ t, L' j₀ t 2 = z ∧ eucl (planeProj (L' j₀ t) - c) = R) :
    ∃ ccw, Draws (addDiamond c l D ccw hl hDl) L' ((moveAt c hOK).trans h) := by
  have hR : 0 < R := hOK.nonneg_right.lt_of_ne fun e => hl.ne' (hOK.zero_iff.2 e.symm)
  obtain ⟨⟨ψ, hψ⟩, -, comp, u, hu, hnext, hcov, hover⟩ := hdraw
  obtain ⟨ψm, hψm⟩ := exists_planeIsotopy_moveAt (c := c) hOK
  obtain ⟨v, hvc, hvm, hv⟩ := exists_circleAngle hR hcirc
  -- the chart on the circle
  have hin : ∀ α, c + R • (cos α, sin α) ∈ roundDisc c r := fun α => by
    show (c.1 + R * cos α - c.1) ^ 2 + (c.2 + R * sin α - c.2) ^ 2 ≤ r ^ 2
    calc _ = R ^ 2 * (cos α ^ 2 + sin α ^ 2) := by ring
      _ ≤ r ^ 2 := by
        rw [cos_sq_add_sin_sq, mul_one]
        exact pow_le_pow_left₀ hR.le hOK.lt_right.le 2
  have hside : ∀ (e : Fin 4), ∀ t ∈ Icc (0 : ℝ) 1,
      h (moveAt c hOK (place c l (AffineMap.lineMap (corner e) (corner (e + 1)) t))) =
        planeProj (L' j₀ (v (roundParam e t))) := fun e t ht => by
    have hq := roundChart_lineMap e ht
    have hone : taxi (AffineMap.lineMap (corner e) (corner (e + 1)) t) = 1 := by
      rw [← eucl_roundChart, hq]
      simp [eucl]
    rw [place, moveAt_add_smul hOK hl hone, hq, hv]
    exact hfix (hin _)
  -- the parameters of the sides
  obtain ⟨ccw, w, hw⟩ : ∃ (ccw : Bool) (w : Fin 4 → ℝ → ℝ), ∀ j, Continuous (w j) ∧
      StrictMono (w j) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        planeProj (L' j₀ (w j t)) = (moveAt c hOK).trans h
          (AffineMap.lineMap (newTailPoint c l ccw j) (newHeadPoint c l ccw j) t) := by
    rcases hvm with hvm | hvm
    · refine ⟨true, fun j t => v (roundParam j t), fun j =>
        ⟨hvc.comp (continuous_roundParam j), hvm.comp (strictMono_roundParam j), fun t ht => ?_⟩⟩
      rw [← hside j t ht, place_lineMap]
      rfl
    · refine ⟨false, fun j t => v (roundParam j (1 - t)), fun j =>
        ⟨hvc.comp ((continuous_roundParam j).comp (continuous_const.sub continuous_id)),
          fun x y hxy => hvm (strictMono_roundParam j (by linarith)), fun t ht => ?_⟩⟩
      rw [← hside j (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, place_lineMap,
        AffineMap.lineMap_apply_one_sub]
      rfl
  -- the old segments
  have hchart : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1,
      (moveAt c hOK).trans h (AffineMap.lineMap (D.tail e) (D.head e) t) =
        h (AffineMap.lineMap (D.tail e) (D.head e) t) := fun e t ht =>
    congrArg h (moveAt_of_notMem hOK fun hi => disjoint_left.1 (hDr.1 e)
      (by rw [segment_eq_image_lineMap]; exact ⟨t, ht, rfl⟩) (interior_subset hi))
  let comp' : Fin (D.numEdges + 4) → Fin m :=
    Fin.addCases (fun e => eC (comp e)) fun _ => j₀
  let u' : Fin (D.numEdges + 4) → ℝ → ℝ :=
    Fin.addCases (fun e t => φ (comp e) (u e t)) w
  refine ⟨ccw, ⟨PlaneBends.transIsotopy ψm ψ, fun x => ?_⟩, ⟨P, hP⟩, comp', u', fun e => ?_,
    fun e e' he => ?_, fun j θ => ?_, fun x => ?_⟩
  · rw [PlaneBends.transIsotopy_one, hψm, hψ]
    rfl
  · change Fin (D.numEdges + 4) at e
    induction e using Fin.addCases with
    | left e =>
      obtain ⟨hc, hm, hp⟩ := hu e
      have hφm : StrictMono (φ (comp e)) := strictMono_of_deriv_pos (hφ _).2.2
      simp only [comp', u', Fin.addCases_left, addDiamond, newTail_left, newHead_left]
      exact ⟨(hφ _).1.continuous.comp_continuousOn hc, hφm.comp_strictMonoOn hm, fun t ht => by
        rw [hlink, hp t ht, hchart e t ht]⟩
    | right j =>
      simp only [comp', u', Fin.addCases_right, addDiamond, newTail_right, newHead_right]
      exact ⟨(hw j).1.continuousOn, (hw j).2.1.strictMonoOn _, (hw j).2.2⟩
  · change Fin (D.numEdges + 4) at e e'
    change newTail c l D ccw e' = newHead c l D ccw e at he
    induction e using Fin.addCases with
    | left e =>
      induction e' using Fin.addCases with
      | left f =>
        rw [newTail_left, newHead_left] at he
        simp only [comp', u', Fin.addCases_left, hlink]
        exact hnext e f he
      | right j =>
        rw [newHead_left] at he
        exact absurd (left_mem_segment ℝ _ _)
          (he.symm ▸ notMem_segment_new hl hDl e j (right_mem_segment ℝ _ _))
    | right i =>
      induction e' using Fin.addCases with
      | left f =>
        rw [newTail_left] at he
        exact absurd (right_mem_segment ℝ _ _)
          (he ▸ notMem_segment_new hl hDl f i (left_mem_segment ℝ _ _))
      | right j =>
        rw [newTail_right, newHead_right] at he
        simp only [comp', u', Fin.addCases_right]
        refine eq_of_planeProj_eq ?_ ((hcirc _).1.trans (hcirc _).1.symm)
        rw [(hw j).2.2 0 (left_mem_Icc.2 zero_le_one), (hw i).2.2 1 (right_mem_Icc.2 zero_le_one),
          AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
        exact congrArg _ he
  · rcases hall j with rfl | ⟨i, rfl⟩
    · obtain ⟨hz, he⟩ := hcirc θ
      set p := planeProj (L' j θ)
      have hp : p ∈ roundDisc c r :=
        (mem_roundDisc_iff_eucl (hOK.nonneg_left.trans hOK.lt_left.le)).2
          (he.trans_le hOK.lt_right.le)
      have hq : (moveAt c hOK).symm p ∈ discSupport (addDiamond c l D ccw hl hDl) (roundDisc c r) :=
        (mem_discSupport_addDiamond hl hOK.lt_left hDl hDr _).2 ((taxi_moveAt_symm_iff hOK p).2 he)
      simp only [discSupport, discSegments_addDiamond hl hOK.lt_left hDl hDr, mem_iUnion,
        exists_range_iff, exists_prop] at hq
      obtain ⟨i, hi⟩ := hq
      rw [segment_eq_image_lineMap] at hi
      obtain ⟨t, ht, hti⟩ := hi
      refine ⟨Fin.natAdd _ i, t, ht, ?_⟩
      simp only [comp', u', Fin.addCases_right]
      refine eq_of_planeProj_eq ?_ (hz.trans (hcirc _).1.symm)
      rw [(hw i).2.2 t ht, hti]
      exact (congrArg h ((moveAt c hOK).apply_symm_apply p) |>.trans (hfix hp)).symm
    · obtain ⟨t, rfl⟩ := (hφ i).surjective θ
      obtain ⟨e, s, hs, hL⟩ := hcov i t
      refine ⟨Fin.castAdd 4 e, s, hs, ?_⟩
      simp only [comp', u', Fin.addCases_left, hlink, hL]
  · intro s hs s' hs' hx
    simp only [addDiamond, newTail_left, newHead_left] at hx
    simp only [comp', u', addDiamond, Fin.addCases_left, hlink]
    exact hover x s hs s' hs' hx

end FloerLinks.MorseFlat

end
