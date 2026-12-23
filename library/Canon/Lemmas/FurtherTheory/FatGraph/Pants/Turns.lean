import Canon.Lemmas.DefectTQFT.AGS.CiliumObstruction
import Canon.Lemmas.DefectTQFT.AGS.PlaneLoop
import Canon.Lemmas.FurtherTheory.FatGraph.Pants.Plaquettes
import Canon.Lemmas.Topology.CircleClass

/-!
# The turns of the two loops

The two loops of the surface of two annuli in the plane without the origin turn round the origin
once each, in opposite senses, and the inversion reverses the turns of every loop.

## Main results

* `FurtherTheory.FatGraph.Pants.planeWinding_zero`, `FurtherTheory.FatGraph.Pants.planeWinding_one`:
  the turns of the two loops.
* `FurtherTheory.FatGraph.Pants.planeWinding_exchange`: the turns of the image of a loop under the
  inversion.
-/

open Set Function Metric Topology FactorizationHomology FundamentalGroup unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FatGraph.Pants

open DefectTQFT.AGS Annulus

/-- The direction of a point from its argument. -/
theorem planeTurn_eq {v : {v : Plane // v ≠ 0}} {θ : ℝ}
    (h : (‖planeCoord v‖ : ℂ) * Complex.exp (θ * Complex.I) = planeCoord v) :
    planeTurn v = Circle.exp θ := by
  have h0 : 0 < ‖planeCoord v‖ := norm_pos_iff.2 fun e => v.2 (PiLp.ext fun i => by
    fin_cases i
    exacts [(planeCoord_re _).symm.trans (congrArg Complex.re e),
      (planeCoord_im _).symm.trans (congrArg Complex.im e)])
  refine planeTurn_of_eq_smul h0 (PiLp.ext fun i => ?_)
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  rw [Complex.re_ofReal_mul, planeCoord_re] at hr
  rw [Complex.im_ofReal_mul, planeCoord_im] at hi
  fin_cases i
  exacts [hr.symm, hi.symm]

/-- A loop that starts above the axis, passes below it on the right and comes back on the left turns
once, clockwise. -/
theorem planeWinding_eq {u : {v : Plane // v ≠ 0}} (δ : Path u u) (t₁ : I) (h0 : 0 < (u : Plane) 1)
    (h1 : (δ t₁ : Plane) 1 < 0) (hl : ∀ t ≤ t₁, 0 < (δ t : Plane) 0 ∨ (δ t : Plane) 1 ≠ 0)
    (hr : ∀ t, t₁ ≤ t → (δ t : Plane) 0 < 0 ∨ (δ t : Plane) 1 ≠ 0) :
    planeWinding u (fromPath (Path.Homotopic.Quotient.mk δ)) = Multiplicative.ofAdd (-1) := by
  have hz : Continuous fun t => planeCoord (δ t) :=
    planeCoord.continuous.comp (continuous_subtype_val.comp δ.continuous)
  have h2 : (planeCoord (δ t₁)).im < 0 := by rwa [planeCoord_im]
  have h3 : 0 < (planeCoord u).im := by rwa [planeCoord_im]
  let Γ : C(I, ℝ) := ⟨fun t => if t ≤ t₁ then (planeCoord (δ t)).arg else
    (-planeCoord (δ t)).arg - Real.pi, by
      refine continuous_if_le continuous_id continuous_const (fun t ht => ?_) (fun t ht => ?_) ?_
      · refine ((Complex.continuousAt_arg ?_).comp hz.continuousAt).continuousWithinAt
        rw [Complex.mem_slitPlane_iff, planeCoord_re, planeCoord_im]
        exact hl t ht
      · refine ContinuousWithinAt.sub (ContinuousAt.continuousWithinAt ?_) continuousWithinAt_const
        refine (Complex.continuousAt_arg ?_).comp hz.neg.continuousAt
        rw [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, planeCoord_re, planeCoord_im]
        exact (hr t ht).imp neg_pos.2 neg_ne_zero.2
      · rintro t rfl
        rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h2, add_sub_cancel_right]⟩
  have ht₁ : t₁ ≠ 1 := by
    rintro rfl
    rw [δ.target] at h1
    exact h0.not_gt h1
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff (δ.map planeTurn.continuous) Γ
    (fun t => (planeTurn_eq ?_).symm) (-1)).2 ?_
  · show _ * Complex.exp (((if t ≤ t₁ then _ else _ : ℝ) : ℂ) * _) = _
    split_ifs with h
    · exact Complex.norm_mul_exp_arg_mul_I _
    · rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one,
        mul_neg, ← norm_neg, Complex.norm_mul_exp_arg_mul_I, neg_neg]
  · show (if (1 : I) ≤ t₁ then _ else _ : ℝ) = (if (0 : I) ≤ t₁ then _ else _ : ℝ) + _
    rw [if_neg fun h => ht₁ (le_antisymm t₁.2.2 h), if_pos (show (0 : I) ≤ t₁ from t₁.2.1),
      δ.source, δ.target, Complex.arg_neg_eq_arg_sub_pi_of_im_pos h3]
    push_cast
    ring

theorem apply_of_mem_segment {a b q : Plane} (hq : q ∈ segment ℝ a b) {j : Fin 2} {c : ℝ}
    (ha : a j = c) (hb : b j = c) : q j = c := by
  obtain ⟨x, y, -, -, h, rfl⟩ := hq
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha, hb]
  linear_combination c * h

variable {n : ℕ} (P : Surface.GluingPattern n) (i : Fin n) {t : I}

/-- In the first quarter of its time the loop of a handle is at the height of the vertex, on the
first foot or at the bottom. -/
theorem planeLoop_first (ht : (t : ℝ) ≤ 1 / 4) : planeLoop P i t 1 = 1 / 2 ∨
    planeLoop P i t 0 = ((P.toEquiv (.inl i) : ℕ) : ℝ) + 1 / 2 ∨ planeLoop P i t 1 = -3 / 2 := by
  generalize hq : planeLoop P i t = q
  rw [planeLoop, Path.trans_apply, dif_pos (by linarith), Path.trans_apply,
    dif_pos (by show 2 * (t : ℝ) ≤ 1 / 2; linarith)] at hq
  have h := hq ▸ mem_range_self (f := ((Path.segment baseVec (footVec (P.toEquiv (.inl i))
    (1 / 2))).trans (Path.segment (footVec (P.toEquiv (.inl i)) (1 / 2))
      (footVec (P.toEquiv (.inl i)) (-3 / 2)))).trans (Path.segment
        (footVec (P.toEquiv (.inl i)) (-3 / 2)) (footVec (P.toEquiv (.inr i)) (-3 / 2)))) _
  rw [Path.trans_range, Path.trans_range, Path.range_segment, Path.range_segment,
    Path.range_segment] at h
  rcases h with (h | h) | h
  · exact Or.inl (apply_of_mem_segment h rfl rfl)
  · exact Or.inr (Or.inl (apply_of_mem_segment h rfl rfl))
  · exact Or.inr (Or.inr (apply_of_mem_segment h rfl rfl))

/-- After a quarter of its time it is at the bottom of the second foot. -/
theorem planeLoop_quarter (ht : (t : ℝ) = 1 / 4) :
    planeLoop P i t = footVec (P.toEquiv (.inr i)) (-3 / 2) := by
  rw [planeLoop, Path.trans_apply, dif_pos (by linarith), Path.trans_apply,
    dif_pos (by show 2 * (t : ℝ) ≤ 1 / 2; linarith)]
  convert Path.target _
  exact show 2 * (2 * (t : ℝ)) = 1 by linarith

/-- In the rest it is on the second foot or at the height of the vertex. -/
theorem planeLoop_rest (ht : 1 / 4 ≤ (t : ℝ)) : planeLoop P i t 1 = 1 / 2 ∨
    planeLoop P i t 0 = ((P.toEquiv (.inr i) : ℕ) : ℝ) + 1 / 2 := by
  rcases ht.eq_or_lt with ht | ht
  · rw [planeLoop_quarter P i ht.symm]
    exact Or.inr rfl
  generalize hq : planeLoop P i t = q
  rw [planeLoop, Path.trans_apply] at hq
  split_ifs at hq with h
  · rw [Path.trans_apply, dif_neg (by show ¬ 2 * (t : ℝ) ≤ 1 / 2; linarith)] at hq
    have h := hq ▸ mem_range_self (f := Path.segment (footVec (P.toEquiv (.inr i)) (-3 / 2))
      (footVec (P.toEquiv (.inr i)) (1 / 2))) _
    rw [Path.range_segment] at h
    exact Or.inr (apply_of_mem_segment h rfl rfl)
  · have h := hq ▸ mem_range_self
      (f := Path.segment (footVec (P.toEquiv (.inr i)) (1 / 2)) baseVec) _
    rw [Path.range_segment] at h
    exact Or.inl (apply_of_mem_segment h rfl rfl)

/-- The map of the surface to the plane takes the height of the vertex above the axis and the bottom
below it; the outer two of the four feet meet the axis on the right only, the inner two on the
left. -/
theorem pants_signs (m : GluingPattern.Carrier.{0} (standardPattern 0 2)) :
    (planePart _ m 1 = 1 / 2 → 0 < pants m 1) ∧ (planePart _ m 1 = -3 / 2 → pants m 1 < 0) ∧
      (planePart _ m 0 = 1 / 2 ∨ planePart _ m 0 = 7 / 2 → 0 < pants m 0 ∨ pants m 1 ≠ 0) ∧
      (planePart _ m 0 = 3 / 2 ∨ planePart _ m 0 = 5 / 2 → pants m 0 < 0 ∨ pants m 1 ≠ 0) := by
  obtain ⟨h0, h1, h2⟩ := (straighten_eq_iff (w := flat m) (planePart_mem m).1).1 rfl
  have hn : 0 < ‖flat m‖ ^ 2 := by
    have := norm_pos_iff.2 (flat_ne_zero m)
    positivity
  have e0 : pants m 0 = 3 / 2 + -3 * flat m 0 / ‖flat m‖ ^ 2 := by
    rw [pants, exchange_apply]
    rfl
  have e1 : pants m 1 = 3 * flat m 1 / ‖flat m‖ ^ 2 := by
    rw [pants, exchange_apply]
    exact zero_add _
  have ha := leg_nonneg (planePart _ m 0)
  have ha' : leg (planePart _ m 0) ≤ 1 := Real.smoothTransition.le_one _
  -- on the axis
  have h3 : flat m 1 = 0 → pants m 0 = 3 / 2 + -3 * flat m 0 / flat m 0 ^ 2 := fun h => by
    rw [e0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h]
    simp
  have h4 : pants m 1 ≠ 0 ∨ flat m 1 = 0 := by
    by_cases h : flat m 1 = 0
    · exact Or.inr h
    · exact Or.inl (e1 ▸ div_ne_zero (mul_ne_zero (by norm_num) h) hn.ne')
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h] at h2
    rw [e1]
    refine div_pos ?_ hn
    nlinarith
  · rw [h] at h2
    rw [e1]
    refine div_neg_of_neg_of_pos ?_ hn
    nlinarith
  · refine h4.symm.imp_left fun h' => ?_
    rw [h3 h', h0]
    rcases h with h | h <;> rw [h] <;> norm_num
  · refine h4.symm.imp_left fun h' => ?_
    rw [h3 h', h0]
    rcases h with h | h <;> rw [h] <;> norm_num

/-- The first loop turns round the origin once clockwise. -/
theorem planeWinding_zero : planeWinding (pantsMap (basePoint (standardPattern 0 2)))
    (fromPath (Path.Homotopic.Quotient.mk ((handleLoop (standardPattern 0 2)
      (0 : Fin (2 * 0 + 2))).map pantsMap.continuous))) = Multiplicative.ofAdd (-1) := by
  obtain ⟨⟨a0, a1⟩, -⟩ := foot_pants
  have hs := fun t => pants_signs (handleLoop (standardPattern 0 2) (0 : Fin (2 * 0 + 2)) t)
  refine planeWinding_eq _ ⟨1 / 4, by norm_num, by norm_num⟩ ((pants_signs _).1 rfl)
    ((hs _).2.1 ?_) (fun t ht => ?_) fun t ht => ?_
  · exact congrArg (fun q : Plane => q 1) (planeLoop_quarter _ _ rfl)
  · rcases planeLoop_first (standardPattern 0 2) (0 : Fin (2 * 0 + 2)) ht with h | h | h
    · exact Or.inr ((hs t).1 h).ne'
    · exact (hs t).2.2.1 (Or.inl (h.trans (by rw [a0]; norm_num)))
    · exact Or.inr ((hs t).2.1 h).ne
  · rcases planeLoop_rest (standardPattern 0 2) (0 : Fin (2 * 0 + 2)) ht with h | h
    · exact Or.inr ((hs t).1 h).ne'
    · exact (hs t).2.2.2 (Or.inl (h.trans (by rw [a1]; norm_num)))

/-- The second one counterclockwise. -/
theorem planeWinding_one : planeWinding (pantsMap (basePoint (standardPattern 0 2)))
    (fromPath (Path.Homotopic.Quotient.mk ((handleLoop (standardPattern 0 2)
      (1 : Fin (2 * 0 + 2))).map pantsMap.continuous))) = Multiplicative.ofAdd 1 := by
  obtain ⟨-, b0, b1⟩ := foot_pants
  have hs := fun t => pants_signs (handleLoop (standardPattern 0 2) (1 : Fin (2 * 0 + 2)) t)
  set δ := (handleLoop (standardPattern 0 2) (1 : Fin (2 * 0 + 2))).map pantsMap.continuous with hδ
  have h : planeWinding (pantsMap (basePoint (standardPattern 0 2)))
      (fromPath (Path.Homotopic.Quotient.mk δ.symm)) = Multiplicative.ofAdd (-1) := by
    refine planeWinding_eq _ ⟨3 / 4, by norm_num, by norm_num⟩ ((pants_signs _).1 rfl)
      ((hs _).2.1 ?_) (fun t ht => ?_) fun t ht => ?_
    · exact congrArg (fun q : Plane => q 1) (planeLoop_quarter _ _ (by
        show 1 - (3 / 4 : ℝ) = 1 / 4
        norm_num))
    · rcases planeLoop_rest (standardPattern 0 2) (1 : Fin (2 * 0 + 2)) (t := σ t) (by
        have : (t : ℝ) ≤ 3 / 4 := ht
        rw [coe_symm_eq]
        linarith) with h | h
      · exact Or.inr ((hs (σ t)).1 h).ne'
      · exact (hs (σ t)).2.2.1 (Or.inr (h.trans (by rw [b1]; norm_num)))
    · rcases planeLoop_first (standardPattern 0 2) (1 : Fin (2 * 0 + 2)) (t := σ t) (by
        have : 3 / 4 ≤ (t : ℝ) := ht
        rw [coe_symm_eq]
        linarith) with h | h | h
      · exact Or.inr ((hs (σ t)).1 h).ne'
      · exact (hs (σ t)).2.2.2 (Or.inr (h.trans (by rw [b0]; norm_num)))
      · exact Or.inr ((hs (σ t)).2.1 h).ne
  have h' := map_inv (planeWinding (pantsMap (basePoint (standardPattern 0 2))))
    (fromPath (Path.Homotopic.Quotient.mk δ))
  exact inv_injective (h'.symm.trans h)

/-- The inversion reverses the turns. -/
theorem planeWinding_exchange (F : C({v : Plane // v ≠ 0}, {v : Plane // v ≠ 0}))
    (hF : ∀ v, (F v : Plane) = exchange v) (u : {v : Plane // v ≠ 0})
    (a : FundamentalGroup {v : Plane // v ≠ 0} u) :
    planeWinding (F u) (FundamentalGroup.map F u a) = (planeWinding u a)⁻¹ := by
  have h : planeTurn.comp F = .const _ (-1) * planeTurn⁻¹ := ContinuousMap.ext fun v => by
    have hv : 0 < ‖(v : Plane)‖ := norm_pos_iff.2 v.2
    refine planeTurn_of_eq_smul (r := 3 / ‖(v : Plane)‖) (by positivity) ?_
    have e := norm_smul_circlePlane_planeTurn v
    have e0 : ‖(v : Plane)‖ * (planeTurn v : ℂ).re = (v : Plane) 0 :=
      congrArg (fun q : Plane => q 0) e
    have e1 : ‖(v : Plane)‖ * (planeTurn v : ℂ).im = (v : Plane) 1 :=
      congrArg (fun q : Plane => q 1) e
    have e2 : (((.const _ (-1) * planeTurn⁻¹ : C({v : Plane // v ≠ 0}, Circle)) v : Circle) : ℂ) =
        -(starRingEnd ℂ) (planeTurn v) := by
      show ((-1 * (planeTurn v)⁻¹ : Circle) : ℂ) = _
      rw [neg_one_mul, ← Circle.coe_inv_eq_conj]
      rfl
    rw [hF, exchange_apply]
    refine PiLp.ext fun i => ?_
    fin_cases i
    · show -3 * (v : Plane) 0 / ‖(v : Plane)‖ ^ 2 = 3 / ‖(v : Plane)‖ * Complex.re _
      rw [e2, Complex.neg_re, Complex.conj_re, ← e0]
      field_simp
    · show 3 * (v : Plane) 1 / ‖(v : Plane)‖ ^ 2 = 3 / ‖(v : Plane)‖ * Complex.im _
      rw [e2, Complex.neg_im, Complex.conj_im, neg_neg, ← e1]
      field_simp
  have h1 := Circle.fundamentalGroupEquiv_map_mul (.const _ (-1)) planeTurn⁻¹ u a
  have h2 : FundamentalGroup.map (.const {v : Plane // v ≠ 0} (-1 : Circle)) u a = 1 :=
    Circle.map_eq_one_of_lift _ (.const _ Real.pi) (fun _ => Circle.ext (by simp)) u a
  rw [Circle.fundamentalGroupEquiv_map_inv', h2, map_one, one_mul, ← h, map_comp_apply] at h1
  exact h1

end FurtherTheory.FatGraph.Pants
