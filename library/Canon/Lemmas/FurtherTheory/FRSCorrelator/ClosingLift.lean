/-
Space in the 3-sphere made of the unit ball and the unit ball read backwards.
-/
import Canon.Lemmas.CGP.UnitBall.ModelHalves
import Canon.Lemmas.DefectTQFT.FRS.ArcBall.ClosingMap
import Canon.Lemmas.DefectTQFT.FRS.ArcBall.Inversion
import Canon.Lemmas.DGGPR.LawsHold.Support
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# Space in the 3-sphere made of two balls

In the 3-sphere from a model of the ball and the model read backwards, one lift of space shows the
ball inside the unit sphere, up to a radial twist, and the model read backwards outside.  The twist
keeps the first axis.

## Main definitions

* `DefectTQFT.ArcBall.closingLift`: the lift of space.
* `DefectTQFT.ArcBall.axisTwist`: the radial twist on the first axis.

## Main results

* `DefectTQFT.ArcBall.preservesAt_closingLift`: the lift keeps the orientation.
* `DefectTQFT.ArcBall.support_eq_figure`: the points of a graph read off its figure.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Filter Function
open CGP.UnitBall (ballLift ballFlip ballVal radialTwist)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.ArcBall

/-! ### The lift of space -/

/-- The lift of space that shows the unit ball in the first half of the 3-sphere. -/
def closingLift (v : ℝ × ℝ × ℝ) : (BordismB.sphere 2).carrier :=
  ballFlip (ballLift v)

theorem contMDiff_closingLift : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ closingLift :=
  ballFlip.contMDiff.comp CGP.UnitBall.contMDiff_ballLift

theorem closingLift_injective : Injective closingLift :=
  ballFlip.injective.comp (LeftInverse.injective CGP.UnitBall.ballProj_ballLift)

theorem preservesAt_closingLift (v : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (BordismB.sphere 2).orientation closingLift v :=
  Manifold.Orientation.PreservesAt.comp
    (Manifold.Orientation.preservesAt_neg_left_iff.2 (CGP.UnitBall.reverses_ballFlip _))
    (CGP.UnitBall.preserves_neg_ballLift v) (ballFlip.mdifferentiable (by simp) _)
    (CGP.UnitBall.contMDiff_ballLift.mdifferentiableAt (by simp))

/-- The lift of an inverted point. -/
theorem ballLift_invert {v : ℝ × ℝ × ℝ} (hv : radSq v ≠ 0) :
    ballLift (invert v) = closingLift v := by
  have hn : 0 < radSq v := lt_of_le_of_ne (by unfold radSq; positivity) (Ne.symm hv)
  have hy : ‖(Real.sqrt (radSq v))⁻¹ • Skein.ofCoords3 v‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 hn),
      ← Real.sqrt_sq (norm_nonneg (Skein.ofCoords3 v)), ← norm_neg (Skein.ofCoords3 v),
      CGP.UnitBall.norm_sq_neg_ofCoords3]
    exact inv_mul_cancel₀ (Real.sqrt_pos.2 hn).ne'
  have h := CGP.UnitBall.poleReflection_stereoInv (Real.sqrt_pos.2 hn) hy
  rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hn).ne', one_smul, smul_smul, ← mul_inv,
    Real.mul_self_sqrt hn.le, ← map_smul] at h
  exact CGP.UnitBall.ballVal_injective h.symm

theorem closingLift_mem_equator_iff (v : ℝ × ℝ × ℝ) :
    ballVal (closingLift v) 3 = 0 ↔ radSq v = 1 := by
  rw [closingLift, CGP.UnitBall.ballVal_ballFlip, CGP.UnitBall.poleReflection_apply_three,
    neg_eq_zero, CGP.UnitBall.ballVal_ballLift_three, div_eq_zero_iff]
  have : (0 : ℝ) < v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 + 1 := by positivity
  simp [this.ne', radSq, sub_eq_zero]

/-- The chart of a closed straight diagram keeps the orientation. -/
theorem det3_fderiv_closingMap (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ closingMap p (1, 0, 0)) (fderiv ℝ closingMap p (0, 1, 0))
      (fderiv ℝ closingMap p (0, 0, 1)) := by
  have hd := (contDiff_closingMap.differentiable (by simp)) p
  rw [← hd.lineDeriv_eq_fderiv, ← hd.lineDeriv_eq_fderiv, ← hd.lineDeriv_eq_fderiv]
  have hc : ∀ a : ℝ, HasDerivAt (fun _ : ℝ => a) 0 0 := fun a => hasDerivAt_const _ a
  have h1 : lineDeriv ℝ closingMap p (1, 0, 0) = ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
    have h := ((hc (15 / 4 - 6 * p.2.2)).prodMk
      ((((hasDerivAt_id (0 : ℝ)).const_add p.1).sub_const (1 / 2)).prodMk
        (hc (-sideProfile (p.2.1 - 1 / 4))))).deriv
    simpa [lineDeriv, closingMap] using h
  have h2 : lineDeriv ℝ closingMap p (0, 1, 0) =
      ((0 : ℝ), (0 : ℝ), -deriv sideProfile (p.2.1 - 1 / 4)) := by
    have hi : HasDerivAt (fun t : ℝ => p.2.1 + t - 1 / 4) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add p.2.1).sub_const (1 / 4)
    have h := ((hc (15 / 4 - 6 * p.2.2)).prodMk ((hc (p.1 - 1 / 2)).prodMk
      (((contDiff_sideProfile.differentiable (by simp) (p.2.1 - 1 / 4)).hasDerivAt.comp_of_eq
        (0 : ℝ) hi (by simp)).fun_neg))).deriv
    simpa [lineDeriv, closingMap] using h
  have h3 : lineDeriv ℝ closingMap p (0, 0, 1) = ((-6 : ℝ), (0 : ℝ), (0 : ℝ)) := by
    have hi : HasDerivAt (fun t : ℝ => 15 / 4 - 6 * (p.2.2 + t)) (-6) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add p.2.2).const_mul 6).const_sub (15 / 4)
    have h := (hi.prodMk ((hc (p.1 - 1 / 2)).prodMk
      (hc (-sideProfile (p.2.1 - 1 / 4))))).deriv
    simpa [lineDeriv, closingMap] using h
  rw [h1, h2, h3]
  simp [det3]
  linarith [deriv_sideProfile_pos (p.2.1 - 1 / 4)]

/-! ### The radial twist on the axis -/

variable (φ : ℝ → ℝ)

/-- The radial twist on the first axis. -/
def axisTwist (x : ℝ) : ℝ :=
  if 0 < x then 1 - φ (1 - x) else -(1 - φ (1 + x))

variable {φ}

theorem radialTwist_axis (hR : ∀ t, 1 / 16 ≤ t → φ t = t) {x : ℝ} (hx : x ≠ 0) :
    radialTwist φ (x, 0, 0) = (axisTwist φ x, 0, 0) := by
  have hs : Real.sqrt ((x, (0 : ℝ), (0 : ℝ)).1 ^ 2 + (x, (0 : ℝ), (0 : ℝ)).2.1 ^ 2 +
      (x, (0 : ℝ), (0 : ℝ)).2.2 ^ 2) = |x| := by
    simp [Real.sqrt_sq_eq_abs]
  unfold radialTwist axisTwist
  simp only [hs]
  rcases lt_or_gt_of_ne hx with h | h
  · rw [abs_of_neg h, if_neg h.le.not_gt]
    split_ifs with h'
    · rw [hR _ (by linarith)]
      simp
    · simp [hx, div_neg, sub_neg_eq_add]
  · rw [abs_of_pos h, if_pos h]
    split_ifs with h'
    · rw [hR _ (by linarith)]
      simp
    · simp [div_mul_cancel₀ _ hx]

theorem hasDerivAt_axisTwist (hφ : ContDiff ℝ ∞ φ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (axisTwist φ) (deriv φ (1 - |x|)) x := by
  have hd : ∀ y, HasDerivAt φ (deriv φ y) y := fun y =>
    (hφ.differentiable (by simp) y).hasDerivAt
  rcases lt_or_gt_of_ne hx with h | h
  · have h1 : HasDerivAt (fun y => -(1 - φ (1 + y))) (deriv φ (1 + x)) x := by
      simpa using (((hd _).comp x ((hasDerivAt_id x).const_add 1)).const_sub 1).fun_neg
    rw [abs_of_neg h, sub_neg_eq_add]
    exact h1.congr_of_eventuallyEq ((eventually_lt_nhds h).mono fun y hy =>
      if_neg hy.le.not_gt)
  · have h1 : HasDerivAt (fun y => 1 - φ (1 - y)) (deriv φ (1 - x)) x := by
      simpa using ((hd _).comp x ((hasDerivAt_id x).const_sub 1)).const_sub 1
    rw [abs_of_pos h]
    exact h1.congr_of_eventuallyEq ((eventually_gt_nhds h).mono fun y hy => if_pos hy)

theorem strictMonoOn_axisTwist (hd : ∀ t, 0 < deriv φ t) :
    StrictMonoOn (axisTwist φ) (Ioi 0) ∧ StrictMonoOn (axisTwist φ) (Iio 0) := by
  have hm : StrictMono φ := strictMono_of_deriv_pos hd
  refine ⟨fun a ha b hb hab => ?_, fun a ha b hb hab => ?_⟩
  · simp only [axisTwist, if_pos (mem_Ioi.1 ha), if_pos (mem_Ioi.1 hb)]
    linarith [hm (show 1 - b < 1 - a by linarith)]
  · simp only [axisTwist, if_neg (mem_Iio.1 ha).le.not_gt, if_neg (mem_Iio.1 hb).le.not_gt]
    linarith [hm (show 1 + a < 1 + b by linarith)]

theorem axisTwist_values (hR : ∀ t, 1 / 16 ≤ t → φ t = t) (h0 : φ 0 = 0) {a : ℝ}
    (ha : a ∈ Ioc (0 : ℝ) (15 / 16)) :
    axisTwist φ a = a ∧ axisTwist φ 1 = 1 ∧ axisTwist φ (-a) = -a ∧ axisTwist φ (-1) = -1 := by
  have h1 : ¬ (0 : ℝ) < -a := by linarith [ha.1]
  simp only [axisTwist, if_pos ha.1, if_neg h1, ← sub_eq_add_neg,
    hR (1 - a) (by linarith [ha.2])]
  norm_num [h0]

/-- The twist maps the outer parts of the axis in the ball onto themselves. -/
theorem image_axisTwist (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t)
    (hR : ∀ t, 1 / 16 ≤ t → φ t = t) (h0 : φ 0 = 0) {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) (15 / 16)) :
    axisTwist φ '' Ico a 1 = Ico a 1 ∧ axisTwist φ '' Ioc (-1) (-a) = Ioc (-1) (-a) := by
  obtain ⟨hp, hn⟩ := strictMonoOn_axisTwist hd
  obtain ⟨e1, e2, e3, e4⟩ := axisTwist_values hR h0 ha
  have ha0 := ha.1
  have ha1 : a ≤ 1 := ha.2.trans (by norm_num)
  have hc : ∀ x : ℝ, x ≠ 0 → ContinuousAt (axisTwist φ) x := fun x hx =>
    (hasDerivAt_axisTwist hφ hx).continuousAt
  refine ⟨Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx0 : x ∈ Ioi (0 : ℝ) := ha0.trans_le hx.1
    exact ⟨e1 ▸ hp.monotoneOn ha0 hx0 hx.1, e2 ▸ hp hx0 (mem_Ioi.2 one_pos) hx.2⟩
  · intro y hy
    have h := intermediate_value_Ico ha1 (f := axisTwist φ)
      fun x hx => (hc x (by linarith [hx.1])).continuousWithinAt
    rw [e1, e2] at h
    exact h hy
  · rintro _ ⟨x, hx, rfl⟩
    have hx0 : x ∈ Iio (0 : ℝ) := hx.2.trans_lt (neg_lt_zero.2 ha0)
    exact ⟨e4 ▸ hn (by norm_num) hx0 hx.1, e3 ▸ hn.monotoneOn hx0 (neg_lt_zero.2 ha0) hx.2⟩
  · intro y hy
    have h := intermediate_value_Ioc (neg_le_neg ha1) (f := axisTwist φ)
      fun x hx => (hc x (by linarith [hx.2])).continuousWithinAt
    rw [e4, e3] at h
    exact h hy

theorem radialTwist_eventuallyEq (hR : ∀ t, 1 / 16 ≤ t → φ t = t) {p : ℝ × ℝ × ℝ}
    (hp : p ≠ 0) :
    radialTwist φ =ᶠ[𝓝 p] fun q =>
      ((1 - φ (1 - Real.sqrt (radSq q))) / Real.sqrt (radSq q)) • q := by
  filter_upwards [isOpen_ne.mem_nhds hp] with q hq
  have hs : 0 < Real.sqrt (radSq q) := Real.sqrt_pos.2 (by
    refine lt_of_le_of_ne (by unfold radSq; positivity) fun h => hq ?_
    simp only [radSq] at h
    exact Prod.ext (by simp; nlinarith) (Prod.ext (by simp; nlinarith) (by simp; nlinarith)))
  show radialTwist φ q = _
  unfold radialTwist
  simp only [radSq] at hs ⊢
  split_ifs with h
  · rw [hR _ (by linarith), sub_sub_cancel, div_self hs.ne', one_smul]
  · rfl

theorem differentiableAt_radialTwist (hφ : ContDiff ℝ ∞ φ) (hR : ∀ t, 1 / 16 ≤ t → φ t = t)
    {x : ℝ} (hx : x ≠ 0) : DifferentiableAt ℝ (radialTwist φ) (x, 0, 0) := by
  have hr : radSq (x, 0, 0) ≠ 0 := by simp [radSq, hx]
  have hs : DifferentiableAt ℝ (fun q => Real.sqrt (radSq q)) (x, (0 : ℝ), (0 : ℝ)) :=
    ((contDiff_radSq.differentiable (by simp)) _).sqrt hr
  refine DifferentiableAt.congr_of_eventuallyEq ?_
    (radialTwist_eventuallyEq hR (p := (x, 0, 0)) (by simp [hx]))
  have hne : Real.sqrt (radSq (x, 0, 0)) ≠ 0 :=
    Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (by unfold radSq; positivity) (Ne.symm hr))
  have hφd : DifferentiableAt ℝ φ (1 - Real.sqrt (radSq (x, 0, 0))) :=
    hφ.differentiable (by simp) _
  have h1 : DifferentiableAt ℝ (fun q => φ (1 - Real.sqrt (radSq q))) (x, (0 : ℝ), (0 : ℝ)) :=
    hφd.comp (x, (0 : ℝ), (0 : ℝ)) (hs.const_sub 1)
  have h2 : DifferentiableAt ℝ (fun q => (1 - φ (1 - Real.sqrt (radSq q))) /
      Real.sqrt (radSq q)) (x, (0 : ℝ), (0 : ℝ)) := by
    simpa only [div_eq_mul_inv] using (h1.const_sub 1).fun_mul (hs.fun_inv hne)
  exact h2.smul differentiableAt_id

/-- The twist keeps the second axis over the first, up to a positive factor. -/
theorem fderiv_radialTwist_axis (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t)
    (hR : ∀ t, 1 / 16 ≤ t → φ t = t) {x : ℝ} (hx : x ≠ 0) :
    ∃ k > (0 : ℝ), fderiv ℝ (radialTwist φ) (x, 0, 0) (0, 1, 0) = k • ((0, 1, 0) : ℝ × ℝ × ℝ) := by
  have hxa : 0 < |x| := abs_pos.2 hx
  have hnum : 0 < 1 - φ (1 - |x|) := by
    have h := strictMono_of_deriv_pos hd (show 1 - |x| < 1 by linarith)
    rw [hR 1 (by norm_num)] at h
    linarith
  refine ⟨(1 - φ (1 - |x|)) / |x|, div_pos hnum hxa, ?_⟩
  have hdiff := differentiableAt_radialTwist hφ hR hx
  rw [(radialTwist_eventuallyEq hR (p := (x, 0, 0)) (by simp [hx])).fderiv_eq]
  set G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q =>
    ((1 - φ (1 - Real.sqrt (radSq q))) / Real.sqrt (radSq q)) • q
  have hG : DifferentiableAt ℝ G (x, 0, 0) :=
    hdiff.congr_of_eventuallyEq
      (radialTwist_eventuallyEq hR (p := (x, 0, 0)) (by simp [hx])).symm
  rw [← hG.lineDeriv_eq_fderiv]
  have hs : HasDerivAt (fun t : ℝ => Real.sqrt (x ^ 2 + t ^ 2)) 0 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_add (x ^ 2)).sqrt (by simpa using hx)
  have hval : Real.sqrt (x ^ 2 + (0 : ℝ) ^ 2) = |x| := by simp [Real.sqrt_sq_eq_abs]
  have hg : HasDerivAt (fun t : ℝ =>
      (1 - φ (1 - Real.sqrt (x ^ 2 + t ^ 2))) / Real.sqrt (x ^ 2 + t ^ 2)) 0 0 := by
    have h1 := ((hφ.differentiable (by simp) _).hasDerivAt.comp (0 : ℝ) (hs.const_sub 1)).const_sub 1
    simpa using h1.fun_div hs (by rw [hval]; exact hxa.ne')
  have hl : HasDerivAt (fun t : ℝ => ((x, t, 0) : ℝ × ℝ × ℝ)) ((0, 1, 0) : ℝ × ℝ × ℝ) 0 :=
    HasDerivAt.prodMk (hasDerivAt_const _ _)
      (HasDerivAt.prodMk (hasDerivAt_id _) (hasDerivAt_const _ _))
  have h := (hg.fun_smul hl).deriv
  simp only [hval, zero_smul, add_zero] at h
  rw [← h]
  show deriv (fun t : ℝ => G ((x, 0, 0) + t • (0, 1, 0))) 0 = _
  congr 1
  funext t
  simp [G, radSq]

/-! ### The points of a graph -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The points of a graph are those of its figure and the marked points. -/
theorem support_eq_figure {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
    (T : CobordismGraph (S := S) (S' := S') W) :
    T.support = (Sigma.fst '' T.figure.1 ∪ ⋃ w ∈ T.figure.2, range w.1) ∪
      W.inEnd '' (MarkedPoint.pt '' S.marks) ∪ W.outEnd '' (MarkedPoint.pt '' S'.marks) := by
  rw [← T.iUnion_chart_image_support_eq]
  rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of a figure, carried by a map. -/
theorem image_points {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] (j : X → Y) (F : BordismFigure C X) :
    j '' (Sigma.fst '' F.1 ∪ ⋃ w ∈ F.2, range w.1) =
      Sigma.fst '' (F.map j).1 ∪ ⋃ w ∈ (F.map j).2, range w.1 := by
  simp only [BordismFigure.map, image_union, image_image, image_iUnion₂, biUnion_image,
    ← range_comp]

theorem image_union_split {α β ι : Type*} (f : α → β) (F : Set α) (P : α → Prop) (v : ι → Set β)
    {A₁ A₂ : Set α} {B₁ B₂ B : Set ι} (hA : {z ∈ F | ¬ P z} = A₁ ∪ A₂) (hB : B = B₁ ∪ B₂) :
    (f '' F ∪ ⋃ w ∈ B, v w) = ((f '' A₁ ∪ ⋃ w ∈ B₁, v w) ∪ f '' {z ∈ F | P z}) ∪
      ((f '' A₂ ∪ ⋃ w ∈ B₂, v w) ∪ f '' {z ∈ F | P z}) := by
  have hF : F = {z ∈ F | P z} ∪ (A₁ ∪ A₂) := by
    rw [← hA]
    ext z
    simp only [mem_union, mem_ofPred_eq]
    tauto
  conv_lhs => rw [hF, hB]
  rw [image_union, image_union, biUnion_union]
  ext x
  simp only [mem_union]
  tauto

end DefectTQFT.ArcBall

end
