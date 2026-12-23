import Canon.Lemmas.FloerTheory.AbsoluteGrading.Winding.HoledPlane
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Existence.Standard.Dual
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.StableMappingClass.Moduli.HolomorphicGenus.RealSurface

/-!
# The genus of the surface of the standard layout

A map to the circle with degree zero along the standard circles and their duals has a continuous
logarithm: read on the plane with the holes it has one, which takes equal values at glued points
because it does so at the two ends of each dual arc.  So the classes of maps to the circle are free
on the dual classes of the two families, and the genus is the number of circles.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel.isNull_of_degree_eq_zero`: the
  logarithm.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel.isOfType`: the type of the
  surface. -/

noncomputable section

open Set Metric Filter Function Bruschlinsky Module FloerAnalysis HeegaardFloer

open scoped Topology Manifold ContDiff Real ComplexConjugate

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {n : ℕ} {i : Fin n} {w : ℂ}

open Classical in
/-- The point of the surface of a point of the plane with the holes. -/
def fold (n : ℕ) (w : ℂ) : Point n :=
  if h : ∃ i : Fin n, ‖w - mid n i‖ = 1 then point n (unglue n h.choose w) else point n w

/-- On a right rim it is glued. -/
theorem fold_of_eq (h : ‖w - mid n i‖ = 1) : fold n w = point n (unglue n i w) := by
  have hex : ∃ j : Fin n, ‖w - mid n j‖ = 1 := ⟨i, h⟩
  rw [fold, dif_pos hex]
  have h2 := hex.choose_spec
  generalize hex.choose = j at h2
  rcases eq_or_ne j i with rfl | hne
  · rfl
  · linarith [(two_lt_of_sub (h.trans_lt one_lt_two)).1 j hne]

/-- Plane points are kept. -/
theorem fold_of_isPlanePoint (h : IsPlanePoint n w) : fold n w = point n w := by
  rw [fold, dif_neg]
  rintro ⟨j, hj⟩
  exact (h j).2.ne' hj

/-- A point of the plane with the holes keeps off the open discs. -/
theorem mem_holedPlane_iff : w ∈ holedPlane (centre n) (fun _ => 1) ↔
    ∀ i : Fin n, 1 ≤ ‖w + mid n i‖ ∧ 1 ≤ ‖w - mid n i‖ := by
  refine ⟨fun h i => ⟨by simpa [centre_sideA] using h (sideA i),
    by simpa [centre_sideB] using h (sideB i)⟩, fun h => forall_side (fun i => ?_) fun i => ?_⟩
  · simpa [centre_sideA] using (h i).1
  · simpa [centre_sideB] using (h i).2

/-- The plane points are in the plane with the holes. -/
theorem mem_holedPlane_of_isPlanePoint (h : IsPlanePoint n w) :
    w ∈ holedPlane (centre n) (fun _ => 1) :=
  mem_holedPlane_iff.2 fun i => ⟨(h i).1, (h i).2.le⟩

/-- The glued rim is in the plane with the holes. -/
theorem mem_holedPlane_of_sub_eq_one (h : ‖w - mid n i‖ = 1) :
    w ∈ holedPlane (centre n) (fun _ => 1) :=
  mem_holedPlane_iff.2 fun j => by
    obtain ⟨hb, ha⟩ := two_lt_of_sub (h.trans_lt one_lt_two)
    refine ⟨by linarith [ha j], ?_⟩
    rcases eq_or_ne j i with rfl | hj
    · exact h.ge
    · linarith [hb j hj]

/-- The plane with the holes is carried continuously to the surface. -/
theorem continuousOn_fold : ContinuousOn (fold n) (holedPlane (centre n) fun _ => 1) := by
  intro w hw
  rw [mem_holedPlane_iff] at hw
  by_cases hex : ∃ i : Fin n, ‖w - mid n i‖ = 1
  · obtain ⟨i, hi⟩ := hex
    have hcol : unglue n i w ∈ collar n i :=
      mem_collar_of_eq_one (by rw [norm_unglue_add, hi, inv_one])
    have hne : w - mid n i ≠ 0 := fun e => by
      rw [e, norm_zero] at hi
      exact zero_ne_one hi
    have hcont : ContinuousAt (rimPoint i ∘ unglue n i) w :=
      ((continuousOn_param (.rim i)).continuousAt ((isOpen_dom _).mem_nhds hcol)).comp
        (contDiffAt_unglue (𝕜 := ℂ) (m := 0) hne).continuousAt
    refine hcont.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ (mem_holedPlane_iff.2 hw)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((isOpen_lt
      (f := fun u : ℂ => ‖u - mid n i‖) (g := fun _ => (2 : ℝ)) (by fun_prop)
      (by fun_prop)).mem_nhds (show ‖w - mid n i‖ < 2 by linarith))] with u hu hu2
    rw [mem_holedPlane_iff] at hu
    rcases (hu i).2.eq_or_lt with h1 | h1
    · rw [fold_of_eq h1.symm, comp_apply, rimPoint_of_le]
      rw [norm_unglue_add, ← h1, inv_one]
    · rw [fold_of_isPlanePoint, comp_apply, rimPoint_of_lt, glue_unglue]
      · rw [norm_unglue_add]
        exact inv_lt_one_of_one_lt₀ h1
      · intro j
        refine ⟨(hu j).1, ?_⟩
        rcases eq_or_ne j i with rfl | hj
        · exact h1
        · linarith [(two_lt_of_sub hu2).1 j hj]
  · have hp : IsPlanePoint n w := fun j =>
      ⟨(hw j).1, lt_of_le_of_ne (hw j).2 fun e => hex ⟨j, e.symm⟩⟩
    have hO : {u : ℂ | ∀ j : Fin n, 1 < ‖u - mid n j‖} ∈ 𝓝 w := by
      refine IsOpen.mem_nhds ?_ fun j => (hp j).2
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (by fun_prop)
    refine ((continuousOn_point w hp).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq_of_mem ?_
      (mem_holedPlane_iff.2 hw)
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hO] with u hu hu1
      exact fun j => ⟨(mem_holedPlane_iff.1 hu j).1, hu1 j⟩
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hO] with u hu hu1
      exact fold_of_isPlanePoint fun j => ⟨(mem_holedPlane_iff.1 hu j).1, hu1 j⟩

/-- The circle as a continuous map. -/
def stdCircleMap (i : Fin n) : C(Circle, Point n) :=
  ⟨circleAt i, (isSmoothEmbedding_circleAt i).isEmbedding.continuous⟩

/-- The dual circle as a continuous map. -/
def dualMap (i : Fin n) : C(Circle, Point n) :=
  ⟨dualAt i, (isSmoothEmbedding_dualAt i).isEmbedding.continuous⟩

variable {θ : C(Point n, Circle)}

/-- A map of degree zero along the standard circles has no turns on the rims. -/
theorem loopTurns_rim_eq_zero (hA : ∀ i, Circle.degree (θ.comp (stdCircleMap i)) = 0)
    (q : Fin (n * 2)) :
    loopTurns (fun t => (θ (fold n (centre n q + ((1 : ℝ) : ℂ) * t)) : ℂ)) = 0 := by
  have key : ∀ (i : Fin n) (m : C(Circle, Circle)) (f : Circle → ℂ),
      (∀ t, f t = (θ (circleAt i (m t)) : ℂ)) → loopTurns f = 0 := by
    intro i m f hf
    set g := (θ.comp (stdCircleMap i)).comp m
    have hfg : f = fun t => (g t : ℂ) := funext hf
    have h0 : ∀ t, (⟨fun t => (g t : ℂ), by fun_prop⟩ : C(Circle, ℂ)) t ≠ 0 :=
      fun t => Circle.coe_ne_zero _
    rw [hfg]
    refine (loopTurns_eq_degree h0).trans ?_
    rw [show Surface.Disc.directionFrom 0 _ h0 = g from ContinuousMap.ext fun t => Circle.ext
      (by simp [Surface.Disc.coe_directionFrom, Circle.norm_coe]), Circle.degree_comp, hA, zero_mul]
  refine forall_side (P := fun q => loopTurns
    (fun t => (θ (fold n (centre n q + ((1 : ℝ) : ℂ) * t)) : ℂ)) = 0) (fun i => ?_) (fun i => ?_) q
  · refine key i ⟨(·⁻¹), continuous_inv⟩ _ fun t => ?_
    have hc : -(mid n i : ℂ) + conj ((t⁻¹ : Circle) : ℂ) = centre n (sideA i) + ((1 : ℝ) : ℂ) * t := by
      rw [centre_sideA, Circle.coe_inv_eq_conj, Complex.conj_conj, Complex.ofReal_one, one_mul]
    simp only [ContinuousMap.coe_mk, circleAt, hc]
    rw [fold_of_isPlanePoint (hc ▸ isPlanePoint_circleAt i t⁻¹)]
  · refine key i ⟨fun t => Circle.exp π * t, by fun_prop⟩ _ fun t => ?_
    have h1 : ‖centre n (sideB i) + ((1 : ℝ) : ℂ) * t - mid n i‖ = 1 := by
      simp [centre_sideB, Circle.norm_coe]
    rw [fold_of_eq h1]
    refine congrArg (fun p => (θ p : ℂ)) (congrArg (point n) ?_)
    simp only [ContinuousMap.coe_mk, unglue, centre_sideB, Complex.ofReal_one, one_mul,
      add_sub_cancel_left, Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul,
      map_neg, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
    ring

/-- The punctured disc is connected. -/
theorem isPreconnected_punctured {R : ℝ} : IsPreconnected (ball (0 : ℂ) R \ {0}) := by
  have e : ball (0 : ℂ) R \ {0} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Circle.exp p.2) '' (Ioo 0 R ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨hz, hz0 : z ≠ 0⟩
      exact ⟨(‖z‖, Complex.arg z), ⟨⟨norm_pos_iff.2 hz0, mem_ball_zero_iff.1 hz⟩, trivial⟩,
        by simp [Circle.coe_exp]⟩
    · rintro ⟨⟨r, φ⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
      refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.2 h1.ne') (Circle.coe_ne_zero _)⟩
      simp [abs_of_pos h1, h2]
  rw [e]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

/-- **A map to the circle with degree zero along the standard circles and their duals has a
logarithm.** -/
theorem isNull_of_degree_eq_zero (hA : ∀ i, Circle.degree (θ.comp (stdCircleMap i)) = 0)
    (hB : ∀ i, Circle.degree (θ.comp (dualMap i)) = 0) : IsNull θ := by
  classical
  set P := holedPlane (centre n) (fun _ : Fin (n * 2) => (1 : ℝ))
  obtain ⟨L, hL, hLe⟩ := exists_log_holedPlane (h := fun w => (θ (fold n w) : ℂ))
    (fun _ => one_pos) separated_centre
    (continuous_subtype_val.comp_continuousOn (θ.continuous.comp_continuousOn continuousOn_fold))
    (fun _ _ => Circle.coe_ne_zero _) (loopTurns_rim_eq_zero hA)
  set ψ : ℂ → ℝ := fun w => (L w).im
  have hψc : Continuous ψ := Complex.continuous_im.comp hL
  have hψ : ∀ w ∈ P, Circle.exp (ψ w) = θ (fold n w) := fun w hw => by
    have e := hLe w hw
    have hre : (L w).re = 0 := Real.exp_eq_one_iff _ |>.1 (by
      rw [← Complex.norm_exp, e, Circle.norm_coe])
    refine Circle.ext ?_
    rw [Circle.coe_exp, ← e]
    congr 1
    apply Complex.ext <;> simp [ψ, hre]
  -- the logarithm takes one value at glued points of the rims
  have hglue : ∀ (i : Fin n) (v : ℂ), ‖v + mid n i‖ = 1 → ψ (glue n i v) = ψ v := by
    intro i
    have hplane : ∀ t : Circle, IsPlanePoint n (-(mid n i : ℂ) + conj (t : ℂ)) :=
      isPlanePoint_circleAt i
    have hright : ∀ t : Circle, ‖glue n i (-(mid n i : ℂ) + conj (t : ℂ)) - mid n i‖ = 1 :=
      fun t => by rw [norm_glue_sub, norm_circleAt, inv_one]
    have hexp : ∀ t : Circle, Circle.exp (ψ (glue n i (-(mid n i : ℂ) + conj (t : ℂ)))) =
        Circle.exp (ψ (-(mid n i : ℂ) + conj (t : ℂ))) := fun t => by
      rw [hψ _ (mem_holedPlane_of_sub_eq_one (hright t)), fold_of_eq (hright t), unglue_glue,
        hψ _ (mem_holedPlane_of_isPlanePoint (hplane t)), fold_of_isPlanePoint (hplane t)]
    -- the two ends of the dual arc
    obtain ⟨φ, hφ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero (hB i)
    have hmem : ∀ a ∈ Icc (0 : ℝ) (2 * π), arc i (arcParam i a) ∈ P ∧
        fold n (arc i (arcParam i a)) = dualAt i (Circle.exp a) := fun a ha => by
      rcases ha.2.eq_or_lt with rfl | hlt
      · have hg := (glue_arc_arcParam i 0).symm
        rw [zero_add] at hg
        have h1 : ‖arc i (arcParam i (2 * π)) - mid n i‖ = 1 := by
          rw [hg, norm_glue_sub, norm_arc_zero, inv_one]
        refine ⟨mem_holedPlane_of_sub_eq_one h1, ?_⟩
        rw [fold_of_eq h1, hg, unglue_glue, Circle.exp_two_pi, ← Circle.exp_zero, dualAt_one,
          crossing]
      · have hp := isPlanePoint_arc (i := i) ⟨ha.1, hlt⟩
        refine ⟨mem_holedPlane_of_isPlanePoint hp, ?_⟩
        rw [fold_of_isPlanePoint hp, dualAt_exp, dualCurve,
          (toIcoMod_eq_self _).2 ⟨ha.1, by simpa using hlt⟩]
    have hne : (0 : ℝ) ≤ 2 * π := by positivity
    have : Nonempty (Icc (0 : ℝ) (2 * π)) := ⟨⟨0, left_mem_Icc.2 hne⟩⟩
    have : PreconnectedSpace (Icc (0 : ℝ) (2 * π)) :=
      Subtype.preconnectedSpace isPreconnected_Icc
    obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq
      (F := fun a : Icc (0 : ℝ) (2 * π) => ψ (arc i (arcParam i a)))
      (G := fun a => φ (Circle.exp a))
      (hψc.comp ((contDiff_arc_arcParam i).continuous.comp continuous_subtype_val)) (by fun_prop)
      fun a => by
        rw [hψ _ (hmem a a.2).1, (hmem a a.2).2]
        exact hφ _
    have hends : ψ (arc i (arcParam i (2 * π))) = ψ (arc i (arcParam i 0)) := by
      rw [hm ⟨2 * π, right_mem_Icc.2 hne⟩, hm ⟨0, left_mem_Icc.2 hne⟩, Circle.exp_two_pi,
        Circle.exp_zero]
    obtain ⟨t₀, ht₀⟩ := crossing_mem_range_circleAt i
    have e₀ : -(mid n i : ℂ) + conj (t₀ : ℂ) = arc i (arcParam i 0) :=
      point_injective (hplane t₀) (isPlanePoint_arc ⟨le_rfl, Real.two_pi_pos⟩) ht₀
    have hfun := Circle.eq_of_exp_eq
      (F := fun t : Circle => ψ (glue n i (-(mid n i : ℂ) + conj (t : ℂ))))
      (G := fun t : Circle => ψ (-(mid n i : ℂ) + conj (t : ℂ)))
      (hψc.comp (continuous_iff_continuousAt.2 fun t =>
        (contDiffAt_glue (𝕜 := ℝ) (m := 0)
          (add_mid_ne_zero (mem_collar_of_eq_one (norm_circleAt i t)))).continuousAt.comp
          (f := fun t : Circle => -(mid n i : ℂ) + conj (t : ℂ)) (by fun_prop)))
      (by fun_prop) hexp t₀
      (by simp only [e₀, glue_arc_arcParam, zero_add]; exact hends)
    intro v hv
    obtain ⟨t, ht⟩ := (point_mem_range_circleAt
      (isPlanePoint_of_collar (mem_collar_of_eq_one hv) hv.ge)).2 hv
    rw [← point_injective (hplane t) (isPlanePoint_of_collar (mem_collar_of_eq_one hv) hv.ge) ht]
    exact congrFun hfun t
  -- about infinity
  have hdom0 : (0 : ℂ) ∈ infDom n := mem_ball_self (by positivity)
  obtain ⟨ℓ, hℓc, hℓe⟩ := Complex.exists_continuousOn_log_of_starConvex
    ((convex_ball (0 : ℂ) (4 * (n : ℝ) + 3)⁻¹).starConvex hdom0) hdom0
    (F := fun u => (θ (infPoint u) : ℂ))
    (continuous_subtype_val.comp_continuousOn
      (θ.continuous.comp_continuousOn (continuousOn_param .puncture)))
    fun _ _ => Circle.coe_ne_zero _
  set G : ℂ → ℝ := fun u => (ℓ u).im
  have hG : ∀ u ∈ infDom n, Circle.exp (G u) = θ (infPoint u) := fun u hu => by
    have e := hℓe u hu
    have hre : (ℓ u).re = 0 := Real.exp_eq_one_iff _ |>.1 (by
      rw [← Complex.norm_exp, e, Circle.norm_coe])
    refine Circle.ext ?_
    rw [Circle.coe_exp, ← e]
    congr 1
    apply Complex.ext <;> simp [G, hre]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ u ∈ infDom n, u ≠ 0 → ψ u⁻¹ = G u + m * (2 * π) := by
    set U : Set ℂ := infDom n \ {0}
    have : PreconnectedSpace U := Subtype.preconnectedSpace isPreconnected_punctured
    have : Nonempty U := ⟨⟨((4 * (n : ℝ) + 4)⁻¹ : ℝ), mem_ball_zero_iff.2 (by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact inv_strictAnti₀ (by positivity) (by linarith)),
      fun h => (inv_pos.2 (by positivity : (0 : ℝ) < 4 * (n : ℝ) + 4)).ne'
        (Complex.ofReal_eq_zero.1 h)⟩⟩
    obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (F := fun u : U => ψ (u : ℂ)⁻¹)
      (G := fun u : U => G u)
      (hψc.comp (continuous_subtype_val.inv₀ fun u => u.2.2))
      ((Complex.continuous_im.comp_continuousOn hℓc).comp_continuous continuous_subtype_val
        fun u => u.2.1)
      fun u => by
        have hp := isPlanePoint_of_mem_openPlane (inv_mem_openPlane u.2.1 u.2.2)
        rw [hψ _ (mem_holedPlane_of_isPlanePoint hp), hG _ u.2.1, fold_of_isPlanePoint hp,
          infPoint_of_ne u.2.2]
    exact ⟨m, fun u hu hu0 => hm ⟨u, hu, hu0⟩⟩
  set F : Point n → ℝ := fun p => if p = infinity then G 0 + m * (2 * π) else ψ (coord p)
  have hFp : ∀ w, IsPlanePoint n w → F (point n w) = ψ w := fun w hw => by
    simp only [F, if_neg (point_ne_infinity hw), coord_point hw]
  have hF : Continuous F := by
    refine continuous_iff.2 fun k => ?_
    match k with
    | .puncture =>
      refine (((Complex.continuous_im.comp_continuousOn hℓc).add
        (continuousOn_const (c := m * (2 * π)))).congr
        fun u hu => ?_ : ContinuousOn (F ∘ param .puncture) (infDom n))
      show F (infPoint u) = G u + m * (2 * π)
      rcases eq_or_ne u 0 with rfl | hu0
      · simp [F, infPoint_zero]
      · rw [infPoint_of_ne hu0, hFp _ (isPlanePoint_of_mem_openPlane (inv_mem_openPlane hu hu0)),
          hm u hu hu0]
    | .plane => exact hψc.continuousOn.congr fun w hw => hFp w (isPlanePoint_of_mem_openPlane hw)
    | .rim i =>
      rw [continuousOn_iff_continuous_domRestrict]
      have e : (collar n i).domRestrict (F ∘ param (.rim i)) = fun v : collar n i =>
          if 1 ≤ ‖(v : ℂ) + mid n i‖ then ψ v else ψ (glue n i v) := funext fun v => by
        show F (rimPoint i (v : ℂ)) = _
        split_ifs with h
        · rw [rimPoint_of_le h, hFp _ (isPlanePoint_of_collar v.2 h)]
        · rw [rimPoint_of_lt (not_le.1 h),
            hFp _ (isPlanePoint_of_mem_openPlane (glue_mem_openPlane v.2 (not_le.1 h)))]
      show Continuous ((collar n i).domRestrict (F ∘ param (.rim i)))
      rw [e]
      refine Continuous.if_le (hψc.comp continuous_subtype_val) ?_ continuous_const (by fun_prop)
        fun v hv => (hglue i v hv.symm).symm
      exact continuous_iff_continuousAt.2 fun v => hψc.continuousAt.comp
        ((contDiffAt_glue (𝕜 := ℝ) (m := 0) (add_mid_ne_zero v.2)).continuousAt.comp
          continuous_subtype_val.continuousAt)
  refine ⟨⟨F, hF⟩, fun p => ?_⟩
  rcases exists_eq p with rfl | ⟨w, hw, rfl⟩
  · show θ infinity = Circle.exp (F infinity)
    rw [show F infinity = G 0 + m * (2 * π) from if_pos rfl, Circle.exp_add,
      Circle.exp_int_mul_two_pi, mul_one, hG 0 hdom0, infPoint_zero]
  · show θ (point n w) = Circle.exp (F (point n w))
    rw [hFp w hw, hψ w (mem_holedPlane_of_isPlanePoint hw), fold_of_isPlanePoint hw]

variable (n) in
/-- **The surface is closed of genus `n`.** -/
theorem isOfType : Surface.IsOfType (Point n) n 0 0 := by
  classical
  obtain ⟨g, hg, hfin, hrk⟩ := StableMappingClass.Moduli.exists_isOfType_and_finrank_H1 (Point n)
  have hdp := isDualPair_circleAt_dualAt (n := n)
  obtain ⟨v, hva, hvb⟩ := hdp.exists_dual_classes isAttachingFamily_circleAt isAttachingFamily_dualAt
  obtain ⟨u, hub, hua⟩ :=
    hdp.symm.exists_dual_classes isAttachingFamily_dualAt isAttachingFamily_circleAt
  let E : H1 (Point n) →ₗ[ℤ] Fin n ⊕ Fin n → ℤ :=
    LinearMap.pi fun k => degree (Sum.elim stdCircleMap dualMap k)
  have hinj : Injective E := (injective_iff_map_eq_zero E).2 fun x hx => by
    obtain ⟨θ, rfl⟩ := cls_surjective x
    exact cls_eq_zero_iff.2 (isNull_of_degree_eq_zero (fun i => congrFun hx (Sum.inl i))
      fun i => congrFun hx (Sum.inr i))
  have hsurj : Surjective E := fun c => by
    refine ⟨Fintype.linearCombination ℤ (Sum.elim v u) c, funext fun k => ?_⟩
    rcases k with k | k <;>
      simp [E, stdCircleMap, dualMap, Fintype.linearCombination_apply, Fintype.sum_sum_type, map_sum,
        hva, hvb, hub, hua]
  have h := (LinearEquiv.ofBijective E ⟨hinj, hsurj⟩).finrank_eq
  rw [hrk, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at h
  rwa [show g = n by omega] at hg

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel
