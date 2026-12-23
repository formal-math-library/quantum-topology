/-
Holomorphic maps to the closed disc that have the class of the disc.
-/
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.FurtherProofs.OoguriVafa.HolomorphicFunction
import Canon.Lemmas.FurtherProofs.SkeinCount.CurveClass
import Canon.Lemmas.FurtherProofs.SkeinCount.Zeros
import Canon.Lemmas.RiemannSurface.DiscBranchedCover
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv

/-!
# Discs of degree one

A holomorphic function on a compact Riemann surface with boundary, of absolute value one on the
boundary and constant on no component, is a branched cover of the closed unit disc.  Its class
relative to the complement of zero is the degree times the class of the disc.  If the degree is one
it is a biholomorphism onto the disc.

## Main results

* `FurtherProofs.OoguriVafa.hasClass_of_homotopy`: homotopic maps have the same class.
* `FurtherProofs.OoguriVafa.bijective_of_hasClass`: the class of the disc gives a bijection.
* `FurtherProofs.OoguriVafa.exists_isBiholomorphism_disc`: it gives a biholomorphism.
-/

open AlgebraicTopology Canon.Models.CayleyDisc DiscBranchedCover EuclideanHalfSpace Filter
  JHolomorphic Metric Set SkeinCount SkeinsOnBranes Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.OoguriVafa

section Homotopy

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {X : Type} [TopologicalSpace X] {L : Set X} {u v : S → X}
  {A : relativeHomology ℤ (univ : Set X) L (subset_univ L) 2}

/-- The class does not change along a homotopy. -/
theorem hasClass_of_homotopy (h : HasClass L u A) (H : C(unitInterval × S, X))
    (h0 : ∀ p, H (0, p) = u p) (h1 : ∀ p, H (1, p) = v p)
    (hH : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ t, H (t, p) ∈ L) : HasClass L v A := by
  obtain ⟨hu, hL, z, hz, rfl⟩ := hasClass_iff.1 h
  have e0 : homotopySlice H 0 = ⟨u, hu⟩ := ContinuousMap.ext h0
  obtain rfl : ⇑(homotopySlice H 1) = v := funext h1
  refine hasClass_iff.2 ⟨(homotopySlice H 1).continuous, fun p hp => hH p hp 1, z, hz, ?_⟩
  refine relChainClass_eq_of_homologousRel (n := 2) (push_mem hu hL hz) ⟨prismOperator H 2 z,
    prismOperator H 1 (singularChainBoundary S 2 z),
    prismOperator_mem_singularChainsIn H 1 hH hz.2.1, ?_⟩
  rw [singularChainBoundary_prismOperator_succ, e0]
  rfl

end Homotopy

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {a : S → ℂ}

/-- A holomorphic function of absolute value one on the boundary that is constant on no component
takes its values in the disc. -/
theorem isDiscMap_of_contMDiff [CompactSpace S] (ha : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ a)
    (hh : ∀ p, mvfderiv (𝓡∂ 2) a p (EuclideanSpace.single 0 (1 : ℝ)) =
      Complex.I * mvfderiv (𝓡∂ 2) a p (EuclideanSpace.single 1 (1 : ℝ)))
    (hb : ∀ p ∈ (𝓡∂ 2).boundary S, ‖a p‖ = 1)
    (hn : ∀ p, ∃ q ∈ connectedComponent p, a q ≠ a p) : IsDiscMap a where
  continuous := ha.continuous
  holomorphic e he z hz := (differentiableAt_comp_symm he hz.1 hz.2
    ((ha _).mdifferentiableAt (by simp)) (hh _)).differentiableWithinAt
  norm_le q := by
    obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMaxOn ⟨q, mem_univ q⟩
      ha.continuous.norm.continuousOn
    refine (hm (mem_univ q)).trans (not_lt.1 fun hlt => ?_)
    have hK : IsOpen {r | a r = a m} := isOpen_iff_mem_nhds.2 fun r (hr : a r = a m) => by
      set e := chartAt (EuclideanHalfSpace 2) r
      have hre : r ∈ e.source := mem_chart_source _ r
      have hi : 0 < (coord e r).im := (coord_im_nonneg e r).lt_of_ne fun h =>
        hlt.ne' ((congrArg norm hr.symm).trans
          (hb r ((coord_im_eq_zero_iff (chart_mem_atlas _ r) hre).1 h.symm)))
      have h1 := Complex.eventually_eq_of_isLocalMax_norm (f := a ∘ e.symm ∘ ofComplex)
        (c := coord e r) ?_ (.of_forall fun z => ?_)
      · filter_upwards [((continuousOn_coord e).continuousAt
          (e.open_source.mem_nhds hre)).eventually h1, e.open_source.mem_nhds hre] with s hs hse
        exact (congrArg a (param_coord e hse)).symm.trans
          (hs.trans ((congrArg a (param_coord e hre)).trans hr))
      · filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hi,
          (isOpen_preimage_target e).mem_nhds (coord_mem_half e hre).2] with z hz hze
        exact differentiableAt_comp_symm (chart_mem_atlas _ r) hz hze
          ((ha _).mdifferentiableAt (by simp)) (hh _)
      · refine (hm (mem_univ (param e z))).trans_eq (congrArg norm ?_)
        exact hr.symm.trans (congrArg a (param_coord e hre)).symm
    obtain ⟨r, hr, hne⟩ := hn m
    exact hne (IsClopen.connectedComponent_subset ⟨isClosed_eq ha.continuous continuous_const, hK⟩
      rfl hr)
  norm_boundary := hb

/-- A function that takes two values on each component is nowhere locally constant. -/
theorem isNowhereConstant_of_exists_ne (ha : IsDiscMap a)
    (hn : ∀ p, ∃ q ∈ connectedComponent p, a q ≠ a p) : IsNowhereConstant a := by
  refine ha.isNowhereConstant fun q => ?_
  by_contra! h
  obtain ⟨r, hr, hne⟩ := hn q
  have : PreconnectedSpace (connectedComponent q) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponent
  have hl : IsLocallyConstant fun p : connectedComponent q => a p :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun p =>
      continuous_subtype_val.continuousAt.eventually (h p p.2)
  exact hne (hl.apply_eq_of_preconnectedSpace ⟨r, hr⟩ ⟨q, mem_connectedComponent⟩)

/-- At a simple interior point the derivative in the chart is not zero. -/
theorem exists_hasDerivAt_of_isSimplePoint (ha : IsDiscMap a) {p : S}
    (hp : (𝓡∂ 2).IsInteriorPoint p) (hs : IsSimplePoint a p) :
    ∃ c ≠ 0, HasDerivAt (a ∘ (chartAt (EuclideanHalfSpace 2) p).symm ∘ ofComplex) c
      (toComplex (chartAt (EuclideanHalfSpace 2) p p)) := by
  obtain ⟨N, hN, hinj⟩ := hs
  set e := chartAt (EuclideanHalfSpace 2) p
  have hpe : p ∈ e.source := mem_chart_source _ p
  have hO : IsOpen {z : ℂ | 0 < z.im ∧ ofComplex z ∈ e.target ∩ e.symm ⁻¹' interior N} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      ((e.symm.isOpen_inter_preimage isOpen_interior).preimage continuous_ofComplex)
  have hm : coord e p ∈ {z : ℂ | 0 < z.im ∧ ofComplex z ∈ e.target ∩ e.symm ⁻¹' interior N} := by
    refine ⟨BorderedRiemannSurface.toComplex_chart_im_pos (chart_mem_atlas _ p) hpe hp,
      (coord_mem_half e hpe).2, ?_⟩
    have := param_coord e hpe
    rw [param] at this
    rw [mem_preimage, this]
    exact mem_interior_iff_mem_nhds.2 hN
  have hd : DifferentiableOn ℂ (a ∘ e.symm ∘ ofComplex)
      {z : ℂ | 0 < z.im ∧ ofComplex z ∈ e.target ∩ e.symm ⁻¹' interior N} :=
    (ha.holomorphic e (chart_mem_atlas _ p)).mono fun z hz => ⟨hz.1, hz.2.1⟩
  refine ⟨_, StableMappingClass.Moduli.deriv_ne_zero_of_injOn hO hd (fun z hz z' hz' h => ?_) hm,
    (hd.differentiableAt (hO.mem_nhds hm)).hasDerivAt⟩
  have h1 := e.symm.injOn hz.2.1 hz'.2.1
    (hinj (interior_subset hz.2.2) (interior_subset hz'.2.2) h)
  rw [← toComplex_ofComplex hz.1.le, h1, toComplex_ofComplex hz'.1.le]

/-- **A holomorphic map to the disc with the class of the disc is bijective.** -/
theorem bijective_of_hasClass [CompactSpace S] (ha : IsDiscMap a) (hn : IsNowhereConstant a)
    (hc : HasClass ({0}ᶜ : Set ℂ) a (discClass ({0}ᶜ : Set ℂ) fun z => z)) :
    Function.Injective a ∧ closedBall 0 1 ⊆ range a := by
  obtain ⟨d, hd⟩ := ha.exists_degree hn
  -- a value in the open disc taken at simple points only
  obtain ⟨w, hw, hws⟩ : ∃ w ∈ ball (0 : ℂ) 1, ∀ q, a q = w → IsSimplePoint a q := by
    obtain ⟨w, hw, hw'⟩ := (infinite_of_mem_nhds (0 : ℂ)
      (ball_mem_nhds 0 one_pos)).exists_notMem_finite ((ha.finite_not_isSimplePoint hn).image a)
    exact ⟨w, hw, fun q hq => by_contra fun h => hw' ⟨q, h, hq⟩⟩
  rw [mem_ball_zero_iff] at hw
  have hfin := ha.finite_fibre hn w
  have hi : ∀ p ∈ hfin.toFinset, (𝓡∂ 2).IsInteriorPoint p := fun p hp =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).2 fun hb => hw.ne
      ((congrArg norm (hfin.mem_toFinset.1 hp)).symm.trans (ha.norm_boundary p hb))
  have hcont : Continuous fun p => a p - w := ha.continuous.sub continuous_const
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_surface
    (BorderedRiemannSurface.orientation S)
  have h1 := relChainClass_push_zeros hcont (P := hfin.toFinset)
    (fun p => sub_eq_zero.trans hfin.mem_toFinset.symm) hi (fun p hp => by
      obtain ⟨c, hc0, hc⟩ := exists_hasDerivAt_of_isSimplePoint ha (hi p hp)
        (hws p (hfin.mem_toFinset.1 hp))
      exact ⟨c, hc0, hc.sub_const w⟩) hz
  have hb : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ t : unitInterval, a p - ((t : ℝ) : ℂ) * w ≠ 0 :=
    fun p hp t h => by
      have h2 := congrArg norm (sub_eq_zero.1 h)
      rw [ha.norm_boundary p hp, norm_mul, Complex.norm_real, Real.norm_of_nonneg t.2.1] at h2
      nlinarith [t.2.2, norm_nonneg w]
  have h2 : HasClass ({0}ᶜ : Set ℂ) (fun p => a p - w) (discClass ({0}ᶜ : Set ℂ) fun z => z) :=
    hasClass_of_homotopy hc ⟨fun p => a p.2 - ((p.1 : ℝ) : ℂ) * w, by
      have := ha.continuous
      fun_prop⟩ (fun p => by simp) (fun p => by simp) hb
  have hL : MapsTo (fun p => a p - w) ((𝓡∂ 2).boundary S) ({0}ᶜ : Set ℂ) := fun p hp => by
    simpa using hb p hp 1
  have h3 := (existsUnique_hasClass hcont hL).unique h2 (hasClass_iff.2 ⟨hcont, hL, z, hz, rfl⟩)
  obtain rfl : d = 1 := by
    by_contra hne
    refine zsmul_discClass_ne_zero (n := (d : ℤ) - 1) (by omega) ?_
    rw [sub_zsmul, one_zsmul, add_neg_eq_zero, ← (hd w hw.le).2 hws, ncard_eq_toFinset_card _ hfin]
    exact (h3.trans h1).symm
  have hinj : Function.Injective a := fun p q h =>
    (ncard_le_one (ha.finite_fibre hn (a q))).1 (hd _ (ha.norm_le q)).1 p h q rfl
  refine ⟨hinj, fun v hv => ?_⟩
  obtain ⟨q, hq⟩ := ncard_eq_one.1 ((hd v (mem_closedBall_zero_iff.1 hv)).2 fun q _ =>
    ⟨univ, univ_mem, hinj.injOn⟩)
  exact ⟨q, hq.symm.subset rfl⟩

/-- The derivative of an injective holomorphic map to the disc has no zeros, also not on the
boundary. -/
theorem mvfderiv_ne_zero_of_injective (ha : IsDiscMap a) (hinj : Function.Injective a) {p : S}
    (hd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) a p)
    (hh : mvfderiv (𝓡∂ 2) a p (EuclideanSpace.single 0 (1 : ℝ)) =
      Complex.I * mvfderiv (𝓡∂ 2) a p (EuclideanSpace.single 1 (1 : ℝ))) :
    mvfderiv (𝓡∂ 2) a p (EuclideanSpace.single 1 (1 : ℝ)) ≠ 0 := by
  by_cases hb : (𝓡∂ 2).IsBoundaryPoint p
  swap
  · have hi := ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).2 hb
    obtain ⟨c, hc0, hc⟩ := exists_hasDerivAt_of_isSimplePoint ha hi ⟨univ, univ_mem, hinj.injOn⟩
    rwa [(hasDerivAt_chartAt hi hd hh).unique hc]
  intro h0
  set e := chartAt (EuclideanHalfSpace 2) p
  have hpe : p ∈ e.source := mem_chart_source _ p
  have hx := (coord_im_eq_zero_iff (chart_mem_atlas _ p) hpe).2 hb
  obtain ⟨r, hr, F, hF, hF0, h⟩ := ha.exists_boundary_extension (chart_mem_atlas _ p) hpe hb
  have h1 : HasDerivAt (fun t : ℝ => a (param e (coord e p + t)))
      (mvfderiv (𝓡∂ 2) a p (EuclideanSpace.single 1 (1 : ℝ))) 0 := by
    have h2 : HasFDerivWithinAt (a ∘ (extChartAt (𝓡∂ 2) p).symm)
      (show EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ from mvfderiv (𝓡∂ 2) a p) (range (𝓡∂ 2))
      (extChartAt (𝓡∂ 2) p p) := hd.hasMFDerivAt.2
    have h3 : HasDerivAt (fun t : ℝ => Disc.planeEquiv.symm (coord e p + t))
        (EuclideanSpace.single 1 (1 : ℝ)) 0 := by
      rw [← Disc.planeEquiv.symm_apply_apply (EuclideanSpace.single 1 (1 : ℝ)),
        Disc.planeEquiv_single_one]
      exact Disc.planeEquiv.symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add (coord e p))
    refine h2.comp_hasDerivAt_of_eq (0 : ℝ) h3 (.of_forall fun t => ?_) ?_
    · rw [range_modelWithCornersEuclideanHalfSpace]
      show 0 ≤ (coord e p + t).im
      simpa using coord_im_nonneg e p
    · rw [Complex.ofReal_zero, add_zero]
      ext i
      fin_cases i <;> rfl
  have hc0 : a p ≠ 0 := norm_ne_zero_iff.1 ((ha.norm_boundary p hb).trans_ne one_ne_zero)
  have hM : DifferentiableAt ℂ (toHalfPlane (a p)) (a p) :=
    ((differentiableAt_id.const_sub (a p)).const_mul Complex.I).div
      (differentiableAt_id.const_add (a p)) (by simpa [← two_mul] using hc0)
  have hline : Tendsto (fun t : ℝ => coord e p + (t : ℂ)) (𝓝 0) (𝓝 (coord e p)) := by
    have h3 : Continuous fun t : ℝ => coord e p + (t : ℂ) := by fun_prop
    simpa using h3.tendsto 0
  have hball := hline.eventually (ball_mem_nhds (coord e p) hr)
  have h4 : HasDerivAt (fun t : ℝ => F (coord e p + t)) 0 0 := by
    have h5 := HasDerivAt.comp_of_eq (0 : ℝ) hM.hasDerivAt (h0 ▸ h1) (by
      rw [Complex.ofReal_zero, add_zero, param_coord e hpe])
    rw [mul_zero] at h5
    refine h5.congr_of_eventuallyEq ?_
    filter_upwards [hball] with t ht
    exact ((h _ ht).2.2 (by simpa using coord_im_nonneg e p)).2.2.1
  have hxr : ((coord e p).re : ℂ) = coord e p := Complex.ext rfl (by simpa using hx.symm)
  obtain ⟨c, hc, hFc⟩ := RealLineReflection.deriv_pos_of_mapsTo (F := F) (x := (coord e p).re)
    (hxr.symm ▸ hF _ (mem_ball_self hr)) (by rw [hxr, hF0, Complex.zero_im]) (by
      rw [hxr]
      filter_upwards [ball_mem_nhds (coord e p) hr] with z hz hi
      exact ((h z hz).2.2 hi).2.2.2) fun h7 => by
    rw [hxr] at h7
    obtain ⟨t, ⟨ht, htF⟩, ht0⟩ := (((hball.and (hline.eventually h7)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
    obtain ⟨hz, hne, hz', -⟩ := (h _ ht).2.2 (by simpa using coord_im_nonneg e p)
    have h9 := toHalfPlane_inj (w' := a p) hc0 hne (by simpa [← two_mul] using hc0)
      (hz'.symm.trans ((htF.trans hF0).trans (by simp [toHalfPlane])))
    have h10 := coord_param e hz
    rw [hinj h9] at h10
    exact ht0 (by simpa using h10)
  rw [hxr] at hFc
  have h11 := HasDerivAt.comp_of_eq (0 : ℝ) hFc
    ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add (coord e p)) (by simp)
  simpa [hc.ne'] using h11.unique h4

/-- A map to the disc is smooth if its values in the plane are. -/
theorem contMDiff_of_val {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {e : M → Surface} (h : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun p => val (e p)) :
    ContMDiff I (𝓡∂ 2) ∞ e := fun p => by
  refine contMDiffAt_iff_target.2 ⟨IsInducing.subtypeVal.continuousAt_iff.2
    h.continuous.continuousAt, ?_⟩
  have h1 : extChartAt (𝓡∂ 2) (e p) ∘ e = (fun z => Disc.planeEquiv.symm
      (cayley (Disc.index (e p)) z)) ∘ fun q => val (e q) := funext fun q => by
    rw [Function.comp_apply, Function.comp_apply, ContinuousLinearEquiv.eq_symm_apply,
      Disc.planeEquiv_apply, planeCoord_apply, ← toComplex_chart, ← Disc.chartAt_eq]
    rfl
  have h2 : ContDiffAt ℂ ∞ (cayley (Disc.index (e p))) (val (e p)) :=
    (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id)).div
      (contDiffAt_const.sub contDiffAt_id) (sub_ne_zero.2 (Disc.val_ne_centre (e p)).symm)
  rw [h1]
  exact (Disc.planeEquiv.symm.contDiff.contDiffAt.comp _
    (h2.restrict_scalars ℝ)).contMDiffAt.comp p (h p)

omit [BorderedRiemannSurface S] in
/-- A map to the disc is holomorphic if its values in the plane are. -/
theorem isHolomorphic_of_isDiscMap {e : S → Surface} (h : IsDiscMap fun p => val (e p)) :
    BorderedRiemannSurface.IsHolomorphic e := by
  refine ⟨IsInducing.subtypeVal.continuous_iff.2 h.continuous, ?_⟩
  rintro c hc _ ⟨b, rfl⟩
  refine BorderedRiemannSurface.isHolomorphicInside_of_eventuallyEq fun z hz hs =>
    ⟨fun u => cayley b (val (e (c.symm (ofComplex u)))), ?_,
      .of_forall fun u => toComplex_chart b _⟩
  have h1 : DifferentiableAt ℂ (fun u => val (e (c.symm (ofComplex u)))) z :=
    (h.holomorphic c hc).differentiableAt (((isOpen_lt continuous_const
      Complex.continuous_im).inter (isOpen_preimage_target c)).mem_nhds ⟨hz, hs.1⟩)
  exact ((h1.const_add _).const_mul _).div (h1.const_sub _) (sub_ne_zero.2 (Ne.symm hs.2))

/-- **A holomorphic map to the unit disc with the class of the disc is a biholomorphism.** -/
theorem exists_isBiholomorphism_disc [CompactSpace S]
    (ha : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ a)
    (hh : ∀ p, mvfderiv (𝓡∂ 2) a p (EuclideanSpace.single 0 (1 : ℝ)) =
      Complex.I * mvfderiv (𝓡∂ 2) a p (EuclideanSpace.single 1 (1 : ℝ)))
    (hb : ∀ p ∈ (𝓡∂ 2).boundary S, ‖a p‖ = 1) (hn : ∀ p, ∃ q ∈ connectedComponent p, a q ≠ a p)
    (hc : HasClass ({0}ᶜ : Set ℂ) a (discClass ({0}ᶜ : Set ℂ) fun z => z)) :
    ∃ e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Surface, BorderedRiemannSurface.IsBiholomorphism e ∧
      ∀ p, val (e p) = a p := by
  have had := isDiscMap_of_contMDiff ha hh hb hn
  obtain ⟨hinj, hsurj⟩ := bijective_of_hasClass had (isNowhereConstant_of_exists_ne had hn) hc
  let e : S → Surface := fun p => ⟨a p, mem_closedBall_zero_iff.2 (had.norm_le p)⟩
  have he : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ e := contMDiff_of_val ha
  have hbij : Function.Bijective e := ⟨fun p q h => hinj (congrArg val h), fun q => by
    obtain ⟨p, hp⟩ := hsurj (mem_closedBall_zero_iff.2 (norm_val_le q))
    exact ⟨p, val_injective hp⟩⟩
  have hloc : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ e := fun p => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary he ?_
      (.of_forall fun q hq => (mem_boundary_iff _).2 (hb q hq))
    let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) e p).toLinearMap
    have hL : Function.Injective L := (injective_iff_map_eq_zero L).2 fun v hv => by
      have h1 := ((Disc.contMDiff_val (e p)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
        ((he p).mdifferentiableAt (by simp)).hasMFDerivAt
      have h2 : mvfderiv (𝓡∂ 2) a p v = 0 := (DFunLike.congr_fun h1.mfderiv v).trans
        ((congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) val (e p)) hv).trans (map_zero _))
      rw [mvfderiv_eq_mul (hh p)] at h2
      exact Disc.planeEquiv.map_eq_zero_iff.1 ((mul_eq_zero.1 h2).resolve_left
        (mvfderiv_ne_zero_of_injective had hinj ((ha p).mdifferentiableAt (by simp)) (hh p)))
    have hs : Function.Surjective L := LinearMap.injective_iff_surjective.1 hL
    exact ⟨hL, hs⟩
  exact ⟨hloc.diffeomorphOfBijective hbij,
    isBiholomorphism_of_isHolomorphic (isHolomorphic_of_isDiscMap had), fun p => rfl⟩

end FurtherProofs.OoguriVafa
