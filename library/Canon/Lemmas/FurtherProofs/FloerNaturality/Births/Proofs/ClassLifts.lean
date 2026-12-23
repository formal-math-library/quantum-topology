/-
Classes of maps to the circle before and after surgery on a circle.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.BandMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CarriedDuals
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutLifts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.Windings
import Canon.Lemmas.Topology.CircleMissesPoint

/-!
# Classes of maps to the circle under surgery

A class of maps to the circle on the surface that is cut along a circle and capped has maps that are
one near the new points. Hence it is a class of the old surface off the circle, and all classes that
do not wind along the circle arise in this way.

## Main results

* `FurtherProofs.FloerNaturality.exists_eventually_eq_one`: maps that are one near a closed set;
* `FurtherProofs.FloerNaturality.Cut.exists_liftsClass`: classes lift;
* `FurtherProofs.FloerNaturality.Cut.exists_liftsClass_of_degree_eq_zero`: classes descend;
* `FurtherProofs.FloerNaturality.Cut.LiftsClass.winding_eq`: windings before and after surgery;
* `FurtherProofs.FloerNaturality.exists_dualClass`: the class that counts crossings with a circle.
-/

noncomputable section

open Set Filter Topology Canon Bruschlinsky
open scoped Manifold ContDiff unitInterval

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- A map to the circle with a logarithm on a closed set can be changed by a map with a logarithm so
that it is one there. -/
private theorem exists_eq_one {X Z : Type*} [TopologicalSpace X] [NormalSpace X]
    [TopologicalSpace Z] {e : Z → X} (he : IsClosedEmbedding e) (u : C(X, Circle)) {f : C(Z, ℝ)}
    (hf : ∀ z, u (e z) = Circle.exp (f z)) :
    ∃ v : C(X, Circle), cls v = cls u ∧ ∀ z, v (e z) = 1 := by
  obtain ⟨g, hg⟩ := f.exists_extension' he
  refine ⟨u / ⟨fun x => Circle.exp (g x), by fun_prop⟩, ?_, fun z => ?_⟩
  · rw [cls_div, sub_eq_self, cls_eq_zero_iff]
    exact ⟨g, fun x => rfl⟩
  · rw [ContinuousMap.div_apply, hf, ← congrFun hg z]
    exact div_self' _

/-- A map to the circle with a logarithm on a closed set can be changed by a map with a logarithm so
that it is one near this set. -/
theorem exists_eventually_eq_one {X Z : Type*} [TopologicalSpace X] [NormalSpace X]
    [TopologicalSpace Z] {e : Z → X} (he : IsClosedEmbedding e) (u : C(X, Circle)) {f : C(Z, ℝ)}
    (hf : ∀ z, u (e z) = Circle.exp (f z)) :
    ∃ v : C(X, Circle), cls v = cls u ∧ ∀ z, ∀ᶠ x in 𝓝 (e z), v x = 1 := by
  obtain ⟨v, hv, hv1⟩ := exists_eq_one he u hf
  have hne : (1 : Circle) ≠ -1 := fun h => by
    have := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at this
  obtain ⟨V, hV, heV, hVO⟩ := normal_exists_closure_subset he.isClosed_range
    (isOpen_compl_singleton.preimage v.continuous : IsOpen (v ⁻¹' {-1}ᶜ)) (by
      rintro _ ⟨z, rfl⟩
      rw [mem_preimage, hv1]
      exact hne)
  obtain ⟨θ, hθ⟩ := Circle.exists_continuous_lift_of_forall_ne
    (v.comp ⟨((↑) : closure V → X), continuous_subtype_val⟩) (-1) fun x => hVO x.2
  obtain ⟨w, hw, hw1⟩ := exists_eq_one isClosed_closure.isClosedEmbedding_subtypeVal v
    (f := θ + ContinuousMap.const _ Real.pi) fun x => by
      rw [ContinuousMap.add_apply, ContinuousMap.const_apply, add_comm, Circle.exp_add,
        (Circle.exp_eq_neg_one_iff (t := Real.pi)).2 ⟨0, by simp⟩]
      exact hθ x
  exact ⟨w, hw.trans hv, fun z => mem_of_superset (hV.mem_nhds (heV ⟨z, rfl⟩))
    fun x hx => hw1 ⟨x, subset_closure hx⟩⟩

/-- A map to the circle can be changed by a map with a logarithm so that it is one near finitely
many points. -/
theorem exists_eventually_eq_one_of_finite {X : Type*} [TopologicalSpace X] [NormalSpace X]
    [T1Space X] (u : C(X, Circle)) {S : Set X} (hS : S.Finite) :
    ∃ v : C(X, Circle), cls v = cls u ∧ ∀ z ∈ S, ∀ᶠ x in 𝓝 z, v x = 1 := by
  have := hS.to_subtype
  obtain ⟨v, hv, hv1⟩ := exists_eventually_eq_one hS.isClosed.isClosedEmbedding_subtypeVal u
    (f := ⟨fun z => Complex.arg (u z), continuous_of_discreteTopology⟩)
    fun z => (Circle.exp_arg (u z)).symm
  exact ⟨v, hv, fun z hz => hv1 ⟨z, hz⟩⟩

variable {F : BasedSurface} (K : Cut F)

namespace Cut

/-- A map to the circle that is one near the centres of the caps is a map of the old surface. -/
theorem exists_comp_toFun {u : C(K.base, Circle)}
    (hu : ∀ z ∈ K.cap.centres, ∀ᶠ y in 𝓝 z, u y = 1) : ∃ u' : C(F, Circle),
      (∀ x ∈ K.curve.range, u' x = 1) ∧ ∀ x ∉ K.curve.range, u' x = u (K.cap.toFun x) := by
  classical
  let u' : F → Circle := fun x => if x ∈ K.curve.range then 1 else u (K.cap.toFun x)
  have h1 : ∀ x ∈ K.curve.range, u' x = 1 := fun x hx => if_pos hx
  have h2 : ∀ x ∉ K.curve.range, u' x = u (K.cap.toFun x) := fun x hx => if_neg hx
  refine ⟨⟨u', continuous_iff_continuousAt.2 fun x => ?_⟩, h1, h2⟩
  by_cases hx : x ∈ K.curve.range
  · refine continuousAt_const.congr (f := fun _ => (1 : Circle)) ?_
    filter_upwards [eventually_toFun_mem hu hx] with y hy
    by_cases hy' : y ∈ K.curve.range
    · exact (h1 y hy').symm
    · exact ((h2 y hy').trans (hy hy')).symm
  · refine ContinuousAt.congr (f := u ∘ K.cap.toFun) (u.continuous.continuousAt.comp
      (SimpleClosedCurve.CutAndCap.contMDiffAt_toFun hx).continuousAt) ?_
    filter_upwards [K.curve.isCompact_range.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact (h2 y hy).symm

/-- A map to the circle that is one near the circle of the cut is a map of the capped surface. -/
theorem exists_comp_invFun {u' : C(F, Circle)}
    (hu' : ∀ x ∈ K.curve.range, ∀ᶠ y in 𝓝 x, u' y = 1) :
    ∃ u : C(K.base, Circle), ∀ x ∉ K.curve.range, u' x = u (K.cap.toFun x) := by
  classical
  let u : K.base → Circle := fun y => if y ∈ K.cap.centres then 1 else u' (K.cap.invFun y)
  have h1 : ∀ y ∈ K.cap.centres, u y = 1 := fun y hy => if_pos hy
  have h2 : ∀ y ∉ K.cap.centres, u y = u' (K.cap.invFun y) := fun y hy => if_neg hy
  refine ⟨⟨u, continuous_iff_continuousAt.2 fun y => ?_⟩, fun x hx =>
    ((h2 _ (K.cap.mapsTo_toFun hx)).trans (congrArg u' (K.cap.leftInvOn hx))).symm⟩
  by_cases hy : y ∈ K.cap.centres
  · have hU : K.curve.range ⊆ interior {x | u' x = 1} := fun x hx =>
      mem_interior_iff_mem_nhds.2 (hu' x hx)
    have hC : IsClosed (K.cap.toFun '' (interior {x | u' x = 1})ᶜ) :=
      (isOpen_interior.isClosed_compl.isCompact.image_of_continuousOn
        (K.cap.contMDiffOn_toFun.continuousOn.mono (compl_subset_compl.2 hU))).isClosed
    refine continuousAt_const.congr (f := fun _ => (1 : Circle)) ?_
    filter_upwards [hC.isOpen_compl.mem_nhds (by
      rintro ⟨x, hx, rfl⟩
      exact K.cap.mapsTo_toFun (fun h => hx (hU h)) hy)] with z hz
    by_cases hz' : z ∈ K.cap.centres
    · exact (h1 z hz').symm
    · rw [h2 z hz']
      by_contra h
      exact hz ⟨_, fun h' => h (interior_subset h').symm, K.cap.rightInvOn hz'⟩
  · refine ContinuousAt.congr (f := u' ∘ K.cap.invFun) (u'.continuous.continuousAt.comp
      (SimpleClosedCurve.CutAndCap.contMDiffAt_invFun hy).continuousAt) ?_
    filter_upwards [K.cap.isOpen_compl_centres.mem_nhds hy] with z hz
    exact (h2 z hz).symm

/-- **Classes lift**: off the circle every class of the capped surface is one of the old surface. -/
theorem exists_liftsClass (κ : H1 K.base) : ∃ κ' : H1 F, K.LiftsClass κ κ' := by
  obtain ⟨u, rfl⟩ := cls_surjective κ
  obtain ⟨v, hv, hv1⟩ := exists_eventually_eq_one_of_finite u K.cap.finite_centres
  obtain ⟨v', -, hv'⟩ := K.exists_comp_toFun hv1
  exact ⟨_, v, v', hv, rfl, hv'⟩

variable {K}

/-- **Classes descend**: a class that does not wind along the circle is one of the capped surface
off the circle. -/
theorem exists_liftsClass_of_degree_eq_zero {κ' : H1 F}
    (h : degree (FloerAnalysis.BDC.curveMap K.curve) κ' = 0) : ∃ κ, K.LiftsClass κ κ' := by
  obtain ⟨u', rfl⟩ := cls_surjective κ'
  obtain ⟨φ, hφ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero h
  have he : IsClosedEmbedding (FloerAnalysis.BDC.curveMap K.curve) := by
    refine (ContinuousMap.continuous _).isClosedEmbedding fun z w hzw => ?_
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    rw [FloerAnalysis.BDC.curveMap_exp, FloerAnalysis.BDC.curveMap_exp] at hzw
    obtain ⟨m, hm⟩ := K.curve.injective_mod _ _ hzw
    refine (Circle.exp_eq_exp.2 ⟨m, ?_⟩).symm
    field_simp at hm
    linarith
  obtain ⟨v', hv', hv1⟩ := exists_eventually_eq_one he u' hφ
  obtain ⟨v, hv⟩ := K.exists_comp_invFun (u' := v') (by
    rintro _ ⟨t, rfl⟩
    have h := hv1 (Circle.exp (2 * Real.pi * t))
    rwa [FloerAnalysis.BDC.curveMap_exp, mul_div_cancel_left₀ _ Real.two_pi_pos.ne'] at h)
  exact ⟨_, v, v', rfl, hv', hv⟩

/-- The windings along a loop off the circle are the same before and after surgery. -/
theorem LiftsClass.winding_eq {κ : H1 K.base} {κ' : H1 F} (h : K.LiftsClass κ κ')
    {p : Path F.point F.point} {q : Path K.base.point K.base.point}
    (hp : ∀ t, p t ∉ K.curve.range) (hq : ∀ t, q t = K.cap.toFun (p t)) :
    F.winding (FundamentalGroup.fromPath (.mk p)) κ' =
      K.base.winding (FundamentalGroup.fromPath (.mk q)) κ := by
  obtain ⟨u, u', rfl, rfl, hu⟩ := h
  have hI : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨Γ, hΓ⟩ := isNull_of_contractibleSpace (u.comp (q : C(I, K.base)))
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = K.base.winding (FundamentalGroup.fromPath (.mk q)) (cls u) :=
    ⟨_, rfl⟩
  rw [← hk]
  exact (winding_eq_iff p u' Γ (fun t => by rw [hu _ (hp t), ← hq]; exact (hΓ t).symm) k).2
    ((winding_eq_iff q u Γ (fun t => (hΓ t).symm) k).1 hk.symm)

end Cut

/-- **The dual class of a circle**: it does not wind along loops off the circle, and winds once
along closed curves that cross the circle once. -/
theorem exists_dualClass (γ : SimpleClosedCurve (𝓡 2) F) : ∃ δ : H1 F,
    (∀ p : Path F.point F.point, (∀ t, p t ∉ γ.range) →
      F.winding (FundamentalGroup.fromPath (.mk p)) δ = 0) ∧
    ∀ d : SimpleClosedCurve (𝓡 2) F, γ.IsTransverse d → (∃ x, γ.range ∩ d.range = {x}) →
      (degree (FloerAnalysis.BDC.curveMap d) δ).natAbs = 1 := by
  obtain ⟨c⟩ := γ.nonempty_cutAndCap
  have hb := c.isAnnularBand_band
  have hγ : (hb.parallel 0).range = γ.range := congrArg Set.range (funext c.band_core)
  let u : C(F, Circle) := ⟨IsAnnularBand.dualMap c.band,
    continuous_induced_rng.2 hb.contMDiff_dualMap.continuous⟩
  refine ⟨cls u, fun p hp => ?_, fun d hd ⟨x, hx⟩ =>
    FloerAnalysis.BDC.natAbs_degree_dualMap_curveMap hb d (hd.of_range_eq hγ rfl)
      ((congrArg (· ∩ d.range) hγ).trans hx) u fun _ => rfl⟩
  obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_circleMap p
  rw [winding_eq_degree hℓ]
  refine Circle.degree_eq_zero_of_ne_neg_one fun z hz => ?_
  obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
  rw [show (-1 : Circle) = Circle.exp Real.pi from
    (Circle.exp_eq_neg_one_iff.2 ⟨0, by simp⟩).symm] at hz
  exact hp t (hγ ▸ hℓ t ▸ hb.dualMap_eq_exp_pi_iff.1 hz)

/-- A circle that does not separate the surface has a dual circle. -/
theorem Cut.nonempty_dual : Nonempty K.Dual := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  obtain ⟨d, hd, ht, h1⟩ := exists_dual F.surface.orientation (U := {F.point}ᶜ)
    isOpen_compl_singleton (a := K.curve)
    (fun x hx h => K.notMem (mem_singleton_iff.1 h ▸ hx)) (by
      have h := isPreconnected_diff_singleton hrank K.curve.isCompact_range.isClosed.isOpen_compl
        K.isConnected.isPreconnected F.point
      rwa [sdiff_eq, inter_comm, ← sdiff_eq] at h)
  exact ⟨⟨d, fun h => hd h rfl, ht, ncard_eq_one.1 h1⟩⟩

end FurtherProofs.FloerNaturality

end
