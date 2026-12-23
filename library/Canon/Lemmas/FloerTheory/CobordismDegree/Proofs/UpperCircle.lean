/-
The values of closed one-cochains of the exterior of framed circles on an upper circle.
-/
import Canon.Lemmas.AlgebraicTopology.WindingClass
import Canon.Lemmas.FloerTheory.CobordismDegree.FramedExterior
import Canon.Lemmas.FloerTheory.CobordismDegree.SurfaceMeridian
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.SurfaceSplitting
import Canon.Lemmas.FloerLinks.Greene.Recognition.SurfaceTube
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Proofs.CircleExtension

/-!
# Upper circles in the exterior of framed circles

Let framed circles lie in the upper body of a Heegaard diagram.  The map of the surface to the
circle which is dual to an upper circle extends over the upper body and, as one, over the lower
body without the upper circle.  By reciprocity a closed one-cochain of the exterior takes on the
upper circle the sum of its values on the meridians times the degrees of the map on the cores.

## Main results

* `FloerTheory.CobordismDegree.exists_tube`: a tube of an upper circle.
* `FloerTheory.CobordismDegree.exists_upper_eq_sum`: the value on the upper circle.
-/

open Set Metric Filter Topology Function HeegaardFloer AlgebraicTopology SingularCochain
open SingularSimplex FundamentalGroup Bruschlinsky FloerAnalysis FloerTheory.AbsoluteGrading
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FloerTheory.CobordismDegree

/-- The value of the winding cochain on a closed curve of the circle is the degree. -/
theorem circleCochain_circleLoop (f : C(Circle, Circle)) :
    circleCochain ℚ 1 (ofPath (circleLoop f)) = Circle.degree f := by
  rw [circleCochain_ofPath, ← zsmul_one]
  exact congrArg (· • (1 : ℚ)) (congrArg Multiplicative.toAdd
    (Circle.fundamentalGroupEquiv_circleClass f))

variable {M : BordismB.ClosedOrientedManifold 3}

/-- The core of a framed circle in a set that contains the framed circle. -/
def framedCore {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {S : Manifold.FramedSphere.Embedding o 1 2} {H : Set M}
    (h : range S.toFun ⊆ H) : C(Circle, ↥H) :=
  ⟨fun u => ⟨framedTube S (u, 0), h ⟨_, rfl⟩⟩, by fun_prop⟩

/-- An upper circle of a diagram has in every neighbourhood a positively oriented tube which reads
the bodies as half planes. -/
theorem exists_tube (D : AnalyticDiagram M.orientation) (i : Fin (D.genus + 1 - 1))
    {V : Set M.carrier} (hV : IsOpen V) (hi : ∀ u, D.inclusion (D.upper i u) ∈ V) :
    ∃ (K : Knot.Link (𝓡 3) M.carrier 1) (U : Knot.Tube K),
      (∀ t, D.inclusion (D.upper i (Circle.exp t)) = K 0 t) ∧
      FloerLinks.Greene.IsSurfaceTube D.lowerBody D.upperBody U ∧
      U.PreservesOrientation M.orientation ∧ ∀ p, U 0 p ∈ V := by
  have hC := D.isDiagram.complexStructure
  have hs := Grid.isSmoothHeegaardSplitting_of_isEmbedding hC.isHeegaardSplitting hC.contMDiff
    hC.isEmbedding hC.injective_mfderiv hC.range_eq
  have hb := (D.isDiagram.upper_isSmoothEmbedding i).comp_circleExp (by simp)
  let K : Knot.Link (𝓡 3) M.carrier 1 := ⟨fun _ => _, fun _ => hb.1, fun _ => hb.2.1,
    fun _ => hb.2.2.1, fun i j s t h => ⟨Subsingleton.elim i j, hb.2.2.2 s t h⟩⟩
  have hmem : ∀ t, K 0 t ∈ D.lowerBody ∩ D.upperBody := fun t => hC.range_eq ▸ mem_range_self _
  obtain ⟨U, h1, h2, h3⟩ := FloerLinks.Greene.exists_isSurfaceTube hs K (fun t => (hmem t).1)
    (fun t => (hmem t).2) hV fun t => hi _
  exact ⟨K, U, fun t => rfl, h1, h2, h3⟩

/-- **The value on an upper circle.**  For framed circles in the interior of the upper body some map
of the upper body to the circle restricts to a dual map of the upper circle, and each closed
one-cochain of the exterior takes on the upper circle the sum of its values on the meridians times
the degrees of the map on the cores. -/
theorem exists_upper_eq_sum (D : AnalyticDiagram M.orientation) (i : Fin (D.genus + 1 - 1))
    {n : ℕ}
    {S : Fin n → Manifold.FramedSphere.Embedding M.orientation 1 2}
    (hS : Pairwise fun a b => Disjoint (range (S a).toFun) (range (S b).toFun))
    (hU : ∀ a, range (S a).toFun ⊆ D.upperBody)
    (hL : ∀ a, Disjoint (range (S a).toFun) D.lowerBody) :
    ∃ (w : C(D.Surface, Circle)) (Φ : C(D.upperBody, Circle)), IsDualClass (D.upper i) (cls w) ∧
      (∀ (x : D.Surface) (y : D.upperBody), (y : M.carrier) = D.inclusion x → Φ y = w x) ∧
      ∀ (g : oneCocycles ↥(linkExterior S) ℚ) (κ : C(Circle, ↥(linkExterior S))),
        (∀ u, (κ u : M.carrier) = D.inclusion (D.upper i u)) → g.1 (ofPath (circleLoop κ)) =
          ∑ a, Circle.degree (Φ.comp (framedCore (hU a))) *
            g.1 (ofPath (circleLoop (framedMeridian hS a))) := by
  have hC := D.isDiagram.complexStructure
  have hmem : ∀ x, D.inclusion x ∈ D.lowerBody ∩ D.upperBody := fun x =>
    hC.range_eq ▸ mem_range_self x
  -- the tube of the circle
  obtain ⟨K, U, hK, hUs, hUo, hUV⟩ := exists_tube D i (V := (⋃ a, range (S a).toFun)ᶜ)
    (isClosed_iUnion_of_finite fun a =>
      (isCompact_range (continuous_framedSphere (S a))).isClosed).isOpen_compl
    fun u hu => by
      obtain ⟨a, ha⟩ := mem_iUnion.1 hu
      exact disjoint_left.1 (hL a) ha (hmem _).1
  have hcore : ∀ u, D.inclusion (D.upper i u) = knotTube U (u, 0) := fun u => by
    show _ = U 0 (Complex.arg (u : ℂ), 0)
    rw [U.core, ← hK, Circle.exp_arg]
  have hemb : Topology.IsOpenEmbedding (knotTube U) := U.isOpenEmbedding_apply_arg
  -- the dual map
  let Z : Set D.Surface := {x | D.inclusion x ∉ knotTube U '' (univ ×ˢ ball 0 1)}
  have hZ : IsClosed Z := ((hemb.isOpenMap _ (isOpen_univ.prod isOpen_ball)).preimage
    hC.isEmbedding.continuous).isClosed_compl
  obtain ⟨hSt, -, hB, -⟩ := FloerTheory.GradingAgreement.isAttachingFamily_diagram D
  have := hSt.compactSpace
  obtain ⟨w, hw, hwZ, hwd, hwx⟩ := exists_dualMap (hB.1 i) hZ
    (disjoint_left.2 fun x ⟨u, hu⟩ hx => hx (by
      rw [← hu, hcore]
      exact ⟨_, ⟨mem_univ _, mem_ball_self one_pos⟩, rfl⟩))
  have hdeg : ∀ j, Circle.degree (w.comp (circleMap (hB.1 j))) = 0 := fun j => by
    rw [← degree_cls]
    rcases eq_or_ne i j with rfl | hij
    · exact hwd.degree_self (hB.1 i)
    · have hdis : Disjoint (range (D.upper i)) (range (D.upper j)) := hB.2.1 hij
      rw [hwd _ (hB.1 j) fun s t h => (disjoint_left.1 hdis ⟨s, rfl⟩ ⟨t, h.symm⟩).elim,
        algebraicIntersection_eq_zero_of_disjoint hdis]
  obtain ⟨Φ, hΦ⟩ := FurtherProofs.ContactClass.DualCore.exists_extension D w
    (b := fun j => circleMap (hB.1 j)) (fun _ => rfl) hdeg
  refine ⟨w, Φ, hwd, hΦ, fun g κ hκ => ?_⟩
  -- the map off the tube
  let W : Set M.carrier := (knotTube U '' (univ ×ˢ closedBall 0 1))ᶜ
  classical
  let F : M.carrier → Circle := fun x => if h : x ∈ D.upperBody then Φ ⟨x, h⟩ else 1
  have hF1 : ∀ x ∈ W, x ∈ D.lowerBody → F x = 1 := fun x hx hxL => by
    by_cases h : x ∈ D.upperBody
    · obtain ⟨p, rfl⟩ := hC.range_eq.symm.subset ⟨hxL, h⟩
      refine (dif_pos h).trans ((hΦ p _ rfl).trans (hwZ p fun hp => hx ?_))
      exact image_mono (prod_mono_right ball_subset_closedBall) hp
    · exact dif_neg h
  have hF : Continuous fun x : W => F x := by
    have h1 : ContinuousOn (fun x : W => F x) {x | (x : M.carrier) ∈ D.upperBody} := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (Φ.continuous.comp (f := fun x : {x : W | (x : M.carrier) ∈ D.upperBody} =>
        (⟨x, x.2⟩ : D.upperBody)) (by fun_prop)).congr fun x =>
          (dif_pos x.2 : F x = Φ ⟨x, x.2⟩).symm
    have h2 : ContinuousOn (fun x : W => F x) {x | (x : M.carrier) ∈ D.lowerBody} :=
      continuousOn_const.congr fun x hx => hF1 x x.2 hx
    have h3 := h1.union_of_isClosed h2
      (hC.isHeegaardSplitting.isClosed_snd.preimage continuous_subtype_val)
      (hC.isHeegaardSplitting.isClosed_fst.preimage continuous_subtype_val)
    refine continuousOn_univ.1 (h3.mono fun x _ => ?_)
    exact (hC.isHeegaardSplitting.union_eq_univ.symm.subset (mem_univ (x : M.carrier))).symm
  let Θ : C(W, Circle) := ⟨_, hF⟩
  obtain ⟨θ, hθ, hθΘ⟩ := exists_cochain_extension (W := W) ⟨singularCochainMap ℚ ℚ 1 Θ
    (circleCochain ℚ 1), mem_oneCocycles_of_mem_cocyclesOn
      (singularCochainMap_mem_cocyclesOn Θ (W := univ) (by
        rw [cocyclesOn_univ, singularCocycles_one_eq, mem_oneCocyclesSubmodule]
        exact circleCochain_mem_oneCocycles ℚ 1))⟩
  have hval : ∀ γ : C(Circle, W), θ (ofPath (circleLoop (((ContinuousMap.id M.carrier).restrict
      W).comp γ))) = Circle.degree (Θ.comp γ) := fun γ =>
    (singularCochainMap_circleLoop _ θ γ).symm.trans ((congrFun hθΘ _).trans
      ((singularCochainMap_circleLoop Θ _ γ).trans (circleCochain_circleLoop _)))
  -- the values on the cores and on the meridian of the tube
  have hcores : ∀ a, θ (ofPath (circleLoop ((framedTube (S a)).comp tubeCore))) =
      Circle.degree (Φ.comp (framedCore (hU a))) := fun a => by
    have h : ∀ u, framedTube (S a) (u, 0) ∈ W := by
      rintro u ⟨q, -, hq⟩
      exact hUV _ (mem_iUnion.2 ⟨a, _, hq.symm⟩)
    rw [show (framedTube (S a)).comp tubeCore = ((ContinuousMap.id M.carrier).restrict W).comp
      ⟨fun u => ⟨framedTube (S a) (u, 0), h u⟩, by fun_prop⟩ from rfl, hval]
    exact congrArg (fun f => (Circle.degree f : ℚ)) (ContinuousMap.ext fun u =>
      dif_pos (framedCore (hU a) u).2)
  have hmer : θ (ofPath (circleLoop ((knotTube U).comp (tubeMeridian 2)))) = -1 := by
    have hW : ∀ u, knotTube U (tubeMeridian 2 u) ∈ W := by
      rintro u ⟨q, hq, hqu⟩
      have h1 : ‖((2 : ℝ) : ℂ) * (u : ℂ)‖ ≤ 1 :=
        mem_closedBall_zero_iff.1 (hemb.injective hqu ▸ hq.2 : (tubeMeridian 2 u).2 ∈ _)
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real] at h1
      norm_num at h1
    rw [show (knotTube U).comp (tubeMeridian 2) = ((ContinuousMap.id M.carrier).restrict W).comp
      ⟨fun u => ⟨knotTube U (tubeMeridian 2 u), hW u⟩, by fun_prop⟩ from rfl, hval]
    obtain ⟨x, hx, hxι, hxpos⟩ := exists_transverseLine hC hUs hUo hK
    have h1 : ∀ z : ℂ, knotTube U (1, z) = U 0 (0, z) := fun z => by
      show U 0 (Complex.arg ((1 : Circle) : ℂ), z) = _
      rw [Circle.coe_one, Complex.arg_one]
    have hxZ : ∀ s : ℝ, 1 ≤ |s| → w (x s) = 1 := fun s hs => hwZ _ fun ⟨q, hq, hqx⟩ => by
      rw [hxι, ← h1] at hqx
      have h2 := mem_ball_zero_iff.1 hq.2
      rw [show q.2 = (s : ℂ) from congrArg Prod.snd (hemb.injective hqx)] at h2
      rw [Complex.norm_real, Real.norm_eq_abs] at h2
      exact h2.not_ge hs
    have hx0 : D.upper i 1 = x 0 := hC.isEmbedding.injective (by
      rw [hcore, hxι, h1, Complex.ofReal_zero])
    -- the correction on the lower half of the meridian
    have hc : Continuous fun u : Circle =>
        if 0 ≤ (u : ℂ).im then 1 else (w (x (2 * (u : ℂ).re)))⁻¹ := by
      refine continuous_const.if_le (w.continuous.comp (hx.continuous.comp
        (by fun_prop))).inv continuous_const (by fun_prop) fun u hu => ?_
      rw [hxZ, inv_one]
      rw [abs_mul, Complex.abs_re_eq_norm.2 hu.symm, Circle.norm_coe]
      norm_num
    let c : C(Circle, Circle) := ⟨_, hc⟩
    have hc1 : Circle.degree c = -1 := by
      refine degree_eq_neg_one (f := fun s => w (x s)) (fun s => (hw _).trans ⟨?_, ?_⟩) ?_
        (fun u hu => if_pos hu) fun u hu => if_neg hu.not_ge
      · rintro ⟨u, hu⟩
        have h2 := congrArg D.inclusion hu
        rw [hcore, hxι, ← h1] at h2
        exact Complex.ofReal_eq_zero.1 (congrArg Prod.snd (hemb.injective h2)).symm
      · rintro rfl
        exact ⟨1, hx0⟩
      · have hs : ∀ s : ℝ, (Circle.exp s : ℂ).im = Real.sin s := fun s => by
          rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
        have h2 := hwx ⟨fun u => x (u : ℂ).im, hx.continuous.comp (by fun_prop)⟩ (by
          simp only [ContinuousMap.coe_mk, hs]
          exact (hx.comp Real.contDiff_sin.contMDiff).of_le (by simp)) (by simpa using hx0) hxpos
        simpa only [ContinuousMap.coe_mk, hs] using h2
    let H : C({z : ℂ | 0 ≤ z.im}, D.upperBody) := ⟨fun z => ⟨U 0 (0, 2 * (z : ℂ)),
      (hUs _ _).2.2 (by simpa using (show 0 ≤ (z : ℂ).im from z.2))⟩,
      ((U.contMDiff 0).continuous.comp (by fun_prop)).subtype_mk _⟩
    let j : C(Circle, {z : ℂ | 0 ≤ z.im}) := ⟨fun u => ⟨(u : ℂ).re + (max (u : ℂ).im 0 : ℝ) *
      Complex.I, by simp⟩, by fun_prop⟩
    have hprod : Θ.comp ⟨fun u => ⟨knotTube U (tubeMeridian 2 u), hW u⟩, by fun_prop⟩ =
        (Φ.comp (H.comp j)) * c := by
      have hmer : ∀ u : Circle, knotTube U (tubeMeridian 2 u) = U 0 (0, 2 * (u : ℂ)) := fun u =>
        (h1 _).trans (by rw [Complex.ofReal_ofNat])
      refine ContinuousMap.ext fun u => ?_
      rcases le_or_gt 0 (u : ℂ).im with hu | hu
      · have h2 : (H (j u) : M.carrier) = knotTube U (tubeMeridian 2 u) := by
          refine Eq.trans (congrArg (fun z => U 0 (0, 2 * z)) ?_) (hmer u).symm
          show ((u : ℂ).re : ℂ) + ((max (u : ℂ).im 0 : ℝ) : ℂ) * Complex.I = u
          rw [max_eq_left hu, Complex.re_add_im]
        refine ((dif_pos (h2.subst (motive := (· ∈ D.upperBody)) (H (j u)).2)).trans
          (congrArg Φ (Subtype.ext h2.symm))).trans ?_
        exact ((congrArg (Φ (H (j u)) * ·) (if_pos hu)).trans (mul_one _)).symm
      · have h2 : (H (j u) : M.carrier) = D.inclusion (x (2 * (u : ℂ).re)) := by
          rw [hxι]
          refine congrArg (fun z => U 0 (0, z)) ?_
          show 2 * (((u : ℂ).re : ℂ) + ((max (u : ℂ).im 0 : ℝ) : ℂ) * Complex.I) = _
          rw [max_eq_right hu.le]
          push_cast
          ring
        refine (hF1 _ (hW u) ?_).trans ?_
        · refine (hmer u).symm.subst (motive := (· ∈ D.lowerBody)) ((hUs _ _).1.2 ?_)
          rw [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
          linarith
        · exact ((congrArg₂ (· * ·) (hΦ _ _ h2) (if_neg hu.not_ge)).trans (mul_inv_cancel _)).symm
    have : ContractibleSpace {z : ℂ | 0 ≤ z.im} :=
      (convex_halfSpace_im_ge 0).contractibleSpace ⟨0, by simp⟩
    rw [hprod, Circle.degree_mul, hc1, ← ContinuousMap.comp_assoc, ← degree_cls,
      eq_zero_of_contractibleSpace (cls (Φ.comp H)), map_zero]
    norm_num
  have h := sum_core_mul_framedMeridian hS hUo (fun a => disjoint_left.2 fun x hx hxU => by
    obtain ⟨p, rfl⟩ := hxU
    exact hUV p (mem_iUnion.2 ⟨a, hx⟩)) g hθ (κ := κ) fun u => (hκ u).trans (hcore u)
  rw [hmer, mul_neg_one, neg_neg] at h
  rw [← h]
  exact Finset.sum_congr rfl fun a _ => by rw [hcores]

end FloerTheory.CobordismDegree

end
