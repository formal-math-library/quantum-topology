/-
The ball of the Hopf link in the data of `J♯`.
-/
import Canon.Lemmas.GaugeAnalysis.EmptyWebFlat.Sphere
import Canon.Lemmas.GaugeAnalysis.Marking.CodimTwo
import Canon.Lemmas.GaugeAnalysis.WebAtlas.HopfWeb
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TorusChart
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Connected
import Canon.Lemmas.FurtherProofs.TightWeb.Cone
import Canon.Lemmas.FurtherProofs.TightWeb.ConeChart
import Canon.Lemmas.FurtherProofs.WebHomology.HopfBall

/-!
# The Hopf link at infinity

The ball at infinity in the data of `J♯` is the unit ball of a chart of the 3-sphere.  A web in
space and the Hopf link in this ball are a web in the 3-sphere.  Round one circle of the link the
ball contains a solid torus, in which the arc of the marking is a half line.

## Main results

* `FurtherProofs.WebHomology.exists_isHopfBall`: the chart.
* `FurtherProofs.WebHomology.isWeb_sharpSet`: the web.
* `FurtherProofs.WebHomology.isSlight_hopfArc`,
  `FurtherProofs.WebHomology.isCodimTwoAt_hopfArc`: the arc has codimension two.
* `FurtherProofs.WebHomology.exists_isTorusChart`: the solid torus.
-/

open scoped Manifold ContDiff Topology
open Set Metric
open InstantonWeb hiding Space
open InstantonWeb.SphereModel GaugeAnalysis.WebAtlas

noncomputable section

namespace FurtherProofs.WebHomology

open TightWeb
open GaugeAnalysis.EmptyWebFlat
open Orbifold (IsSlight)
open Orbifold.Official (IsTorusChart)

variable {K : Web} {r : ℝ}

/-- The coordinates at infinity, divided by a number. -/
private def infinityChart (hr : 0 < r) : OpenPartialHomeomorph ThreeSphere Space where
  toFun p := r⁻¹ • coords (standardSigns false) p
  invFun x := fromInfinity (r • x)
  source := Subtype.val ⁻¹' half (standardSigns false)
  target := univ
  map_source' _ _ := mem_univ _
  map_target' x _ := signedPoint_false ▸ signedPoint_mem_half _ (r • x)
  left_inv' p hp := by rw [smul_inv_smul₀ hr.ne', ← signedPoint_false, signedPoint_coords _ hp]
  right_inv' x _ := by rw [← signedPoint_false, coords_signedPoint, inv_smul_smul₀ hr.ne']
  open_source := (isOpen_half _).preimage continuous_subtype_val
  open_target := isOpen_univ
  continuousOn_toFun := (continuous_const_smul r⁻¹).comp_continuousOn
    ((contDiffOn_coords _).continuousOn.comp continuous_subtype_val.continuousOn fun _ hp => hp)
  continuousOn_invFun :=
    (continuous_fromInfinity.comp (continuous_const_smul r)).continuousOn

/-- The coordinates at infinity are smooth. -/
private theorem contMDiff_fromInfinity : ContMDiff (𝓡 3) (𝓡 3) ∞ fromInfinity :=
  signedPoint_false ▸ contMDiff_signedPoint _

/-- The coordinates at infinity preserve the orientation. -/
private theorem preserves_fromInfinity :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) fromInfinity := by
  intro x
  rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 3
    (contMDiff_fromInfinity.mdifferentiable (by simp) x), Module.Basis.det_apply,
    ← Matrix.det_transpose]
  exact signedPoint_false ▸ det_frame_standard_pos false x

/-- So does the multiplication by a positive number. -/
private theorem preserves_smul (hr : 0 < r) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      fun x : Space => r • x :=
  Manifold.Orientation.euclidean_preserves_of_det_pos
    (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne') : Space ≃L[ℝ] Space) (by
      rw [show ((ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne') :
        Space ≃L[ℝ] Space).toLinearEquiv : Space →ₗ[ℝ] Space) = r • LinearMap.id from rfl,
        LinearMap.det_smul, LinearMap.det_id, mul_one]
      positivity)

/-- **The ball at infinity** is the unit ball of a chart. -/
theorem exists_isHopfBall (hr : IsBallRadius K r) : ∃ φ : OpenPartialHomeomorph ThreeSphere Space,
    IsHopfBall (Manifold.sphereOrientation 3) (toSphere '' K.carrier) φ ∧ φ.target = univ ∧
      (∀ x, φ.symm x = fromInfinity (r • x)) ∧
      sharpSet K r = toSphere '' K.carrier ∪ φ.symm '' hopfLink 1 ∧
      markedBall r = φ.symm '' ball 0 1 ∧ hopfArc r = φ.symm '' hopfSegment 1 := by
  have := fact_four
  have h0 := hr.1
  have h1 {B B' : Set Space} (h : ∀ x, x ∈ B ↔ r • x ∈ B') :
      fromInfinity '' B' = (infinityChart h0).symm '' B := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨r⁻¹ • x, (h _).2 (by rwa [smul_inv_smul₀ h0.ne']),
        congrArg fromInfinity (smul_inv_smul₀ h0.ne' x)⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨r • x, (h x).1 hx, rfl⟩
  refine ⟨infinityChart h0, ⟨?_, ?_, fun {x} _ => ?_, subset_univ _, ?_⟩, rfl, fun x => rfl,
    congrArg _ (h1 fun x => ?_), h1 fun x => ?_, h1 fun x => ?_⟩
  · exact (contDiff_const_smul r⁻¹).contMDiff.comp_contMDiffOn
      ((contDiffOn_coords _).contMDiffOn.comp contMDiff_coe_sphere.contMDiffOn fun _ hp => hp)
  · exact (contMDiff_fromInfinity.comp (contDiff_const_smul r).contMDiff).contMDiffOn
  · exact (preserves_fromInfinity (r • x)).comp (preserves_smul h0 x)
      (contMDiff_fromInfinity.mdifferentiable (by simp) _)
      ((contDiff_const_smul r).contMDiff.mdifferentiable (n := ∞) (by simp) x)
  · rw [← h1 (B' := closedBall 0 r) fun x => ?_]
    · exact hr.2.symm
    · rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg h0.le,
        mul_le_iff_le_one_right h0]
  · have e (a b : ℝ) : (r * a) ^ 2 + (r * b) ^ 2 = (r / 4) ^ 2 ↔ a ^ 2 + b ^ 2 = (1 / 4) ^ 2 := by
      rw [show (r * a) ^ 2 + (r * b) ^ 2 = r ^ 2 * (a ^ 2 + b ^ 2) by ring,
        show (r / 4) ^ 2 = r ^ 2 * (1 / 4) ^ 2 by ring, mul_right_inj' (by positivity)]
    have e1 : r * x 0 + r / 8 = r * (x 0 + 1 / 8) := by ring
    have e2 : r * x 0 - r / 8 = r * (x 0 - 1 / 8) := by ring
    simp [hopfLink, h0.ne', e1, e2, e]
  · rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg h0.le,
      mul_lt_iff_lt_one_right h0]
  · have e1 : -(3 * r / 8) = r * -(3 * 1 / 8) := by ring
    have e2 : -(r / 8) = r * -(1 / 8) := by ring
    simp only [hopfSegment, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, mul_eq_zero, h0.ne',
      false_or, e1, e2, mul_le_mul_iff_right₀ h0]

/-- **A Hopf link** in a ball off a web, together with the web. -/
theorem IsHopfBall.isWeb {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace Space N]
    [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {K V : Set N}
    {φ : OpenPartialHomeomorph N Space} (hφ : IsHopfBall o K φ) (hK : IsWeb K V) :
    IsWeb (K ∪ φ.symm '' hopfLink 1) V := by
  have hL : hopfLink 1 ⊆ closedBall (0 : Space) 1 := fun x hx =>
    mem_closedBall_zero_iff.2 ((norm_le_of_mem_hopfWeb one_pos hx).trans (by norm_num))
  have hc : IsClosed (φ.symm '' hopfLink 1) :=
    ((hopfWeb one_pos).isCompact_carrier.image_of_continuousOn
      (φ.continuousOn_symm.mono (hL.trans hφ.closedBall_subset))).isClosed
  have hd : Disjoint (φ.symm '' hopfLink 1) K := hφ.disjoint.mono_left (image_mono hL)
  refine ⟨hK.isClosed.union hc, hK.finite_vertices, fun x hx => ?_, fun v hv => ?_⟩
  · by_cases hx' : x ∈ K
    · obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := hK.exists_lineChart x ⟨hx', hx.2⟩
      exact ⟨ψ.restrOpen _ hc.isOpen_compl, ⟨h1, disjoint_right.1 hd hx'⟩, h2,
        h3.mono inter_subset_left, h4.mono inter_subset_left,
        fun y hy => (or_iff_left hy.2).trans (h5 y hy.1)⟩
    · obtain ⟨y, hy, rfl⟩ := hx.1.resolve_left hx'
      have hy' := hφ.closedBall_subset (hL hy)
      obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := (hopfWeb one_pos).smooth_edge y ⟨hy, notMem_empty y⟩
      refine ⟨(φ.trans ψ).restrOpen _ hK.isClosed.isOpen_compl, ⟨⟨φ.map_target hy', ?_⟩, hx'⟩, ?_,
        ?_, ?_, fun z hz => ?_⟩
      · exact (congrArg (· ∈ ψ.source) (φ.right_inv hy')).mpr h1
      · rwa [← φ.right_inv hy'] at h2
      · exact h3.contMDiffOn.comp (hφ.contMDiffOn.mono fun z hz => hz.1.1) fun z hz => hz.1.2
      · exact hφ.contMDiffOn_symm.comp (h4.contMDiffOn.mono fun z hz => hz.1.1) fun z hz => hz.1.2
      · refine (or_iff_right hz.2).trans (Iff.trans ⟨?_, fun h => ⟨_, h, φ.left_inv hz.1.1⟩⟩
          (h5 (φ z) hz.1.2))
        rintro ⟨w, hw, rfl⟩
        rwa [φ.right_inv (hφ.closedBall_subset (hL hw))]
  · obtain ⟨b, hb, rfl⟩ := hK.exists_coneChart v hv
    have h0 : b 0 ∈ K := hb.preimage_web.superset
      (show (0 : Space) ∈ tripod from ⟨rfl, 0, 0, le_rfl, by simp, by simp⟩)
    obtain ⟨b', hb', h1, h2⟩ := hb.exists_small (hc.isOpen_compl.mem_nhds (disjoint_right.1 hd h0))
    exact ⟨b', ⟨hb'.isOpenEmbedding, hb'.isLocalDiffeomorphOn, hb'.preimage_web ▸ ext fun x =>
      or_iff_left (h2 (mem_range_self x)), hb'.preimage_vertices⟩, h1⟩

/-- **A web and the Hopf link** at infinity are a web in the 3-sphere. -/
theorem isWeb_sharpSet (hr : IsBallRadius K r) : IsWeb (sharpSet K r) (toSphere '' K.vertices) := by
  have := fact_four
  obtain ⟨φ, hφ, -, -, h, -⟩ := exists_isHopfBall hr
  exact h ▸ hφ.isWeb (isWeb_image_toSphere K)

/-- The arc of the marking has codimension two. -/
theorem isSlight_hopfArc (r : ℝ) : IsSlight (𝓡 3) (hopfArc r) := by
  have := fact_four
  have h1 : hopfSegment r = (fun t : ℝ => (EuclideanSpace.single 0 t : Space)) ''
      Icc (-(3 * r / 8)) (-(r / 8)) := by
    ext x
    constructor
    · intro hx
      refine ⟨x 0, hx.2.2, ?_⟩
      ext k
      fin_cases k <;> simp [hx.1, hx.2.1]
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by simp, by simp, by simpa using ht⟩
  have h2 : Isometry fun t : ℝ => (EuclideanSpace.single 0 t : Space) :=
    .of_dist_eq fun s t => by simp
  have h3 : dimH (hopfSegment r) ≤ 1 := by
    rw [h1, h2.dimH_image]
    exact (dimH_mono (subset_univ _)).trans_eq Real.dimH_univ
  refine .of_forall ?_ (by simp) fun x hx => ⟨univ, Filter.univ_mem, univ, hopfSegment r,
    fromInfinity, isOpen_univ, subset_univ _, ?_, inter_subset_right, ?_⟩
  · exact ((h1 ▸ isCompact_Icc.image h2.continuous : IsCompact (hopfSegment r)).image
      continuous_fromInfinity).isClosed
  · exact (contMDiff_fromInfinity.of_le (by simp)).contMDiffOn
  · rw [finrank_euclideanSpace_fin]
    exact (add_le_add_left h3 2).trans (by norm_num)

/-- Off the link the arc is a submanifold of codimension two. -/
theorem isCodimTwoAt_hopfArc (hr : IsBallRadius K r) {p : ThreeSphere}
    (hp : p ∈ (hopfArc r ∩ markedBall r) \ sharpSet K r) :
    IsCodimTwoAt 3 (markedBall r \ sharpSet K r) (hopfArc r) p := by
  obtain ⟨φ, -, ht, -, hS, hb, ha⟩ := exists_isHopfBall hr
  have hs (y : Space) : y ∈ φ.symm.source := ht.ge (mem_univ y)
  have hV : markedBall r \ sharpSet K r ∈ 𝓝 p :=
    ((hb ▸ φ.symm.isOpen_image_of_subset_source isOpen_ball fun y _ => hs y).sdiff
      (isWeb_sharpSet hr).isClosed).mem_nhds ⟨hp.1.2, hp.2⟩
  obtain ⟨⟨hpa, -⟩, hpS⟩ := hp
  rw [ha] at hpa ⊢
  obtain ⟨x, hx, rfl⟩ := hpa
  have hl : x ∉ hopfLink 1 := fun h => hpS (hS ▸ .inr ⟨x, h, rfl⟩)
  have h1 : -(3 * 1 / 8) < x 0 := hx.2.2.1.lt_of_ne fun h =>
    hl (.inl ⟨hx.2.1, by rw [← h, hx.1]; norm_num⟩)
  have h2 : x 0 < -(1 / 8) := hx.2.2.2.lt_of_ne fun h =>
    hl (.inr ⟨hx.1, by rw [h, hx.2.1]; norm_num⟩)
  refine GaugeAnalysis.Marking.isCodimTwoAt_of_parametrisation φ.symm (hs x) (i := 1) (j := 2)
    (by decide) ?_ hV
  filter_upwards [(PiLp.continuous_apply 2 _ 0).continuousAt.eventually
    (Ioo_mem_nhds h1 h2)] with y hy
  rw [φ.symm.injOn.mem_image_iff (fun _ _ => hs _) (hs y), hx.1, hx.2.1]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hy.1.le, hy.2.le⟩⟩

/-! ### The solid torus -/

private theorem exp_arg {b : ℂ} (hb : b ≠ 0) : (Circle.exp b.arg : ℂ) = ‖b‖⁻¹ • b := by
  rw [eq_inv_smul_iff₀ (norm_ne_zero_iff.2 hb), Circle.coe_exp, Complex.real_smul,
    Complex.norm_mul_exp_arg_mul_I]

/-- Pairs of complex numbers up to positive factors: the direction of the second number, and the
first one in units of its size. -/
private def torusCoords (v : ℂ × ℂ) : Circle × ℂ := (Circle.exp v.2.arg, ‖v.2‖⁻¹ • v.1)

private theorem pair_ne_zero (q : Circle × ℂ) : (q.2, (q.1 : ℂ)) ≠ 0 := fun h =>
  q.1.coe_ne_zero (congrArg Prod.snd h)

private theorem torusCoords_rayPoint (hr : 0 < r) (q : Circle × ℂ) :
    torusCoords (linkPair r (rayPoint r (q.2, q.1))) = q := by
  have h0 := rayTime_pos hr (pair_ne_zero q)
  rw [linkPair_rayPoint hr (pair_ne_zero q)]
  set t := rayTime r (q.2, q.1)
  have h1 : ‖t • (q.1 : ℂ)‖ = t := by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg h0.le]
  refine Prod.ext (Circle.ext ?_) ?_
  · rw [torusCoords, Prod.smul_snd, exp_arg (smul_ne_zero h0.ne' q.1.coe_ne_zero), h1,
      inv_smul_smul₀ h0.ne']
  · rw [torusCoords, Prod.smul_fst, Prod.smul_snd, h1, inv_smul_smul₀ h0.ne']

/-- Pairs of positive numbers. -/
private theorem torusCoords_iff {v : ℂ × ℂ} (h1 : v.1 ≠ 0) (h2 : v.2 ≠ 0) :
    (v.2.im = 0 ∧ v.1.im = 0 ∧ 0 < v.1.re ∧ 0 < v.2.re) ↔
      (torusCoords v).1 = 1 ∧ -(torusCoords v).2 ∉ Complex.slitPlane := by
  have h3 : Circle.exp v.2.arg = 1 ↔ v.2.arg = 0 := by
    refine ⟨fun h => ?_, fun h => by rw [h, Circle.exp_zero]⟩
    rw [← Circle.arg_exp (Complex.neg_pi_lt_arg v.2) (Complex.arg_le_pi v.2), h, Circle.coe_one,
      Complex.arg_one]
  have h4 : 0 < ‖v.2‖⁻¹ := inv_pos.2 (norm_pos_iff.2 h2)
  have h5 {z : ℂ} (hz : z ≠ 0) (h : z.im = 0) : 0 ≤ z.re ↔ 0 < z.re :=
    ⟨fun h' => h'.lt_of_ne fun h0 => hz (Complex.ext h0.symm h), le_of_lt⟩
  have h6 : -(torusCoords v).2 ∉ Complex.slitPlane ↔ 0 ≤ v.1.re ∧ v.1.im = 0 := by
    simp [torusCoords, Complex.mem_slitPlane_iff, h4, h2]
  rw [h6, torusCoords, h3, Complex.arg_eq_zero_iff]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨⟨d.le, a⟩, c.le, b⟩,
    fun ⟨⟨a, b⟩, c, d⟩ => ⟨b, d, (h5 h1 d).1 c, (h5 h2 b).1 a⟩⟩

private theorem continuousOn_torusCoords : ContinuousOn torusCoords {v | v.2 ≠ 0} := by
  have h1 : ContinuousOn (fun v : ℂ × ℂ => ‖v.2‖⁻¹) {v | v.2 ≠ 0} :=
    continuousOn_snd.norm.inv₀ fun v hv => norm_ne_zero_iff.2 hv
  refine .prodMk ?_ (h1.smul continuousOn_fst)
  refine Topology.IsInducing.continuousOn_iff (g := ((↑) : Circle → ℂ)) .subtypeVal |>.2 ?_
  exact (h1.smul continuousOn_snd).congr fun v hv => exp_arg hv

private theorem continuousOn_rayPoint (hr : 0 < r) : ContinuousOn (rayPoint r) {v | v ≠ 0} :=
  Topology.IsInducing.subtypeVal.continuousOn_iff.2
    ((contDiffOn_rayValue hr).continuousOn.congr fun _ hv => coe_rayPoint hr hv)

private theorem continuous_linkPair (r : ℝ) : Continuous fun p : ThreeSphere => linkPair r p :=
  (contDiff_linkPair r).continuous.comp continuous_subtype_val

/-- The solid torus round the first circle of the Hopf link at infinity. -/
private def torusChart (hr : 0 < r) (δ : ℝ) : OpenPartialHomeomorph ThreeSphere (Circle × ℂ) where
  toFun p := torusCoords (linkPair r p)
  invFun q := rayPoint r (q.2, q.1)
  source := {p | (linkPair r p).2 ≠ 0} ∩ {p | (torusCoords (linkPair r p)).2 ∈ ball 0 δ}
  target := univ ×ˢ ball 0 δ
  map_source' p hp := ⟨mem_univ _, hp.2⟩
  map_target' q hq := by
    rw [mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq, torusCoords_rayPoint hr,
      linkPair_rayPoint hr (pair_ne_zero q)]
    exact ⟨smul_ne_zero (rayTime_pos hr (pair_ne_zero q)).ne' q.1.coe_ne_zero, hq.2⟩
  left_inv' p hp := by
    have h1 : ((torusCoords (linkPair r p)).2, ((torusCoords (linkPair r p)).1 : ℂ)) =
        ‖(linkPair r p).2‖⁻¹ • linkPair r p := Prod.ext rfl (exp_arg hp.1)
    rw [h1, rayPoint_smul hr (linkPair_ne_zero hr p) (inv_pos.2 (norm_pos_iff.2 hp.1)),
      rayPoint_linkPair hr]
  right_inv' q _ := torusCoords_rayPoint hr q
  open_source := (continuous_snd.comp_continuousOn (continuousOn_torusCoords.comp
    (continuous_linkPair r).continuousOn fun _ hp => hp)).isOpen_inter_preimage
      (isOpen_ne_fun (continuous_linkPair r).snd continuous_const) isOpen_ball
  open_target := isOpen_univ.prod isOpen_ball
  continuousOn_toFun := continuousOn_torusCoords.comp (continuous_linkPair r).continuousOn
    fun _ hp => hp.1
  continuousOn_invFun := (continuousOn_rayPoint hr).comp (Continuous.continuousOn (by fun_prop))
    fun q _ => pair_ne_zero q

/-- If the solid torus is thin, it lies in the marked ball. -/
private theorem exists_source_subset (hr : IsBallRadius K r) :
    ∃ δ > 0, (torusChart hr.1 δ).source ⊆ markedBall r := by
  obtain ⟨φ, -, ht, -, -, h, -⟩ := exists_isHopfBall hr
  have h1 : IsOpen (markedBall r) :=
    h ▸ φ.symm.isOpen_image_of_subset_source isOpen_ball fun x _ => ht.superset (mem_univ x)
  have h2 : Continuous fun p : ThreeSphere => ‖(linkPair r p).1‖ / (‖(linkPair r p).2‖ + 1) :=
    (continuous_linkPair r).fst.norm.div₀ ((continuous_linkPair r).snd.norm.add continuous_const)
      fun p => (by positivity : ‖(linkPair r p).2‖ + 1 ≠ 0)
  have h3 (p) (hp : p ∉ markedBall r) : (linkPair r p).1 ≠ 0 := fun h0 => by
    obtain ⟨x, hx, -⟩ | ⟨y, hy, rfl⟩ := (mem_sharpSet_iff hr.1 p).2 (.inl h0)
    · exact hx
    · exact hp ⟨y, mem_ball_zero_iff.2 ((norm_le_of_mem_hopfWeb hr.1 hy).trans_lt
        (by linarith [hr.1])), rfl⟩
  obtain ⟨δ, hδ, h4⟩ := h1.isClosed_compl.isCompact.exists_forall_le' h2.continuousOn (a := 0)
    fun p hp => div_pos (norm_pos_iff.2 (h3 p hp)) (by positivity)
  refine ⟨δ, hδ, fun p hp => not_not.1 fun hp' => (h4 p hp').not_gt ?_⟩
  have h5 := mem_ball_zero_iff.1 hp.2
  rw [torusCoords, norm_smul, norm_inv, norm_norm, inv_mul_eq_div] at h5
  exact (div_le_div_of_nonneg_left (norm_nonneg _) (norm_pos_iff.2 hp.1) (by simp)).trans_lt h5

/-- **The solid torus** round one circle of the link. -/
theorem exists_isTorusChart (hr : IsBallRadius K r) :
    ∃ (Φ : OpenPartialHomeomorph ThreeSphere (Circle × ℂ)) (δ : ℝ),
      IsTorusChart (sharpSet K r) (hopfArc r) Φ δ ∧ Φ.source ⊆ markedBall r := by
  have := fact_four
  obtain ⟨δ, hδ, hs⟩ := exists_source_subset hr
  have hS {m} (hm : m ∈ (torusChart hr.1 δ).source) :
      m ∈ sharpSet K r ↔ (linkPair r m).1 = 0 := by
    have h1 : m ∉ toSphere '' K.carrier := fun h =>
      disjoint_left.1 hr.2 h (image_mono ball_subset_closedBall (hs hm))
    have h2 := mem_sharpSet_iff hr.1 m
    rw [or_iff_left hm.1] at h2
    rw [← h2]
    exact (or_iff_right h1).trans (or_iff_right fun ⟨x, hx, _⟩ => hx).symm
  refine ⟨torusChart hr.1 δ, δ, ⟨hδ, rfl, fun {m} hm => ?_, fun {m} hm hmS => ?_⟩, hs⟩
  · exact (hS hm).trans (smul_eq_zero_iff_right (inv_ne_zero (norm_ne_zero_iff.2 hm.1))).symm
  · obtain ⟨y, -, rfl⟩ := hs hm
    have h1 := (hS hm).not.1 hmS
    have h2 : (1 : ℝ) + ‖y‖ ^ 2 ≠ 0 := by positivity
    have h3 : (linkPair r (fromInfinity y)).1.im = 0 ↔ y 2 = 0 := by
      simp [linkPair, fromInfinity, h2]
    have h4 : (linkPair r (fromInfinity y)).2.im = 0 ↔ y 1 = 0 := by
      simp [linkPair, fromInfinity, h2]
    rw [mem_hopfArc_iff hr.1 fun h => ((mem_sharpSet_iff hr.1 _).1 h).elim h1 hm.1, ← h3, ← h4]
    exact torusCoords_iff h1 hm.1

end FurtherProofs.WebHomology
