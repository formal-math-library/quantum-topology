/-
Isometries between the charts of the two sides of an excision and of their collars.
-/
import Canon.Lemmas.GaugeAnalysis.ExcisionDataExample.TorusPieces
import Canon.Lemmas.GaugeAnalysis.TwistedLinkAtlas.Positive
import Canon.Lemmas.Gauge.KirkKlassen.FrameSign
import Canon.Lemmas.FurtherProofs.Excision.Matched
import Canon.Lemmas.FurtherProofs.Excision.StandardFrame.NeckChart

/-!
# Isometries of the sides of an excision

Over the points of a twisted link there are isometries between its charts that keep orientation and
the unit field.  If metrics and fields on the two sides of an excision fit, there are such
isometries over the identification of the complements of the tori, and from the angles and the
height of a collar to the charts.

## Main results

* `FarTopology.Excision.exists_isIsometry`: over one side.
* `FarTopology.Excision.exists_isIsometry_cut`: over the identification of the complements.
* `FarTopology.Excision.exists_isIsometry_flat`: from a collar.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb GaugeAnalysis GaugeAnalysis.TwistedLinkAtlas GaugeAnalysis.ExcisionDataExample

noncomputable section

namespace FarTopology.Excision

variable {X X' : TwistedLink} {p : PositiveAtlas X.orientation X.link}
  {p' : PositiveAtlas X'.orientation X'.link} {g : BifoldMetric p.atlas}
  {g' : BifoldMetric p'.atlas} {ξ : OrbifoldField g} {ξ' : OrbifoldField g'}

/-- Over a point of a side there are isometries of its charts. -/
theorem exists_isIsometry (ξ : OrbifoldField g) {i j : p.atlas.Index} {x y : Coord 3}
    (hx : x ∈ p.atlas.domain i) (hy : y ∈ p.atlas.domain j)
    (h : p.atlas.chart i x = p.atlas.chart j y) :
    ∃ φ : Coord 3 → Coord 3, φ x = y ∧ ∀ᶠ r in 𝓝 x,
      (SpaceChart.ofField ξ i).IsIsometry (SpaceChart.ofField ξ j) φ r ∧
        p.atlas.chart j (φ r) = p.atlas.chart i r := by
  obtain ⟨U, φ, hU, hxU, hUd, hφx, hm, hφ, hc⟩ := p.atlas.exists_lift i j x hx y hy h
  have hl : p.atlas.IsLift i j U φ := ⟨hU, hUd, hm, hφ, hc⟩
  refine ⟨φ, hφx, ?_⟩
  filter_upwards [hU.mem_nhds hxU] with r hr
  exact ⟨⟨hφ.contDiffAt (hU.mem_nhds hr), g.gram_lift i j U φ hl r hr,
    ξ.fderiv_lift i j U φ hl r hr, p.isOriented i j U φ hl r hr, g.posDef_gram j _ (hm hr)⟩,
    hc r hr⟩

/-- A change of parameters between positive parametrisations has positive determinant. -/
theorem det_jacobian_pos {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord 3) Y]
    [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {f f' : Coord 3 → Y}
    {φ : Coord 3 → Coord 3} {r : Coord 3} (e : f' =ᶠ[𝓝 r] f ∘ φ)
    (hf : MDifferentiableAt (𝓡 3) (𝓡 3) f (φ r))
    (hbij : Function.Bijective (mfderiv (𝓡 3) (𝓡 3) f (φ r))) (hφ : DifferentiableAt ℝ φ r)
    (hd : (jacobian φ r).det ≠ 0) (h : sgnAt o f (φ r) = 1) (h' : sgnAt o f' r = 1) :
    0 < (jacobian φ r).det := by
  rw [det_jacobian_eq_det_fderiv] at hd ⊢
  have h1 := sign_comp o e hf hbij hφ hd
  rw [h, h', mul_one] at h1
  refine lt_of_le_of_ne (not_lt.1 fun hneg => ?_) hd.symm
  rw [show (fderiv ℝ φ r).det = LinearMap.det (fderiv ℝ φ r : Coord 3 →ₗ[ℝ] Coord 3) from rfl,
    sign_neg hneg] at h1
  norm_num at h1

/-- The sign of the charts of a positive atlas. -/
theorem sgnAt_chart {i : p.atlas.Index} {x : Coord 3} (h : p.atlas.IsRegularPoint i x) :
    sgnAt X.orientation (p.atlas.chart i) x = 1 := by
  rw [← p.isPositive i x h]
  unfold sgnAt
  simp only [stdBasis_apply]

theorem isRegularPoint_of_notMem {i : p.atlas.Index} {x : Coord 3} (hx : x ∈ p.atlas.domain i)
    (h : p.atlas.chart i x ∉ X.link) : p.atlas.IsRegularPoint i x :=
  ⟨hx, not_not.1 fun hf => h ((p.atlas.chart_mem_iff i x hx).2 hf)⟩

/-- Over the identification of the complements of the tori there are isometries of the charts. -/
theorem exists_isIsometry_cut {D : TorusExcision X X'} (h : D.IsMatched ξ ξ')
    {i : p.atlas.Index} {j : p'.atlas.Index} {x y : Coord 3} (hx : x ∈ p.atlas.domain i)
    (hy : y ∈ p'.atlas.domain j) (hT : p.atlas.chart i x ∉ D.tori)
    (hc : p'.atlas.chart j y = D.cut (p.atlas.chart i x)) :
    ∃ φ : Coord 3 → Coord 3, φ x = y ∧ ∀ᶠ r in 𝓝 x,
      (SpaceChart.ofField ξ i).IsIsometry (SpaceChart.ofField ξ' j) φ r ∧
        p'.atlas.chart j (φ r) = D.cut (p.atlas.chart i r) := by
  obtain ⟨U, φ, hU, hxU, hUd, hφx, hm, hφ, hφU⟩ := h.isCovered i j x hx y hy hT hc
  have hne : ∀ r ∈ U, (jacobian φ r).det ≠ 0 := fun r hr h0 => by
    have h1 := congrArg Matrix.det (hφU r hr).2.1
    rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero] at h1
    exact (g.posDef_gram i r (hUd hr)).det_pos.ne h1
  let V := U ∩ p.atlas.chart i ⁻¹' D.toriᶜ
  have hV : IsOpen V := ((p.atlas.continuousOn_chart i).mono hUd).isOpen_inter_preimage hU
    (isClosed_tori D).isOpen_compl
  have hreg : ∀ r ∈ V, IsFree (p.atlas.axes i) r → 0 < (jacobian φ r).det := by
    intro r hr hf
    have hK : p.atlas.chart i r ∉ X.link := fun h =>
      (p.atlas.chart_mem_iff i r (hUd hr.1)).1 h hf
    have hK' : p'.atlas.chart j (φ r) ∉ X'.link := by
      rw [(hφU r hr.1).1, ← D.image_link]
      rintro ⟨y, hy, hyx⟩
      have h1 := D.uncut_cut y (D.isCollarPair.notMem_coreTori_of_mem_link hy)
      rw [hyx, D.uncut_cut _ hr.2] at h1
      exact hK (h1 ▸ hy)
    have hr' := isRegularPoint_of_notMem (hm hr.1) hK'
    have hcut := (D.contMDiffOn_cut.contMDiffAt ((isClosed_tori D).isOpen_compl.mem_nhds hr.2))
      |>.mdifferentiableAt (by simp)
    have hci := (p.atlas.contMDiffAt_chart i r (hUd hr.1) hf).mdifferentiableAt (by simp)
    refine det_jacobian_pos (o := X'.orientation) (f := p'.atlas.chart j)
      (f' := D.cut ∘ p.atlas.chart i) ?_
      ((p'.atlas.contMDiffAt_chart j _ hr'.1 hr'.2).mdifferentiableAt (by simp))
      (p'.atlas.bijective_mfderiv j _ hr'.1 hr'.2)
      ((hφ.contDiffAt (hU.mem_nhds hr.1)).differentiableAt (by simp)) (hne r hr.1)
      (sgnAt_chart hr') ?_
    · filter_upwards [hU.mem_nhds hr.1] with q hq using (hφU q hq).1.symm
    · rw [← sgnAt_chart ⟨hUd hr.1, hf⟩]
      refine Eq.trans ?_ (Manifold.frameSign_mfderiv_of_preservesAt (D.preserves_cut _ hr.2) rfl _)
      unfold sgnAt
      rw [mfderiv_comp r hcut hci]
      rfl
  refine ⟨φ, hφx, ?_⟩
  filter_upwards [hV.mem_nhds ⟨hxU, hT⟩] with r hr
  refine ⟨⟨hφ.contDiffAt (hU.mem_nhds hr.1), (hφU r hr.1).2.1, (hφU r hr.1).2.2,
    lt_of_le_of_ne ?_ (hne r hr.1).symm, g'.posDef_gram j _ (hm hr.1)⟩, (hφU r hr.1).1⟩
  have hcont : ContinuousWithinAt (fun r => (jacobian φ r).det) V r :=
    continuous_id.matrix_det.continuousAt.comp_continuousWithinAt
      ((continuousOn_jacobian hU hφ).mono inter_subset_left r hr)
  have hcl := (hcont.mono inter_subset_left).mem_closure_image
    (s := V ∩ {r | IsFree (p.atlas.axes i) r})
    ((BifoldConnection.dense_setOf_isFree _).open_subset_closure_inter hV hr)
  refine (isClosed_Ici (a := (0 : ℝ))).closure_subset_iff.2 ?_ hcl
  rintro _ ⟨q, hq, rfl⟩
  exact (hreg q hq.1 hq.2).le

/-- A symmetric matrix with the quadratic form of the identity is the identity. -/
theorem eq_one_of_quadratic {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsHermitian)
    (h : ∀ w : Fin 3 → ℝ, w ⬝ᵥ M *ᵥ w = w ⬝ᵥ w) : M = 1 := by
  have hs : ∀ a b, M a b = M b a := fun a b => hM.apply b a
  have h0 := h ![1, 0, 0]
  have h1 := h ![0, 1, 0]
  have h2 := h ![0, 0, 1]
  have h3 := h ![1, 1, 0]
  have h4 := h ![1, 0, 1]
  have h5 := h ![0, 1, 1]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at h0 h1 h2 h3 h4 h5
  simp [hs 1 0, hs 2 0, hs 2 1] at h0 h1 h2 h3 h4 h5
  ext a b
  fin_cases a <;> fin_cases b <;> simp [hs 1 0, hs 2 0, hs 2 1] <;> linarith

/-- From the angles and the height of a collar there are isometries to the charts. -/
theorem exists_isIsometry_flat {F : Finset (Circle × Circle)} {c : Fin 2 → TorusLine → X.Y}
    (hc : IsCollarPair X F c) (h : IsFlatNear c ξ) {i : p.atlas.Index} {x q : Coord 3}
    (hx : x ∈ p.atlas.domain i) {k : Fin 2} (hq : |q 2| < 1)
    (e : p.atlas.chart i x = c k (torusCoord q)) :
    ∃ φ : Coord 3 → Coord 3, φ q = x ∧ ∀ᶠ r in 𝓝 q,
      (SpaceChart.flat (c k)).IsIsometry (SpaceChart.ofField ξ i) φ r ∧
        p.atlas.chart i (φ r) = c k (torusCoord r) := by
  have hK : ∀ r, c k (torusCoord r) ∉ X.link := fun r =>
    disjoint_left.1 (hc.1 k).2.2.2.1 ⟨_, rfl⟩
  have hreg := isRegularPoint_of_notMem hx (e ▸ hK q)
  have hev : ∀ᶠ y in 𝓝 x, p.atlas.IsRegularPoint i y :=
    ((p.atlas.isOpen_domain i).inter (isOpen_setOf_isFree _)).mem_nhds hreg
  have hloc : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (p.atlas.chart i) x :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (hev.mono fun y hy => p.atlas.contMDiffAt_chart i y hy.1 hy.2)
      (p.atlas.bijective_mfderiv i x hreg.1 hreg.2)
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ (c k ∘ torusCoord) :=
    (hc.1 k).2.1.comp isLocalDiffeomorph_torusCoord.contMDiff
  set Φ := hloc.localInverse
  have hΦ : c k (torusCoord q) ∈ Φ.source := e ▸ hloc.localInverse_mem_source
  set φ : Coord 3 → Coord 3 := Φ ∘ c k ∘ torusCoord
  have hφq : φ q = x := by
    show Φ (c k (torusCoord q)) = x
    rw [← e]
    exact hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hφ : ContinuousAt φ q := ContinuousAt.comp (g := Φ) (f := c k ∘ torusCoord)
    (Φ.contMDiffOn.continuousOn.continuousAt (Φ.open_source.mem_nhds hΦ)) hf.continuous.continuousAt
  refine ⟨φ, hφq, ?_⟩
  have hs : ∀ᶠ r in 𝓝 q, c k (torusCoord r) ∈ Φ.source :=
    hf.continuous.continuousAt.eventually (Φ.open_source.mem_nhds hΦ)
  have he : ∀ᶠ r in 𝓝 q, p.atlas.chart i (φ r) = c k (torusCoord r) :=
    hs.mono fun r hr => hloc.localInverse_right_inv hr
  have hlt : ∀ᶠ r : Coord 3 in 𝓝 q, |r 2| < 1 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const hq
  filter_upwards [hs, he.eventually_nhds, hlt, hφ.eventually (hφq.symm ▸ hev)] with r hr her hr1 hrr
  have hφr : ContDiffAt ℝ ∞ φ r := contMDiffAt_iff_contDiffAt.1
    (ContMDiffAt.comp (g := Φ) (f := c k ∘ torusCoord) r
      (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hr)) (hf r))
  have hd := hφr.differentiableAt (by simp)
  have hci := (p.atlas.contMDiffAt_chart i _ hrr.1 hrr.2).mdifferentiableAt (by simp)
  have hbij := p.atlas.bijective_mfderiv i _ hrr.1 hrr.2
  have hm : ∀ w : Coord 3, mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (p.atlas.chart i) (φ r) (fderiv ℝ φ r w) =
      mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (c k ∘ torusCoord) r w := fun w =>
    (DFunLike.congr_fun ((hci.hasMFDerivAt.comp r hd.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq
      (her.mono fun _ h => h.symm)).mfderiv w).symm
  obtain ⟨h1, h2⟩ := h i (φ r) hrr.1 k r hr1.le her.self_of_nhds
  have hgram : (jacobian φ r)ᵀ * g.gram i (φ r) * jacobian φ r = 1 := by
    refine eq_one_of_quadratic ?_ fun w => ?_
    · rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.isHermitian_conjTranspose_mul_mul _ (g.posDef_gram i _ hrr.1).isHermitian
    · have h3 := h1 _ (WithLp.toLp 2 w) (hm _)
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        show w = fun μ => (WithLp.toLp 2 w : Coord 3) μ from rfl,
        ExcisionCylinderDatum.jacobian_mulVec]
      simp only [EuclideanSpace.real_norm_sq_eq] at h3
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← sq, ← h3]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  have hne : (jacobian φ r).det ≠ 0 := fun h0 => by
    have h3 := congrArg Matrix.det hgram
    simp [Matrix.det_mul, h0] at h3
  refine ⟨⟨hφr, hgram, hbij.1 ((hm _).trans h2.symm), ?_, g.posDef_gram i _ hrr.1⟩,
    her.self_of_nhds⟩
  refine det_jacobian_pos (o := X.orientation) (f := p.atlas.chart i) (f' := c k ∘ torusCoord)
    (her.mono fun _ h => h.symm) hci hbij hd hne (sgnAt_chart hrr) ?_
  rw [← (hc.1 k).2.2.1 r]
  unfold sgnAt
  simp only [stdBasis_apply]
  rfl

end FarTopology.Excision
