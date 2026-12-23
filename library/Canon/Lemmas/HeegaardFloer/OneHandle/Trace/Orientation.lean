/-
The surgery map of the cobordism of a one-handle on the three-sphere, and the orientations of its
two collars.
-/
import Canon.Lemmas.HeegaardFloer.OneHandle.Trace.Collars
import Canon.Lemmas.HeegaardFloer.SphereCircleDegree

/-!
# The surgery map of the cobordism and the orientation of its collars

Off the sphere over the point `1` a point of `S² × S¹` has coordinates `(a, v)` in `ℝ × S²`, and
the surgery map sends it to the point `(a, v) / √(a² + 1)` of the three-sphere off the poles.

## Main definitions

* `FloerAnalysis.OneHandleTrace.surgeryMap`: the map.
* `FloerAnalysis.OneHandleTrace.belt`: the sphere off which it is defined.

## Main results

* `FloerAnalysis.OneHandleTrace.preservesAt_surgeryMap`: the map preserves orientation.
* `FloerAnalysis.OneHandleTrace.preserves_inCollar`,
  `FloerAnalysis.OneHandleTrace.reverses_outCollar`.
-/

open scoped Manifold ContDiff Topology
open Metric Module Set Filter
open HeegaardFloer
open HeegaardFloer.SphereCircleModel (Space)
open Manifold (halfLineCoord halfLineMk)
open FloerAnalysis.UnknotTrace (inRadius outRadius inRadius_mem outRadius_mem inVec norm_inVec
  contMDiff_inVec)
open Schoenflies (sphereRetraction)

noncomputable section

namespace FloerAnalysis.OneHandleTrace

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- A point of `S² × S¹` as a point of the boundary of the product of the circle and the ball. -/
def sidePoint (y : Space) : Ambient := ambientDiffeo (y.2, y.1.1)

@[simp] theorem fib_sidePoint (y : Space) : fib (sidePoint y) = y.1.1 := by
  simp [fib, sidePoint]

@[simp] theorem circ_sidePoint (y : Space) : circ (sidePoint y) = (y.2 : ℂ) := by
  simp [circ, sidePoint]

theorem contMDiff_sidePoint : ContMDiff (𝓡 3) (𝓡 4) ∞ sidePoint :=
  ambientDiffeo.contMDiff.comp ((contMDiff_snd.comp SphereCircleModel.contMDiff_toProd).prodMk
    SphereCircleModel.contMDiff_coe_fst)

/-- The sphere over the point `1`. -/
def belt : Set Space := {y | (y.2 : ℂ).re = 1}

/-- Off the belt a point lies in the first chart. -/
theorem one_sub_re_ne_zero {y : Space} (hy : y ∉ belt) :
    1 - (pos.1 : ℝ) * (circ (sidePoint y)).re ≠ 0 := fun h => by
  rw [circ_sidePoint] at h
  simp only [pos, one_mul] at h
  exact hy (sub_eq_zero.1 h).symm

theorem isOpen_compl_belt : IsOpen beltᶜ :=
  (isClosed_eq (Complex.continuous_re.comp SphereCircleModel.contMDiff_coe_snd.continuous)
    continuous_const).isOpen_compl

/-- A point of `S² × S¹` in the first chart. -/
def topVec (y : Space) : E4 := chartInv pos (sidePoint y)

theorem split_topVec (y : Space) :
    split (topVec y) = (-(y.2 : ℂ).im / (1 - (y.2 : ℂ).re), y.1.1) := by
  simp [topVec, chartInv, pos]

theorem topVec_ne_zero (y : Space) : topVec y ≠ 0 := fun h => by
  have h1 := norm_eq_of_mem_sphere y.1
  rw [show y.1.1 = (split (topVec y)).2 from (congrArg Prod.snd (split_topVec y)).symm, h, map_zero,
    Prod.snd_zero, norm_zero] at h1
  exact zero_ne_one h1

/-- Off the belt the first chart gives the point back. -/
theorem chart_topVec {y : Space} (hy : y ∉ belt) : chart pos (topVec y) = sidePoint y :=
  chart_chartInv pos (one_sub_re_ne_zero hy)

theorem contMDiffAt_topVec {y : Space} (hy : y ∉ belt) : ContMDiffAt (𝓡 3) (𝓡 4) ∞ topVec y :=
  (contMDiffAt_chartInv pos (one_sub_re_ne_zero hy)).comp y (contMDiff_sidePoint y)

/-- The surgery map. -/
def surgeryMap (y : Space) : S3 := sphereRetraction 3 (topVec y)

/-- The surgery map is smooth off the belt. -/
theorem contMDiffAt_surgeryMap {y : Space} (hy : y ∉ belt) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ surgeryMap y :=
  (Manifold.contMDiffAt_sphereRetraction (topVec_ne_zero y)).comp y (contMDiffAt_topVec hy)

/-- The length of the second part of the image. -/
theorem norm_split_surgeryMap (y : Space) : ‖(split (surgeryMap y).1).2‖ = ‖topVec y‖⁻¹ := by
  rw [surgeryMap, Schoenflies.coe_sphereRetraction (topVec_ne_zero y), map_smul, split_topVec,
    Prod.smul_snd, norm_smul, norm_eq_of_mem_sphere, mul_one, norm_inv, norm_norm]

/-- The vector behind the image, recovered from the image. -/
theorem inv_norm_smul_surgeryMap (y : Space) :
    ‖(split (surgeryMap y).1).2‖⁻¹ • (surgeryMap y).1 = topVec y := by
  rw [norm_split_surgeryMap, inv_inv, surgeryMap,
    Schoenflies.coe_sphereRetraction (topVec_ne_zero y), smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 (topVec_ne_zero y)), one_smul]

/-- The coordinates of a point of `ℝ⁴` off the first axis in `ℝ³ × ℂ`. -/
def sideVec (x : E4) : E3 × ℂ :=
  (‖(split x).2‖⁻¹ • (split x).2, circleVec 1 (‖(split x).2‖⁻¹ * (split x).1))

theorem differentiableAt_sideVec {x : E4} (hx : (split x).2 ≠ 0) :
    DifferentiableAt ℝ sideVec x := by
  have hs : DifferentiableAt ℝ (fun x : E4 => split x) x := split.differentiableAt
  have hn : DifferentiableAt ℝ (fun x : E4 => ‖(split x).2‖⁻¹) x :=
    (hs.snd.norm ℝ hx).inv (norm_ne_zero_iff.2 hx)
  exact (hn.smul hs.snd).prodMk
    (((contDiff_circleVec 1).differentiable (by simp) _).comp x (hn.mul hs.fst))

/-- The coordinates of the image recover the point. -/
theorem sideVec_surgeryMap {y : Space} (hy : y ∉ belt) :
    sideVec (surgeryMap y).1 = factorsVec y := by
  have h1 := congrArg split (inv_norm_smul_surgeryMap y)
  rw [map_smul] at h1
  have h2 := congrArg Prod.fst h1
  have h3 := congrArg Prod.snd h1
  rw [Prod.smul_fst, smul_eq_mul] at h2
  rw [Prod.smul_snd] at h3
  rw [sideVec, h2, h3]
  refine Prod.ext ?_ ?_
  · rw [split_topVec]
    rfl
  · have h4 := congrArg circ (chart_topVec hy)
    rw [circ_chart, circ_sidePoint] at h4
    exact h4

theorem split_surgeryMap_ne_zero (y : Space) : (split (surgeryMap y).1).2 ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_split_surgeryMap]
  exact inv_ne_zero (norm_ne_zero_iff.2 (topVec_ne_zero y))

/-- The surgery map is injective off the belt. -/
theorem injOn_surgeryMap : InjOn surgeryMap beltᶜ := fun y hy y' hy' h => by
  have e : factorsVec y = factorsVec y' := by
    rw [← sideVec_surgeryMap hy, ← sideVec_surgeryMap hy', h]
  exact Prod.ext (Subtype.ext (Prod.ext_iff.1 e).1) (Circle.ext (Prod.ext_iff.1 e).2)

/-- The surgery map has bijective differential off the belt. -/
theorem bijective_mfderiv_surgeryMap {y : Space} (hy : y ∉ belt) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) surgeryMap y) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hi := UnknotTrace.injective_mfderiv_of_leftInverse
    ((contMDiffAt_surgeryMap hy).mdifferentiableAt (by simp))
    ((differentiableAt_sideVec (split_surgeryMap_ne_zero y)).mdifferentiableAt.comp _
      (Manifold.mdifferentiableAt_coe_sphere (n := 3) (surgeryMap y)))
    (by filter_upwards [isOpen_compl_belt.mem_nhds hy] with z hz using sideVec_surgeryMap hz)
    (injective_mfderiv_factorsVec y)
  let D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mfderiv (𝓡 3) (𝓡 3) surgeryMap y).toLinearMap
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := D)).1 hi⟩

/-- The point of `S² × S¹` with the given coordinates. -/
def ofCoords (σ : {σ : ℝ // σ ^ 2 = 1}) (q : ℝ × sphere (0 : E3) 1) : Space :=
  (q.2, ⟨circleVec σ q.1, circleVec_mem σ.2 _⟩)

theorem sidePoint_ofCoords (σ) (q : ℝ × sphere (0 : E3) 1) :
    sidePoint (ofCoords σ q) = chart σ (split.symm (q.1, q.2.1)) := by
  simp [sidePoint, ofCoords, chart]

theorem ofCoords_notMem_belt (q : ℝ × sphere (0 : E3) 1) : ofCoords pos q ∉ belt := fun h => by
  refine one_sub_mul_re_ne_zero pos (split.symm (q.1, q.2.1)) ?_
  rw [← sidePoint_ofCoords, circ_sidePoint, show ((ofCoords pos q).2 : ℂ).re = 1 from h]
  simp [pos]

theorem topVec_ofCoords (q : ℝ × sphere (0 : E3) 1) :
    topVec (ofCoords pos q) = split.symm (q.1, q.2.1) := by
  rw [topVec, sidePoint_ofCoords, chartInv_chart]

/-- Every point off the belt has coordinates. -/
theorem ofCoords_topVec {y : Space} (hy : y ∉ belt) :
    ofCoords pos ((split (topVec y)).1, y.1) = y := by
  have h := congrArg circ (chart_topVec hy)
  rw [circ_chart, circ_sidePoint] at h
  exact Prod.ext rfl (Circle.ext h)

theorem connectedSpace_sphere_two : ConnectedSpace (sphere (0 : E3) 1) :=
  Subtype.connectedSpace (isConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)

theorem isPreconnected_compl_belt : IsPreconnected beltᶜ := by
  have := connectedSpace_sphere_two
  have hc : Continuous (ofCoords pos) := continuous_snd.prodMk
    (((contDiff_circleVec _).continuous.comp continuous_fst).subtype_mk _)
  have h : range (ofCoords pos) = beltᶜ :=
    Subset.antisymm (range_subset_iff.2 ofCoords_notMem_belt) fun y hy => ⟨_, ofCoords_topVec hy⟩
  rw [← h]
  exact isPreconnected_range hc

/-- The surgery map has all points off the poles as values. -/
theorem image_surgeryMap : surgeryMap '' beltᶜ = {x : S3 | (split x.1).2 ≠ 0} := by
  refine Subset.antisymm (image_subset_iff.2 fun y _ => split_surgeryMap_ne_zero y) fun x hx => ?_
  have hn : 0 < ‖(split x.1).2‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hx)
  let v : sphere (0 : E3) 1 := ⟨‖(split x.1).2‖⁻¹ • (split x.1).2, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)])⟩
  refine ⟨ofCoords pos (‖(split x.1).2‖⁻¹ • (split x.1).1, v), ofCoords_notMem_belt _, ?_⟩
  rw [surgeryMap, topVec_ofCoords]
  show sphereRetraction 3 (split.symm (‖(split x.1).2‖⁻¹ • split x.1)) = x
  rw [map_smul, split.symm_apply_apply, Schoenflies.sphereRetraction_smul hn,
    Schoenflies.sphereRetraction_coe]

/-! ### The orientation of the surgery map -/

/-- The point at which the orientations are compared. -/
def base : Space := ofCoords pos (0, ⟨-EuclideanSpace.single 0 1, by simp⟩)

theorem topVec_base : topVec base = EuclideanSpace.single 0 1 := by
  rw [base, topVec_ofCoords, split_symm_apply]
  ext i
  fin_cases i <;> simp

open SphereCircleModel (moved flow frame sphereCoords)

/-- A point of the flow of the frame in the first chart. -/
theorem topVec_flow (k : Fin 3) (s : ℝ) : topVec (flow k (base, s)) =
    split.symm (Real.sin (Real.log ‖moved k (base, s)‖) /
        (1 + Real.cos (Real.log ‖moved k (base, s)‖)),
      ‖moved k (base, s)‖⁻¹ • moved k (base, s)) := by
  have h : ((flow k (base, s)).2 : ℂ) =
      -Complex.exp (Real.log ‖moved k (base, s)‖ * Complex.I) := by
    show ((base.2 * Circle.exp (Real.log ‖moved k (base, s)‖) : Circle) : ℂ) = _
    rw [Circle.coe_mul, Circle.coe_exp, show (base.2 : ℂ) = -1 by
      apply Complex.ext <;> simp [base, ofCoords, circleVec, pos], neg_one_mul]
  refine split.injective ?_
  rw [split_topVec, h, split.apply_symm_apply, Complex.neg_im, Complex.neg_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, neg_neg, sub_neg_eq_add]
  rfl

/-- The velocity of a point of the flow of the frame in the first chart. -/
theorem hasDerivAt_topVec_flow (k : Fin 3) : HasDerivAt (fun s : ℝ => topVec (flow k (base, s)))
    (![EuclideanSpace.single 3 (-(1 / 4)), EuclideanSpace.single 2 (-(1 / 2)),
      EuclideanSpace.single 1 (-(1 / 2))] k) 0 := by
  have hm0 : moved k (base, 0) = -EuclideanSpace.single 0 1 := by
    simp [moved, base, ofCoords]
  have hm : HasDerivAt (fun s : ℝ => moved k (base, s))
      ((1 / 2 : ℝ) • EuclideanSpace.single k (1 : ℝ)) 0 := by
    have := (((Real.hasDerivAt_sin 0).div_const 2).smul_const
      (EuclideanSpace.single k (1 : ℝ))).const_add (base.1 : E3)
    simpa [moved] using this
  have hn := SphereCircleModel.hasDerivAt_norm_moved k base
  have hn0 : ‖moved k (base, 0)‖ = 1 := by simp [hm0]
  have hl : HasDerivAt (fun s : ℝ => Real.log ‖moved k (base, s)‖) (sphereCoords base k / 2) 0 :=
    (hn.log (by rw [hn0]; exact one_ne_zero)).congr_deriv (by rw [hn0, div_one])
  have ha : HasDerivAt (fun s : ℝ => Real.sin (Real.log ‖moved k (base, s)‖) /
      (1 + Real.cos (Real.log ‖moved k (base, s)‖))) (sphereCoords base k / 4) 0 := by
    refine (hl.sin.div (hl.cos.const_add 1) (by simp [hn0])).congr_deriv ?_
    simp only [hn0, Real.log_one, Real.cos_zero, Real.sin_zero]
    ring
  have hv : HasDerivAt (fun s : ℝ => ‖moved k (base, s)‖⁻¹ • moved k (base, s))
      ((1 / 2 : ℝ) • EuclideanSpace.single k (1 : ℝ) +
        (sphereCoords base k / 2) • EuclideanSpace.single 0 (1 : ℝ)) 0 := by
    refine ((hn.inv (by rw [hn0]; exact one_ne_zero)).smul hm).congr_deriv ?_
    simp only [Pi.inv_apply, hn0, inv_one, one_smul, one_pow, div_one]
    rw [hm0, smul_neg, neg_smul, neg_neg]
  simp only [topVec_flow]
  refine ((split.symm : ℝ × E3 →L[ℝ] E4).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (ha.prodMk hv)).congr_deriv ?_
  show split.symm _ = _
  rw [split_symm_apply]
  ext i
  fin_cases k <;> fin_cases i <;> simp [sphereCoords, base, ofCoords] <;> norm_num

/-- The surgery map preserves the orientations at the point. -/
theorem preservesAt_base : SphereCircleModel.orientation.PreservesAt (Manifold.sphereOrientation 3)
    surgeryMap base := by
  have hd : MDifferentiableAt (𝓡 3) (𝓡 4) topVec base :=
    (contMDiffAt_topVec (ofCoords_notMem_belt _)).mdifferentiableAt (by simp)
  let b : Basis (Fin (finrank ℝ E3)) ℝ (TangentSpace (𝓡 3) base) :=
    (SphereCircleModel.isLocalFrameOn_frame.toBasisAt (mem_univ base)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)
  have h : ∀ j : Fin 3, (mfderiv (𝓡 3) (𝓡 4) topVec base
      (b (Fin.cast finrank_euclideanSpace_fin.symm j)) : E4) =
      ![EuclideanSpace.single 3 (-(1 / 4)), EuclideanSpace.single 2 (-(1 / 2)),
        EuclideanSpace.single 1 (-(1 / 2))] j := fun j => by
    have hb : b (Fin.cast finrank_euclideanSpace_fin.symm j) = frame j base := by
      rw [Basis.reindex_apply, IsLocalFrameOn.toBasisAt_coe]
      rfl
    rw [hb]
    exact (SphereCircleModel.hasDerivAt_comp_flow j base hd).unique (hasDerivAt_topVec_flow j)
  refine (Manifold.Orientation.preservesAt_sphereRetraction_iff (n := 3)
    finrank_euclideanSpace_fin hd (topVec_ne_zero base) b rfl).2 ?_
  refine lt_of_lt_of_eq ?_ (congrArg₂ (fun (x : E4) (v : Fin 3 → E4) => (EuclideanSpace.basisFun
    (Fin 4) ℝ).toBasis.det (Fin.cons x v)) topVec_base (funext h)).symm
  rw [Basis.det_apply, Matrix.det_succ_row_zero]
  simp [Matrix.det_fin_three, Fin.sum_univ_succ, Basis.toMatrix_apply, Fin.succAbove]

/-- **The surgery map preserves the orientations** off the belt. -/
theorem preservesAt_surgeryMap {y : Space} (hy : y ∉ belt) :
    SphereCircleModel.orientation.PreservesAt (Manifold.sphereOrientation 3) surgeryMap y :=
  preservesAt_base.of_isPreconnected isPreconnected_compl_belt
    (fun _ hz => (contMDiffAt_surgeryMap hz).of_le (by simp))
    (fun _ hz => bijective_mfderiv_surgeryMap hz) (ofCoords_notMem_belt _) hy

/-! ### The orientations of the collars -/

/-- The incoming collar preserves orientation. -/
theorem preserves_inCollar : (BordismB.halfLine.prod (Manifold.sphereOrientation 3)).Preserves
    traceOrientation inCollar := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have : PreconnectedSpace S3 := Subtype.preconnectedSpace (isPreconnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
  have := UnknotTrace.preconnectedSpace_halfLine_prod S3
  let x₀ : S3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have h0 : (BordismB.halfLine.prod (Manifold.sphereOrientation 3)).PreservesAt traceOrientation
      inCollar (halfLineMk 0, x₀) := by
    refine (preservesAt_traceOrientation_iff ((contMDiff_inCollar _).mdifferentiableAt (by simp))
      ((contMDiff_inVec _).mdifferentiableAt (by simp)) (Eventually.of_forall val_inCollar)).2 ?_
    refine (UnknotTrace.preservesAt_halfLine_prod_iff (Manifold.sphereOrientation 3)
      (f := fun z : S3 => z.1) (G := fun q => q.1 • q.2) (r := inRadius) (κ := 1 / 4) (ρ := 1 / 2)
      (Manifold.mdifferentiableAt_coe_sphere (n := 3) x₀) (norm_eq_of_mem_sphere x₀) ?_ ?_ ?_
      (by norm_num)).2 (by norm_num)
    · refine (Manifold.Orientation.preservesAt_id _ x₀).congr_of_eventuallyEq
        (Eventually.of_forall fun z => (Schoenflies.sphereRetraction_coe z).symm)
    · exact (UnknotTrace.hasDerivAt_inRadius le_rfl).congr_deriv (by norm_num)
    · refine ((ContinuousLinearMap.fst ℝ ℝ E4).hasFDerivAt.smul
        (ContinuousLinearMap.snd ℝ ℝ E4).hasFDerivAt).congr_fderiv ?_
      norm_num [inRadius]
  intro p
  exact h0.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
    (fun q _ => isLocalDiffeomorph_inCollar q) (mem_univ _) (mem_univ p)

/-- The second part of a point of four-space, as a point of four-space. -/
def sidePart : E4 →L[ℝ] E4 :=
  (split.symm : ℝ × E3 →L[ℝ] E4).comp
    ((ContinuousLinearMap.inr ℝ ℝ E3).comp ((ContinuousLinearMap.snd ℝ ℝ E3).comp
      (split : E4 →L[ℝ] ℝ × E3)))

theorem sidePart_apply (x : E4) : sidePart x = split.symm (0, (split x).2) := rfl

/-- The outgoing collar near a point off the belt, in the first chart. -/
def outVec (p : EuclideanHalfSpace 1 × Space) : E4 :=
  topVec p.2 + (outRadius (halfLineCoord p.1) - 1) • sidePart (topVec p.2)

theorem outPoint_eq_chart_outVec {p : EuclideanHalfSpace 1 × Space} (hp : p.2 ∉ belt) :
    outPoint p = chart pos (outVec p) := by
  have hs : split (outVec p) = ((split (topVec p.2)).1,
      outRadius (halfLineCoord p.1) • (split (topVec p.2)).2) := by
    rw [outVec, map_add, map_smul, sidePart_apply, split.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · simp
    · rw [Prod.snd_add, Prod.smul_snd, sub_smul, one_smul, add_sub_cancel]
  have hc := congrArg circ (chart_topVec hp)
  rw [circ_chart, circ_sidePoint] at hc
  refine ambient_ext ?_ ?_
  · rw [circ_outPoint, circ_chart, hs, hc]
  · rw [fib_outPoint, fib_chart, hs, split_topVec]

/-- The outgoing collar reverses orientation. -/
theorem reverses_outCollar :
    (BordismB.halfLine.prod SphereCircleModel.orientation).Reverses traceOrientation outCollar := by
  have := connectedSpace_sphere_two
  have := UnknotTrace.preconnectedSpace_halfLine_prod Space
  have hb : base ∉ belt := ofCoords_notMem_belt _
  have hT : MDifferentiableAt (𝓡 3) (𝓡 4) topVec base :=
    (contMDiffAt_topVec hb).mdifferentiableAt (by simp)
  have hp : sidePart (topVec base) = topVec base := by
    rw [sidePart_apply, base, topVec_ofCoords, split.apply_symm_apply]
  have hT' : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4)
      (fun p : EuclideanHalfSpace 1 × Space => topVec p.2) (halfLineMk 0, base) :=
    MDifferentiableAt.comp (g := topVec) (f := Prod.snd) _ hT mdifferentiableAt_snd
  have hr : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : EuclideanHalfSpace 1 × Space => outRadius (halfLineCoord p.1))
      (halfLineMk 0, base) :=
    MDifferentiableAt.comp (g := outRadius) _ (UnknotTrace.hasDerivAt_outRadius
      (Manifold.halfLineCoord_nonneg _)).differentiableAt.mdifferentiableAt
      ((UnknotTrace.contMDiff_halfLineCoord_fst _).mdifferentiableAt (by simp))
  have hdiff : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4) outVec (halfLineMk 0, base) :=
    hT'.add ((hr.sub mdifferentiableAt_const).smul
      (sidePart.differentiableAt.mdifferentiableAt.comp _ hT'))
  have hev : ∀ᶠ p in 𝓝 ((halfLineMk 0, base) : EuclideanHalfSpace 1 × Space),
      (outCollar p : Ambient) = chart pos (outVec p) := by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (isOpen_compl_belt.mem_nhds hb)] with p hp
    rw [val_outCollar, outPoint_eq_chart_outVec hp]
  refine (Manifold.Orientation.forall_preservesAt_or_forall_neg
    (BordismB.halfLine.prod SphereCircleModel.orientation) traceOrientation (f := outCollar)
    (n := ∞) (by simp) isPreconnected_univ (fun q _ => isLocalDiffeomorph_outCollar q)).elim
    (fun h => absurd (h (halfLineMk 0, base) (mem_univ _)) fun h' => ?_)
    fun h p => h p (mem_univ p)
  have h1 := (preservesAt_traceOrientation_iff ((contMDiff_outCollar _).mdifferentiableAt (by simp))
    hdiff hev).1 h'
  have h2 := (UnknotTrace.preservesAt_halfLine_prod_iff SphereCircleModel.orientation (f := topVec)
    (G := fun q => q.2 + (q.1 - 1) • sidePart q.2) (r := outRadius) (κ := -(1 / 4)) (ρ := 1) hT
    (by rw [topVec_base]; simp) (preservesAt_surgeryMap hb)
    ((UnknotTrace.hasDerivAt_outRadius le_rfl).congr_deriv (by norm_num)) ?_ one_pos).1 h1
  · norm_num at h2
  · have hd := (ContinuousLinearMap.snd ℝ ℝ E4).hasFDerivAt (x := (outRadius 0, topVec base))
    refine (hd.add (((ContinuousLinearMap.fst ℝ ℝ E4).hasFDerivAt.sub_const 1).smul
      (sidePart.hasFDerivAt.comp _ hd))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun q => ?_
    norm_num [outRadius, hp]

end FloerAnalysis.OneHandleTrace
