/-
The almost complex structure of a four-bifold as a self-dual two-form.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Series
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndField
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceForms
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Values

/-!
# Almost complex structures as self-dual two-forms

On the vectors of an orthonormal frame an orthogonal almost complex structure of a four-bifold is
the product with an imaginary quaternion of length one.  These quaternions are a smooth self-dual
two-form on the orbifold.  The actions of the almost complex structure on one-forms and on pairs of
a section and a self-dual two-form are the products with this two-form.

## Main result

* `FurtherProofs.Orbifold.Official.exists_fieldForm`: **the two-form.**
-/

open scoped Manifold ContDiff Quaternion Matrix Topology
open Set Manifold InstantonWeb GaugeAnalysis
open FarTopology.Excision (ComplexField selfDual)
open FarTopology.Excision.ParallelFrame (spinCLM)
open GaugeAnalysis.BifoldCone (jacobian_mulVec)
open GaugeAnalysis.ComplexField (component component_selfDual component_valueI_snd end3_ext
  exists_adapted_at map_valueI_fst)
open GaugeAnalysis.FourComplex (IsAdapted hodge stdJ transpose_hodge valueFst valueSnd)
open FurtherProofs.InstantonKnot (fieldForm formProduct formProduct_apply isParallelSymbol_iff
  mapForm mul_productMatrix productMatrix symbolMap symbolMatrix valueSymbol valueSymbol_apply)
open FurtherProofs.InstantonKnot.Official (coordinates coordinates_chartFrame)
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.PropertyP (rotated valueTurn)

noncomputable section

namespace FurtherProofs.Orbifold.Official

section Algebra

variable {G J P R : Matrix (Fin 4) (Fin 4) ℝ} {w : PiLp 2 fun _ : Fin 3 => ℝ}

theorem productMatrix_fieldForm (w : PiLp 2 fun _ : Fin 3 => ℝ) :
    productMatrix (fieldForm w) =
      !![0, -w 0, -w 1, -w 2; w 0, 0, -w 2, w 1; w 1, w 2, 0, -w 0; w 2, -w 1, w 0, 0] := by
  have h0 : fieldForm w 0 = 0 := rfl
  have h1 : fieldForm w 1 = w 0 := rfl
  have h2 : fieldForm w 2 = w 1 := rfl
  have h3 : fieldForm w 3 = w 2 := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [productMatrix, symbolMatrix, Fin.sum_univ_four, h0, h1, h2, h3]

private theorem productMatrix_comm (w : PiLp 2 fun _ : Fin 3 => ℝ) (i j : Fin 4) :
    productMatrix (fieldForm w) i j = -productMatrix (fieldForm w) j i := by
  rw [productMatrix_fieldForm]
  fin_cases i <;> fin_cases j <;> simp

/-- On an orthonormal frame the almost complex structure is the product with an imaginary
quaternion. -/
private theorem exists_mul_eq (hJ : J * J = -1) (hP : IsAdapted G J P) (hR : Rᵀ * G * R = 1)
    (hd : 0 < R.det) : ∃ w : PiLp 2 fun _ : Fin 3 => ℝ, ‖w‖ = 1 ∧
      J * R = -(R * productMatrix (fieldForm w)) := by
  obtain ⟨Q, rfl⟩ : ∃ Q, R * Q = P := ⟨_, Matrix.mul_nonsing_inv_cancel_left _ _ hd.ne'.isUnit⟩
  have h1 : Qᵀ * Q = 1 := by
    rw [← hP.orthonormal, Matrix.transpose_mul]
    calc Qᵀ * Q = Qᵀ * (Rᵀ * G * R) * Q := by rw [hR, mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have h2 : Q ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
    refine Matrix.mem_specialOrthogonalGroup_iff.2
      ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).2 h1, ?_⟩
    have h3 := hP.pos
    rw [Matrix.det_mul] at h3
    have h4 := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h4
    nlinarith [pos_of_mul_pos_right h3 hd.le]
  have h3 : stdJ = productMatrix ![0, 1, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [stdJ, productMatrix, symbolMatrix, Fin.sum_univ_four]
  have h4 : J * R = R * productMatrix (valueTurn Q *ᵥ ![0, 1, 0, 0]) := by
    have h5 := congrArg (· * Qᵀ) hP.standard
    simp only [Matrix.mul_assoc, mul_eq_one_comm.1 h1, mul_one] at h5
    rw [h5, h3, ← Matrix.mul_assoc Q, mul_productMatrix h2, Matrix.mul_assoc _ Q,
      mul_eq_one_comm.1 h1, mul_one]
  obtain ⟨w, hw⟩ : ∃ w : PiLp 2 fun _ : Fin 3 => ℝ,
      ⇑(fieldForm w) = -(valueTurn Q *ᵥ ![0, 1, 0, 0]) := by
    refine ⟨-WithLp.toLp 2 fun i => (valueTurn Q *ᵥ ![0, 1, 0, 0]) i.succ, ?_⟩
    funext i
    refine Fin.cases ?_ (fun i => rfl) i
    show 0 = -(valueTurn Q *ᵥ ![0, 1, 0, 0]) 0
    simp [valueTurn, Matrix.mulVec, dotProduct, Pi.single_apply]
  have h5 : J * R = -(R * productMatrix (fieldForm w)) := by
    have h6 (a : Fin 4 → ℝ) : productMatrix (-a) = -productMatrix a := by
      ext i k
      simp [productMatrix]
    rw [h4, hw, h6]
    simp
  refine ⟨w, ?_, h5⟩
  have h6 : R * (productMatrix (fieldForm w) * productMatrix (fieldForm w)) = R * -1 := by
    have h7 : J * (J * R) = R * -1 := by
      rw [← Matrix.mul_assoc, hJ, neg_one_mul, Matrix.mul_neg, mul_one]
    rw [h5, Matrix.mul_neg, ← Matrix.mul_assoc, h5, Matrix.neg_mul, neg_neg] at h7
    rwa [← Matrix.mul_assoc]
  have h7 := congrFun (congrFun (((Matrix.isUnit_iff_isUnit_det R).2 hd.ne'.isUnit).mul_left_cancel
    h6) 0) 0
  rw [productMatrix_fieldForm] at h7
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  simp [Matrix.mul_apply, Fin.sum_univ_four] at h7
  linarith

/-- A number and the self-dual part of a two-form. -/
private def valueVector (c : ℝ) (b : Matrix (Fin 4) (Fin 4) ℝ) : Fin 4 → ℝ :=
  ![c, (b 0 1 + b 2 3) / 2, (b 0 2 + b 3 1) / 2, (b 0 3 + b 1 2) / 2]

private theorem valueVector_value (hR : Rᵀ * G * R = 1)
    (h : J * R = -(R * productMatrix (fieldForm w))) {β : Matrix (Fin 4) (Fin 4) ℝ} (hβ : βᵀ = -β)
    (c : ℝ) : valueVector (valueFst G J β) (Rᵀ * valueSnd G J c β * R) =
      -(productMatrix (fieldForm w) *ᵥ valueVector c (Rᵀ * β * R)) := by
  have h1 : G⁻¹ = R * Rᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← Matrix.mul_assoc]
    exact mul_eq_one_comm.1 ((Matrix.mul_assoc _ _ _).symm.trans hR)
  set K := productMatrix (fieldForm w) with hK
  have h2 : valueFst G J β = (4 : ℝ)⁻¹ * (Rᵀ * β * R * K).trace := by
    rw [valueFst, h1, Matrix.mul_assoc (R * Rᵀ), Matrix.mul_assoc R, Matrix.trace_mul_comm R]
    simp only [Matrix.mul_assoc, h]
    simp
  have h3 : Rᵀ * Jᵀ = -(Kᵀ * Rᵀ) := by
    rw [← Matrix.transpose_mul, h, Matrix.transpose_neg, Matrix.transpose_mul]
  have h4 : Rᵀ * valueSnd G J c β * R = -(c • Kᵀ) +
      (2 : ℝ)⁻¹ • (Kᵀ * (Rᵀ * β * R) + Rᵀ * β * R * K) := by
    have h5 : Rᵀ * (Jᵀ * G) * R = -Kᵀ := by
      rw [← Matrix.mul_assoc, h3, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc Kᵀ,
        Matrix.mul_assoc Kᵀ, hR, mul_one]
    have h6 : Rᵀ * (Jᵀ * β) * R = -(Kᵀ * (Rᵀ * β * R)) := by
      rw [← Matrix.mul_assoc, h3, Matrix.neg_mul, Matrix.neg_mul]
      simp only [Matrix.mul_assoc]
    have h7 : Rᵀ * (β * J) * R = -(Rᵀ * β * R * K) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc β, h]
      simp [Matrix.mul_assoc]
    rw [valueSnd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, h5,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, h6, h7]
    module
  have h5 : (Rᵀ * β * R)ᵀ = -(Rᵀ * β * R) := by
    simp [Matrix.transpose_mul, hβ, Matrix.mul_assoc]
  rw [h2, h4]
  generalize Rᵀ * β * R = b at h5 ⊢
  have hs (i j) : b j i = -b i j := congrFun (congrFun h5 i) j
  have h0 (i) : b i i = 0 := by linarith [hs i i]
  rw [hK, productMatrix_fieldForm]
  funext i
  fin_cases i <;> simp [valueVector, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, h0, hs 0 1,
    hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3] <;> ring

/-- The product of two real one-forms, as a value of the operator `(d*, d⁺)`. -/
private def realMul : (PiLp 2 fun _ : Fin 4 => ℝ) →ₗ[ℝ] (PiLp 2 fun _ : Fin 4 => ℝ) →ₗ[ℝ]
    PiLp 2 fun _ : Fin 4 => ℝ :=
  (mapForm 4 ∘ₗ (mapForm 4 ∘ₗ LinearMap.lsmul ℝ ℝ).flip).flip.compr₂
    (symbolMap (valueSymbol ℝ) : _ →ₗ[ℝ] _)

private theorem realMul_apply (a b : PiLp 2 fun _ : Fin 4 => ℝ) (i : Fin 4) :
    realMul a b i = ∑ k, ∑ j, a k * b j * symbolMatrix k i j := by
  have h : realMul a b = ∑ k, valueSymbol ℝ k (WithLp.toLp 2 fun j => a k * b j) := by
    rw [realMul, LinearMap.compr₂_apply, ContinuousLinearMap.coe_coe, InstantonKnot.symbolMap_apply]
    rfl
  rw [h]
  simp [valueSymbol_apply, mul_comm]

/-- The imaginary quaternion in terms of the almost complex structure. -/
private theorem eq_sum_realMul (hR : Rᵀ * G * R = 1) {w : PiLp 2 fun _ : Fin 4 => ℝ}
    (h : J * R = -(R * productMatrix w)) (i : Fin 4) : w i = ∑ μ, ∑ ν, -4⁻¹ * (G * J) μ ν *
      realMul (WithLp.toLp 2 fun l => R ν l) (WithLp.toLp 2 fun l => R μ l) i := by
  have h1 : productMatrix w = -(Rᵀ * (G * J) * R) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h]
    simp only [Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, hR, one_mul]
  have h2 (f : Fin 4 → Fin 4 → Fin 4 → ℝ) :
      ∑ μ, ∑ ν, ∑ k, f μ ν k = ∑ k, ∑ μ, ∑ ν, f μ ν k :=
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
  have h3 : ∑ k, ∑ j, productMatrix w j k * symbolMatrix k i j = 4 * w i := by
    simp only [productMatrix, Fin.sum_univ_four]
    fin_cases i <;> simp [symbolMatrix] <;> ring
  simp only [realMul_apply, Finset.mul_sum]
  refine Eq.trans ?_ ((h2 _).trans (Finset.sum_congr rfl fun k _ => h2 _)).symm
  rw [eq_comm, ← mul_right_inj' (four_ne_zero (α := ℝ)), ← h3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h1, Matrix.neg_apply, Matrix.mul_apply, Finset.sum_comm, Finset.mul_sum, neg_mul,
    Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Matrix.transpose_apply]
  ring

end Algebra

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [LindelofSpace W] [T2Space W] {K : Set W} {A : BifoldAtlas 4 (𝓡 4) W K} {g : BifoldMetric A}
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {J : ComplexField g}

section Frame

variable (g) in
/-- The matrix of the vectors of the frame in the coordinates. -/
private def frameCoordinates (y : Over A) : Matrix (Fin 4) (Fin 4) ℝ :=
  .of fun μ l => coordinates (overAtlas A) y.index y ((metricFrame g ho hA).cover.frame l y) μ

private theorem frameCoordinates_lift (x : Bifold A) :
    frameCoordinates g ho hA (lift x) = frameMatrix g (lift x) := by
  ext μ l
  have h1 := InvariantMetric.frame_carried (isIsometry_move g ho hA) l (lift x)
  have h2 : move (base (lift x : Over A)) =ᶠ[𝓝 (lift x)] id := base_lift x
  rw [proj_lift, h2.mfderiv_eq, mfderiv_id] at h1
  have h3 := coordinates_chartFrame (I := 𝓘(ℝ, Coord 4)) (overMetric g) (hA (liftIndex x).1)
    (mem_image_chart (lift x : Over A)) l
  rw [inv_index] at h3
  refine (congrArg (fun v : Coord 4 => v μ) ((congrArg (coordinates (overAtlas A) (liftIndex x)
    (lift x : Over A)) (h1.trans ?_)).trans h3))
  show InstantonKnot.Official.chartFrame (overMetric g)
    (InstantonKnot.Official.baseChart _ _ _ _) l _ = _
  rw [baseChart_over g hA]

/-- The frame at a point is the image of that at the chosen point. -/
private theorem exists_frameCoordinates_eq (J : ComplexField g) (y : Over A) :
    ∃ D : Matrix (Fin 4) (Fin 4) ℝ,
      frameCoordinates g ho hA y = D * frameMatrix g (lift (proj y)) ∧
      Dᵀ * g.gram y.index y.coord * D = g.gram (liftIndex (proj y)) (liftCoord (proj y)) ∧
      J.toFun y.index y.coord * D = D * J.toFun (liftIndex (proj y)) (liftCoord (proj y)) := by
  have hy := lift_mem_source y
  obtain ⟨U, ψ, hl, hU, hψ⟩ := exists_isLift_move hy
  have h0 := hψ _ hU
  rw [move_base] at hl hψ h0
  have h1 : ψ (liftCoord (proj y)) = y.coord := by
    have h2 := congrArg Over.coord h0.2
    rw [Over.mk_coord, move_base, Over.coord_mk (hl.2.2.1 hU)] at h2
    exact h2.symm
  refine ⟨jacobian ψ (liftCoord (proj y)), ?_, ?_, ?_⟩
  · rw [← frameCoordinates_lift ho hA]
    ext μ l
    have h2 := coordinates_mfderiv_move hy (move_base y) hl hU (fun x hx => (hψ x hx).2)
      ((metricFrame g ho hA).cover.frame l (lift (proj y)))
    have h3 : (mfderiv 𝓘(ℝ, Coord 4) 𝓘(ℝ, Coord 4) (move (base y)) (lift (proj y))
        ((metricFrame g ho hA).cover.frame l (lift (proj y))) : Coord 4) =
          (metricFrame g ho hA).cover.frame l y :=
      ((metricFrame g ho hA).mfderiv_frame l (isMatched_base y)).trans
        (congrArg (fun z : Over A => ((metricFrame g ho hA).cover.frame l z : Coord 4))
          (move_base y))
    rw [h3] at h2
    exact (congrArg (fun v : Coord 4 => v μ) h2).trans
      (congrFun (jacobian_mulVec ψ (liftCoord (proj y)) _) μ).symm
  · rw [← h1]
    exact g.gram_lift _ _ _ _ hl _ hU
  · rw [← h1]
    exact (J.comm_lift _ _ _ _ hl _ hU).symm

private theorem frameCoordinates_mul {w : Bifold A → PiLp 2 fun _ : Fin 3 => ℝ}
    (hw : ∀ x, J.toFun (liftIndex x) (liftCoord x) * frameMatrix g (lift x) =
      -(frameMatrix g (lift x) * productMatrix (fieldForm (w x)))) (y : Over A) :
    (frameCoordinates g ho hA y)ᵀ * g.gram y.index y.coord * frameCoordinates g ho hA y = 1 ∧
      J.toFun y.index y.coord * frameCoordinates g ho hA y =
        -(frameCoordinates g ho hA y * productMatrix (fieldForm (w (proj y)))) := by
  obtain ⟨D, h1, h2, h3⟩ := exists_frameCoordinates_eq ho hA J y
  rw [h1]
  constructor
  · rw [← transpose_frameMatrix_mul g (lift (proj y) : Over A), Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (g.gram _ _), ← Matrix.mul_assoc Dᵀ, ← Matrix.mul_assoc Dᵀ, h2]
  · rw [← Matrix.mul_assoc, h3, Matrix.mul_assoc, Matrix.mul_assoc]
    exact (congrArg (D * ·) (hw (proj y))).trans (Matrix.mul_neg _ _)

/-- The two-form is smooth. -/
private theorem isSmooth_fieldForm {w : Bifold A → PiLp 2 fun _ : Fin 3 => ℝ}
    (hw : ∀ x, J.toFun (liftIndex x) (liftCoord x) * frameMatrix g (lift x) =
      -(frameMatrix g (lift x) * productMatrix (fieldForm (w x)))) :
    (MetricBundle.trivial (metricFrame g ho hA) ℝ).values.IsSmooth fun x => fieldForm (w x) := by
  let T := (metricFrame g ho hA).cover
  let F := InstantonKnot.MetricBundle.trivial T ℝ
  have hQ : InstantonKnot.IsParallelPairing F.forms F.forms F.values realMul :=
    (isParallelSymbol_iff.1 F.isParallelSymbol_valueSymbol).comp_pairing
      F.isParallelPairing_smul.forms.flip.forms.flip
  have hc (μ : Fin 4) : ContMDiff 𝓘(ℝ, Coord 4) 𝓘(ℝ) ∞ fun y : Over A => y.coord μ :=
    (EuclideanSpace.proj μ : Coord 4 →L[ℝ] ℝ).contMDiff.comp Over.contMDiff_coord
  have hf (μ ν : Fin 4) : ContMDiff 𝓘(ℝ, Coord 4) 𝓘(ℝ) ∞ fun y : Over A =>
      -4⁻¹ * (g.gram y.index y.coord * J.toFun y.index y.coord) μ ν := fun y => by
    have h1 : ContDiffOn ℝ ∞ (fun z => -4⁻¹ * (g.gram y.index z * J.toFun y.index z) μ ν)
        (A.domain y.index) := by
      refine contDiffOn_const.mul ?_
      simp only [Matrix.mul_apply]
      exact ContDiffOn.sum fun k _ => (g.contDiffOn_gram _ μ k).mul (J.contDiffOn_toFun _ k ν)
    refine ((h1.contDiffAt ((A.isOpen_domain _).mem_nhds
      y.coord_mem)).contMDiffAt.comp y Over.contMDiff_coord.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(Over.isOpen_index_eq y.index).mem_nhds rfl] with z hz
    exact congrArg (fun i : charts A => -4⁻¹ * (g.gram i z.coord * J.toFun i z.coord) μ ν) hz
  have h1 (μ : Fin 4) (y : Over A) : WithLp.toLp 2 (fun l => frameCoordinates g ho hA y μ l) =
      F.gradient (fun y : Over A => y.coord μ) y := PiLp.ext fun l => by
    refine Eq.trans ?_ ((frameDeriv_clm_apply T.frame l
      (EuclideanSpace.proj μ : Coord 4 →L[ℝ] ℝ) (Over.contMDiff_coord.mdifferentiable (by simp)
        y)).symm.trans (InstantonKnot.MetricBundle.deriv_trivial _ _ _).symm)
    exact congrArg (fun v : Coord 4 => v μ) (coordinates_over y (T.frame l y))
  have h2 (μ : Fin 4) : F.forms.IsSmooth (F.gradient fun y : Over A => y.coord μ) :=
    InstantonKnot.MetricBundle.isSmooth_gradient
      (InstantonKnot.MetricBundle.isSmooth_trivial.2 (hc μ))
  refine (congrArg F.values.IsSmooth (funext fun y => PiLp.ext fun i => ?_)).mpr
    (InstantonKnot.MetricBundle.isSmooth_sum Finset.univ fun μ =>
      InstantonKnot.MetricBundle.isSmooth_sum Finset.univ fun ν =>
        (hQ.isSmooth (h2 ν) (h2 μ)).smul (hf μ ν))
  obtain ⟨h3, h4⟩ := frameCoordinates_mul ho hA hw y
  refine (eq_sum_realMul h3 h4 i).trans ?_
  simp only [h1, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]

end Frame

section Actions

variable {w : PiLp 2 fun _ : Fin 3 => ℝ} {x : Bifold A}
  (h : J.toFun (liftIndex x) (liftCoord x) * frameMatrix g (lift x) =
    -(frameMatrix g (lift x) * productMatrix (fieldForm w)))

include ho in
/-- The components of a one-form in the frame. -/
private theorem toForm_eq_sum (b : FrameOneForm A) (x : Bifold A) (l : Fin 4) : toForm g hA b x l =
    ∑ μ, frameMatrix g (lift x) μ l • spinValue (b (liftIndex x) (liftCoord x) μ) := by
  refine (toForm_apply g ho hA b x l).trans ((map_sum spinCLM _ _).trans
    (Finset.sum_congr rfl fun μ _ => (map_smul spinCLM _ _).trans (congrArg (· • _) ?_)))
  exact congrFun (congrFun (frameCoordinates_lift ho hA x) μ) l

include ho h in
private theorem toForm_oneFormI (u : FrameOneForm A) : toForm g hA (J.oneFormI u) x =
    -formProduct ℍ[ℝ] (fieldForm w) (toForm g hA u x) := by
  refine PiLp.ext fun l => ?_
  rw [PiLp.neg_apply, formProduct_apply]
  simp only [toForm_eq_sum ho hA]
  have h1 (μ : Fin 4) : spinValue (J.oneFormI u (liftIndex x) (liftCoord x) μ) =
      -∑ ν, J.toFun (liftIndex x) (liftCoord x) ν μ •
        spinValue (u (liftIndex x) (liftCoord x) ν) :=
    (map_neg spinCLM _).trans (congrArg Neg.neg ((map_sum spinCLM _ _).trans
      (Finset.sum_congr rfl fun ν _ => map_smul spinCLM _ _)))
  have h2 (ν : Fin 4) : ∑ μ, frameMatrix g (lift x) μ l * J.toFun (liftIndex x) (liftCoord x) ν μ =
      ∑ k, productMatrix (fieldForm w) l k * frameMatrix g (lift x) ν k := by
    have h3 := congrFun (congrFun h ν) l
    rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib] at h3
    refine (Finset.sum_congr rfl fun μ _ => mul_comm _ _).trans (h3.trans
      (Finset.sum_congr rfl fun k _ => ?_))
    rw [productMatrix_comm w l k]
    ring
  simp only [h1, smul_neg, Finset.smul_sum, smul_smul, Finset.sum_neg_distrib]
  refine congrArg Neg.neg (Finset.sum_comm.trans ((Finset.sum_congr rfl fun ν _ => ?_).trans
    Finset.sum_comm))
  rw [← Finset.sum_smul, ← Finset.sum_smul, h2]

/-- The values of a section and half a two-form on the vectors of the frame. -/
private def endValue (v : FrameZeroForm A × FrameTwoForm A) (x : Bifold A) : Fin 4 → End3 :=
  Fin.cons (v.1 (liftIndex x) (liftCoord x)) fun a =>
    rotated (frameMatrix g (lift x))ᵀ ((2 : ℝ)⁻¹ • v.2 (liftIndex x) (liftCoord x)) 0 a.succ +
      rotated (frameMatrix g (lift x))ᵀ ((2 : ℝ)⁻¹ • v.2 (liftIndex x) (liftCoord x)) (a + 1).succ
        (a + 2).succ

private theorem toValue_eq (v : FrameZeroForm A × FrameTwoForm A) (x : Bifold A) (l : Fin 4) :
    toValue g hA (v.1, (2 : ℝ)⁻¹ • v.2) x l = spinCLM (endValue (g := g) v x l) := by
  refine Fin.cases rfl (fun a => ?_) l
  show PropertyP.selfDual (fun j k => toTwoForm g hA ((2 : ℝ)⁻¹ • v.2) j k x) a = _
  rw [PropertyP.selfDual, toTwoForm_eq, toTwoForm_eq, ← map_add]
  rfl

private theorem map_endValue (c : End3 →ₗ[ℝ] ℝ) (v : FrameZeroForm A × FrameTwoForm A)
    (x : Bifold A) : (fun l => c (endValue (g := g) v x l)) = valueVector (c (v.1 (liftIndex x)
      (liftCoord x))) ((frameMatrix g (lift x))ᵀ * component c v.2 (liftIndex x) (liftCoord x) *
        frameMatrix g (lift x)) := by
  have h1 (j k : Fin 4) : c (rotated (frameMatrix g (lift x))ᵀ
      ((2 : ℝ)⁻¹ • v.2 (liftIndex x) (liftCoord x)) j k) = ((frameMatrix g (lift x))ᵀ *
        component c v.2 (liftIndex x) (liftCoord x) * frameMatrix g (lift x)) j k / 2 := by
    simp only [rotated, component, map_sum, map_smul, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul, Finset.sum_div, Pi.smul_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  funext l
  refine Fin.cases rfl (fun a => ?_) l
  refine (map_add c _ _).trans ?_
  rw [h1, h1]
  fin_cases a <;> simp [valueVector] <;> ring

include h in
private theorem toValue_valueI {v : FrameZeroForm A × FrameTwoForm A}
    (hv : ∀ i, ∀ z ∈ A.domain i, ∀ μ ν, selfDual g v.2 i z μ ν = v.2 i z μ ν) :
    toValue g hA ((J.valueI v).1, (2 : ℝ)⁻¹ • (J.valueI v).2) x =
      -formProduct ℍ[ℝ] (fieldForm w) (toValue g hA (v.1, (2 : ℝ)⁻¹ • v.2) x) := by
  have h1 (c : End3 →ₗ[ℝ] ℝ) : (component c v.2 (liftIndex x) (liftCoord x))ᵀ =
      -component c v.2 (liftIndex x) (liftCoord x) := by
    have h2 : component c v.2 (liftIndex x) (liftCoord x) = hodge (g.gram (liftIndex x)
        (liftCoord x)) (component c v.2 (liftIndex x) (liftCoord x)) := by
      refine Matrix.ext fun μ ν => ?_
      have h3 : c (selfDual g v.2 (liftIndex x) (liftCoord x) μ ν) = _ :=
        congrFun (congrFun (component_selfDual c v.2) μ) ν
      rw [hv _ _ (Over.coord_mem (lift x : Over A)), Matrix.smul_apply, Matrix.add_apply,
        smul_eq_mul] at h3
      change component c v.2 (liftIndex x) (liftCoord x) μ ν = _ at h3
      linarith
    rw [h2]
    exact transpose_hodge _ _
  have h2 (l : Fin 4) : endValue (g := g) (J.valueI v) x l =
      -∑ k, productMatrix (fieldForm w) l k • endValue (g := g) v x k := by
    refine end3_ext fun c => ?_
    have h3 := congrFun (map_endValue (g := g) c (J.valueI v) x) l
    rw [map_valueI_fst, component_valueI_snd, valueVector_value (transpose_frameMatrix_mul g _) h
      (h1 c), ← map_endValue] at h3
    refine h3.trans ?_
    rw [map_neg, map_sum]
    refine congrArg Neg.neg ?_
    show ∑ k, productMatrix (fieldForm w) l k * c (endValue (g := g) v x k) = _
    exact Finset.sum_congr rfl fun k _ => (map_smul c (productMatrix (fieldForm w) l k)
      (endValue (g := g) v x k)).symm
  refine PiLp.ext fun l => ?_
  rw [PiLp.neg_apply, formProduct_apply, toValue_eq, h2, map_neg, map_sum]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ => ?_)
  rw [map_smul, toValue_eq]

end Actions

variable (J) in
/-- **The almost complex structure is a self-dual two-form** of length one. -/
theorem exists_fieldForm : ∃ w : Bifold A → PiLp 2 fun _ : Fin 3 => ℝ,
    ((MetricBundle.trivial (metricFrame g ho hA) ℝ).values.IsSmooth fun x => fieldForm (w x)) ∧
    ∀ x, ‖w x‖ = 1 ∧
      (∀ u : FrameOneForm A, toForm g hA (J.oneFormI u) x =
        -formProduct ℍ[ℝ] (fieldForm (w x)) (toForm g hA u x)) ∧
      ∀ v : FrameZeroForm A × FrameTwoForm A,
        (∀ i, ∀ z ∈ A.domain i, ∀ μ ν, selfDual g v.2 i z μ ν = v.2 i z μ ν) →
          toValue g hA ((J.valueI v).1, (2 : ℝ)⁻¹ • (J.valueI v).2) x =
            -formProduct ℍ[ℝ] (fieldForm (w x)) (toValue g hA (v.1, (2 : ℝ)⁻¹ • v.2) x) := by
  have h (x : Bifold A) := exists_mul_eq (J.square _ _ (Over.coord_mem (lift x : Over A)))
    (exists_adapted_at J (Over.coord_mem (lift x : Over A))).choose_spec
      (transpose_frameMatrix_mul g (lift x)) (det_frameMatrix_pos g (lift x))
  choose w hw hJ using h
  exact ⟨w, isSmooth_fieldForm ho hA hJ, fun x => ⟨hw x, toForm_oneFormI ho hA (hJ x),
    fun v hv => toValue_valueI hA (hJ x) hv⟩⟩

end FurtherProofs.Orbifold.Official
