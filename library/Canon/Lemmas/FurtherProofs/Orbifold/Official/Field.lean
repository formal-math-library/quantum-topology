/-
The complex structure of a unit vector field of a bifold on pairs of forms.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.PairForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.FieldMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Series
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Hessian

/-!
# The complex structure of a unit vector field of a bifold

A unit vector field of a bifold of dimension three acts on the pairs of a section and a one-form by
left multiplication.  The components of the field in the frames of the metric are a smooth one-form
of length one on the orbifold.  So on the smooth pairs over the orbifold the complex structure is
the left multiplication by this one-form.

## Main definition

* `FurtherProofs.Orbifold.Official.fieldValue`: the components of the field.

## Main results

* `FurtherProofs.Orbifold.Official.eq_smul_fieldValue`: the components of multiples of the field.
* `FurtherProofs.Orbifold.Official.sum_fieldValue_sq`: they form a unit vector.
* `FurtherProofs.Orbifold.Official.isSmooth_fieldValue`: they are a smooth one-form.
* `FurtherProofs.Orbifold.Official.toPair_pairI`: the complex structure.
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set Manifold InstantonWeb GaugeAnalysis
open FarTopology.Excision (OrbifoldField)
open FarTopology.Excision.ParallelFrame (spinCLM)
open GaugeAnalysis.BifoldCone (jacobian_mulVec)
open GaugeAnalysis.TwistedOrientation (contDiffOn_flat)
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.InstantonKnot (fieldMap)
open FurtherProofs.InstantonKnot.Official (chartFrame column coordinates coordinates_chartFrame
  root root_mul_root transpose_root)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M] {K : Set M}
  {A : BifoldAtlas 3 I M K} {g : BifoldMetric A}

/-- The product of the field and a tangent vector of the manifold over the bifold. -/
private def dot (ξ : OrbifoldField g) (y : Over A) (v : Coord 3) : ℝ :=
  ⇑(coordinates (overAtlas A) y.index y v) ⬝ᵥ g.gram y.index y.coord *ᵥ ⇑(ξ.toFun y.index y.coord)

/-- The moves keep the field. -/
private theorem dot_move (ξ : OrbifoldField g) {m : Move 𝓘(ℝ, Coord 3) (Bifold A)} {y : Over A}
    (hy : y ∈ (move m).source) (v : Coord 3) :
    dot ξ (move m y) (mfderiv 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) (move m) y v) = dot ξ y v := by
  obtain ⟨U, ψ, hl, hU, hψ⟩ := exists_isLift_move hy
  have h1 := congrArg Over.coord (hψ _ hU).2
  rw [Over.mk_coord, Over.coord_mk (hl.2.2.1 hU)] at h1
  refine (congrArg (fun w : Coord 3 => ⇑w ⬝ᵥ _) (coordinates_mfderiv_move hy rfl hl hU
    (fun x hx => (hψ x hx).2) v)).trans ?_
  rw [h1, ← ξ.fderiv_lift _ _ _ _ hl _ hU, ← jacobian_mulVec, ← jacobian_mulVec, dot,
    ← g.gram_lift _ _ _ _ hl _ hU]
  simp only [← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec _ (jacobian _ _)ᵀ, Matrix.vecMul_transpose]

variable (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) (ξ : OrbifoldField g)

variable (g) in
/-- The matrix of the frame at the chosen point over a point of the bifold. -/
private def frameMatrix (p : Bifold A) : Matrix (Fin 3) (Fin 3) ℝ :=
  root (overMetric g) (Over.index (lift p)) (Over.coord (lift p))

private theorem transpose_frameMatrix (p : Bifold A) : (frameMatrix g p)ᵀ = frameMatrix g p :=
  transpose_root (overMetric g) (Over.coord_mem (lift p))

private theorem frameMatrix_mul_self (p : Bifold A) : frameMatrix g p * frameMatrix g p =
    (g.gram (Over.index (lift p)) (Over.coord (lift p)))⁻¹ :=
  root_mul_root (overMetric g) (Over.coord_mem (lift p))

/-- The frame in the coordinates of the chart. -/
private theorem coordinates_frame (y : Over A) (j : Fin 3) :
    coordinates (overAtlas A) y.index y ((overFrame g hA).frame j y) =
      column (overMetric g) y.index j y.coord := by
  have h1 : (overFrame g hA).frame j y =
      chartFrame (I := 𝓘(ℝ, Coord 3)) (overMetric g) y.index j y :=
    congrArg (fun i => chartFrame (I := 𝓘(ℝ, Coord 3)) (overMetric g) i j y) (baseChart_over g hA y)
  rw [h1, coordinates_chartFrame (overMetric g) (hA _) (mem_image_chart y), inv_index]

/-- The components of the field in the frame. -/
def fieldValue (p : Bifold A) (j : Fin 3) : ℝ :=
  dot ξ (lift p) ((overFrame g hA).frame j (lift p))

private theorem fieldValue_eq (p : Bifold A) : fieldValue hA ξ p =
    frameMatrix g p *ᵥ g.gram (Over.index (lift p)) (Over.coord (lift p)) *ᵥ
      ⇑(ξ.toFun (Over.index (lift p)) (Over.coord (lift p))) := by
  rw [← transpose_frameMatrix]
  exact funext fun j => congrArg (fun v : Coord 3 => ⇑v ⬝ᵥ _) (coordinates_frame hA (lift p) j)

/-- The field in terms of its components. -/
private theorem frameMatrix_mulVec (p : Bifold A) : frameMatrix g p *ᵥ fieldValue hA ξ p =
    ⇑(ξ.toFun (Over.index (lift p)) (Over.coord (lift p))) := by
  have hx := Over.coord_mem (lift p : Over A)
  rw [fieldValue_eq, Matrix.mulVec_mulVec, frameMatrix_mul_self, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (g.posDef_gram _ _ hx).det_pos.ne'.isUnit, Matrix.one_mulVec]

/-- The components of a multiple of the field in the frame of the orbifold. -/
theorem eq_smul_fieldValue {p : Bifold A} {b : Fin 3 → ℝ} {s : ℝ}
    (h : mfderiv 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) Over.coord (lift p)
      (∑ j, b j • (metricFrame g ho hA).cover.frame j (lift p)) =
        s • ξ.toFun (Over.index (lift p)) (Over.coord (lift p))) :
    b = s • fieldValue hA ξ p := by
  have h0 (j : Fin 3) : (metricFrame g ho hA).cover.frame j (lift p) =
      (overFrame g hA).frame j (lift p) := by
    have h1 := InvariantMetric.spin_base_lift (isIsometry_move g ho hA) p
    have h2 : ∑ l, (1 : Matrix (Fin 3) (Fin 3) ℝ) j l • (overFrame g hA).frame l (lift p) =
        (overFrame g hA).frame j (lift p) := by simp [Matrix.one_apply]
    rw [← h1] at h2
    exact h2
  have h1 := (coordinates_over (lift p) _).trans h
  have h2 : coordinates (overAtlas A) (Over.index (lift p)) (lift p)
      (∑ j, b j • (metricFrame g ho hA).cover.frame j (lift p)) =
        ∑ j, b j • column (overMetric g) (Over.index (lift p)) j (Over.coord (lift p)) :=
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans
      (congrArg (b j • ·) ((congrArg _ (h0 j)).trans (coordinates_frame hA (lift p) j))))
  have h3 : frameMatrix g p *ᵥ b = frameMatrix g p *ᵥ (s • fieldValue hA ξ p) := by
    rw [Matrix.mulVec_smul, frameMatrix_mulVec]
    refine Eq.trans ?_ (congrArg (fun v : Coord 3 => ⇑v) (h2.symm.trans h1))
    ext μ
    simp [Matrix.mulVec, dotProduct, frameMatrix, column, mul_comm]
  refine Matrix.mulVec_injective_of_isUnit (.of_mul_eq_one (frameMatrix g p *
    g.gram (Over.index (lift p)) (Over.coord (lift p))) ?_) h3
  rw [← Matrix.mul_assoc, frameMatrix_mul_self, Matrix.nonsing_inv_mul _
    (g.posDef_gram _ _ (Over.coord_mem (lift p))).det_pos.ne'.isUnit]

/-- The components form a unit vector. -/
theorem sum_fieldValue_sq (p : Bifold A) : ∑ j, fieldValue hA ξ p j ^ 2 = 1 := by
  have h : fieldValue hA ξ p ⬝ᵥ fieldValue hA ξ p = 1 := by
    conv_lhs => enter [1]; rw [fieldValue_eq]
    rw [← transpose_frameMatrix, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
      frameMatrix_mulVec, ← ξ.unit _ _ (Over.coord_mem (lift p))]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    ring
  simpa [dotProduct, sq] using h

/-- **The components of the field** are a smooth one-form. -/
theorem isSmooth_fieldValue : (MetricBundle.trivial (metricFrame g ho hA) ℝ).forms.IsSmooth
    fun p => WithLp.toLp 2 (fieldValue hA ξ p) := by
  let T := (metricFrame g ho hA).cover
  let F := InstantonKnot.MetricBundle.trivial T ℝ
  have hc (μ : Fin 3) : ContMDiff 𝓘(ℝ, Coord 3) 𝓘(ℝ) ∞ fun y : Over A => y.coord μ :=
    (EuclideanSpace.proj μ : Coord 3 →L[ℝ] ℝ).contMDiff.comp Over.contMDiff_coord
  have hf (μ : Fin 3) : ContMDiff 𝓘(ℝ, Coord 3) 𝓘(ℝ) ∞ fun y : Over A =>
      ξ.flat y.index y.coord μ := fun y => by
    refine (((contDiffOn_flat ξ _ μ).contDiffAt ((A.isOpen_domain _).mem_nhds
      y.coord_mem)).contMDiffAt.comp y Over.contMDiff_coord.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(Over.isOpen_index_eq y.index).mem_nhds rfl] with z hz
    exact congrArg (fun i : charts A => ξ.flat i z.coord μ) hz
  refine (congrArg F.forms.IsSmooth (funext fun y => PiLp.ext fun j => ?_)).mpr
    (InstantonKnot.MetricBundle.isSmooth_sum Finset.univ fun μ =>
      (InstantonKnot.MetricBundle.isSmooth_gradient
        (InstantonKnot.MetricBundle.isSmooth_trivial.2 (hc μ))).smul (hf μ))
  have h1 : dot ξ y (T.frame j y) = fieldValue hA ξ (proj y) j :=
    (congrArg₂ (dot ξ) (move_base y).symm (InvariantMetric.frame_carried (isIsometry_move g ho hA)
      j y)).trans (dot_move ξ (lift_mem_source y) _)
  have h2 (μ : Fin 3) : F.deriv j (fun y : Over A => y.coord μ) y =
      coordinates (overAtlas A) (Over.index y) y (T.frame j y) μ := by
    refine (InstantonKnot.MetricBundle.deriv_trivial _ _ _).trans ((frameDeriv_clm_apply T.frame j
      (EuclideanSpace.proj μ : Coord 3 →L[ℝ] ℝ) (Over.contMDiff_coord.mdifferentiable (by simp)
        y)).trans ?_)
    exact congrArg (fun v : Coord 3 => v μ) (coordinates_over y (T.frame j y)).symm
  refine h1.symm.trans ?_
  change ∑ μ, coordinates (overAtlas A) (Over.index y) y (T.frame j y) μ *
    ξ.flat (Over.index y) (Over.coord y) μ = _
  simp [h2, mul_comm, F]

/-- The components of a one-form in the frame. -/
private theorem toForm_eq_sum (b : FrameOneForm A) (p : Bifold A) (j : Fin 3) : toForm g hA b p j =
    ∑ μ, frameMatrix g p μ j • spinValue (b (Over.index (lift p : Over A)) (Over.coord (lift p))
      μ) := by
  have h := formValue_over (overForm b) (lift p) ((overFrame g hA).frame j (lift p))
  rw [coordinates_frame] at h
  exact (toForm_over g hA (overForm b) (lift p) j).trans ((congrArg spinCLM h).trans
    ((map_sum spinCLM _ _).trans (Finset.sum_congr rfl fun μ _ => map_smul spinCLM _ _)))

/-- The components of a two-form in the frame. -/
private theorem toTwoForm_eq_sum (β : FrameTwoForm A) (i j : Fin 3) (p : Bifold A) :
    toTwoForm g hA β i j p = ∑ μ, ∑ ν, (frameMatrix g p μ i * frameMatrix g p ν j) •
      spinValue (β (Over.index (lift p : Over A)) (Over.coord (lift p)) μ ν) := by
  have h := ConvexCharts.inv_spec (InstantonKnot.Official.mem_baseChart (I := 𝓘(ℝ, Coord 3))
    (overMetric g) (isOriented_overAtlas A) (fun i => hA i.1) (lift p))
  exact congrArg₂ (fun (k : charts A) x => ∑ μ, ∑ ν, (root (overMetric g) k x μ i *
    root (overMetric g) k x ν j) • spinValue (β k x μ ν))
      ((Over.index_mk _ _).symm.trans (congrArg Over.index h.2))
      ((Over.coord_mk h.1).symm.trans (congrArg Over.coord h.2))

private theorem sum_sum_smul_sub {V : Type*} [AddCommGroup V] [Module ℝ V] (a b f : Fin 3 → ℝ)
    (s : Fin 3 → V) : ∑ μ, ∑ ν, (a μ * b ν) • (f μ • s ν - f ν • s μ) =
      (∑ μ, a μ * f μ) • ∑ ν, b ν • s ν - (∑ ν, b ν * f ν) • ∑ μ, a μ • s μ := by
  simp only [Fin.sum_univ_three]
  module

/-- **The complex structure of a unit vector field.** -/
theorem toPair_pairI (u : FramePair A) (p : Bifold A) :
    (toPair g hA (ξ.pairI u) p).1 = fieldMap (fieldValue hA ξ p) (toPair g hA u p).1 := by
  change WithLp.toLp 2 (toSection (ξ.pairI u).1 p, toForm g hA (ξ.pairI u).2 p) =
    WithLp.toLp 2 (-∑ j, fieldValue hA ξ p j • toForm g hA u.2 p j, WithLp.toLp 2 fun i =>
      fieldValue hA ξ p i • toSection u.1 p + (fieldValue hA ξ p (i + 1) •
        toForm g hA u.2 p (i + 2) - fieldValue hA ξ p (i + 2) • toForm g hA u.2 p (i + 1)))
  have h1 (μ : Fin 3) := congrFun (frameMatrix_mulVec hA ξ p) μ
  have h2 (j : Fin 3) : fieldValue hA ξ p j =
      ∑ μ, frameMatrix g p μ j * ξ.flat (Over.index (lift p)) (Over.coord (lift p)) μ :=
    congrArg (fun v : Coord 3 => ⇑v ⬝ᵥ _) (coordinates_frame hA (lift p) j)
  have hf := toForm_eq_sum (g := g) hA u.2 p
  set k := Over.index (lift p : Over A)
  set x := Over.coord (lift p : Over A)
  set R := frameMatrix g p
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ (PiLp.ext fun i => ?_))
  · have h3 : toSection (ξ.pairI u).1 p = -∑ μ, ξ.toFun k x μ • spinValue (u.2 k x μ) := by
      refine (map_neg spinCLM _).trans (congrArg Neg.neg ((map_sum spinCLM _ _).trans ?_))
      exact Finset.sum_congr rfl fun μ _ => map_smul spinCLM _ _
    refine h3.trans (congrArg Neg.neg ?_)
    simp only [hf, ← h1, Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul,
      mul_comm (R _ _)]
    exact Finset.sum_comm
  · set β : FrameTwoForm A := fun j y α κ => ξ.flat j y α • u.2 j y κ - ξ.flat j y κ • u.2 j y α
    have hβ : ∀ i x μ ν, β i x ν μ = -β i x μ ν := fun i x μ ν => (neg_sub _ _).symm
    have h3 : toForm g hA (ξ.pairI u).2 p i =
        toForm g hA (fun i x μ => ξ.flat i x μ • u.1 i x) p i + toForm g hA (starTwo g β) p i :=
      congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i) (congrFun (toForm_add g hA _ _) p)
    have h4 (μ ν : Fin 3) : spinValue (β k x μ ν) =
        ξ.flat k x μ • spinValue (u.2 k x ν) - ξ.flat k x ν • spinValue (u.2 k x μ) :=
      (map_sub spinCLM _ _).trans (congrArg₂ (· - ·) (map_smul spinCLM _ _) (map_smul spinCLM _ _))
    refine h3.trans (congrArg₂ (· + ·) ?_ ((toForm_starTwo g hA hβ i p).trans
      ((toTwoForm_eq_sum hA β _ _ p).trans ?_)))
    · refine (toForm_eq_sum hA _ p i).trans (Eq.trans ?_ (congrArg (· • _) (h2 i)).symm)
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [mul_smul]
      exact congrArg _ (map_smul spinCLM _ _)
    · change ∑ μ, ∑ ν, (R μ (i + 1) * R ν (i + 2)) • spinValue (β k x μ ν) = _
      simp only [h2, h4, hf]
      exact sum_sum_smul_sub (fun μ => R μ (i + 1)) (fun μ => R μ (i + 2)) (ξ.flat k x)
        fun μ => spinValue (u.2 k x μ)

end FurtherProofs.Orbifold.Official
