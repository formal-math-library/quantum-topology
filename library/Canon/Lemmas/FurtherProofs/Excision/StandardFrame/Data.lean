/-
Charts of a 4-manifold with a metric and an almost complex structure, and their changes.
-/
import Canon.InstantonFloer.Webs.Bifold
import Canon.Lemmas.GaugeAnalysis.BifoldSigns
import Canon.Lemmas.GaugeAnalysis.WebCompactForm
import Canon.Lemmas.GaugeAnalysis.ExcisionCylinderDatum.TimedAtlas
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Charts with a metric and an almost complex structure

A chart of a manifold with the matrices of a metric and of an almost complex structure meets
another one at two points if a smooth map between neighbourhoods of the points lies over the
identity of the manifold and carries the matrices into each other.  This is an equivalence relation.

## Main definitions

* `FarTopology.Excision.FramedChart`: charts with two matrices.
* `FarTopology.Excision.FramedChart.Meets`: the relation.

## Main results

* `FarTopology.Excision.FramedChart.Meets.trans`, `FarTopology.Excision.FramedChart.Meets.symm`.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb GaugeAnalysis
open InstantonWeb.FlatModel (coord_ext)

noncomputable section

namespace FarTopology.Excision

/-- The Jacobian matrix of a smooth map is continuous. -/
theorem continuousOn_jacobian {n : ℕ} {U : Set (Coord n)} {ψ : Coord n → Coord n} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ ∞ ψ U) : ContinuousOn (jacobian ψ) U :=
  continuousOn_pi.2 fun ν => continuousOn_pi.2 fun _ =>
    (EuclideanSpace.proj ν).continuous.comp_continuousOn
      ((hψ.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const)

/-- A chart with the matrices of a metric and of an almost complex structure. -/
structure FramedChart (n : ℕ) (W : Type) where
  /-- The chart. -/
  chart : Coord n → W
  /-- The metric. -/
  gram : Coord n → Matrix (Fin n) (Fin n) ℝ
  /-- The almost complex structure. -/
  field : Coord n → Matrix (Fin n) (Fin n) ℝ

namespace FramedChart

variable {n : ℕ} {W : Type} {c d e : FramedChart n W} {ψ φ : Coord n → Coord n} {r x y z : Coord n}

/-- At the point `r` the map `ψ` is a change from `c` to `d` that keeps the almost complex
structure. -/
structure IsComplexChange (c d : FramedChart n W) (ψ : Coord n → Coord n) (r : Coord n) :
    Prop where
  contDiffAt : ContDiffAt ℝ ∞ ψ r
  chart_eq : d.chart (ψ r) = c.chart r
  field_eq : jacobian ψ r * c.field r = d.field (ψ r) * jacobian ψ r

/-- At the point `r` the map `ψ` is a change from `c` to `d` that keeps both structures. -/
structure IsChange (c d : FramedChart n W) (ψ : Coord n → Coord n) (r : Coord n) : Prop
    extends IsComplexChange c d ψ r where
  gram_eq : (jacobian ψ r)ᵀ * d.gram (ψ r) * jacobian ψ r = c.gram r

/-- Near the point `x` of `c` and the point `y` of `d` there is a change that keeps the almost
complex structure. -/
def MeetsComplex (c d : FramedChart n W) (x y : Coord n) : Prop :=
  ∃ ψ, ψ x = y ∧ ∀ᶠ r in 𝓝 x, c.IsComplexChange d ψ r

/-- Near the point `x` of `c` and the point `y` of `d` there is a change that keeps both
structures. -/
def Meets (c d : FramedChart n W) (x y : Coord n) : Prop :=
  ∃ ψ, ψ x = y ∧ ∀ᶠ r in 𝓝 x, c.IsChange d ψ r

theorem IsComplexChange.comp (h : d.IsComplexChange e φ (ψ r)) (h' : c.IsComplexChange d ψ r) :
    c.IsComplexChange e (φ ∘ ψ) r := by
  refine ⟨h.contDiffAt.comp r h'.contDiffAt, h.chart_eq.trans h'.chart_eq, ?_⟩
  rw [jacobian_comp (h.contDiffAt.differentiableAt (by simp))
      (h'.contDiffAt.differentiableAt (by simp)), Matrix.mul_assoc, h'.field_eq,
    ← Matrix.mul_assoc, h.field_eq, Matrix.mul_assoc]
  rfl

theorem IsChange.comp (h : d.IsChange e φ (ψ r)) (h' : c.IsChange d ψ r) :
    c.IsChange e (φ ∘ ψ) r := by
  refine ⟨h.toIsComplexChange.comp h'.toIsComplexChange, ?_⟩
  rw [jacobian_comp (h.contDiffAt.differentiableAt (by simp))
      (h'.contDiffAt.differentiableAt (by simp)), Matrix.transpose_mul, ← h'.gram_eq, ← h.gram_eq]
  simp only [Matrix.mul_assoc, Function.comp_apply]

theorem Meets.complex (h : c.Meets d x y) : c.MeetsComplex d x y :=
  h.imp fun _ h => ⟨h.1, h.2.mono fun _ h => h.toIsComplexChange⟩

theorem MeetsComplex.trans (h : c.MeetsComplex d x y) (h' : d.MeetsComplex e y z) :
    c.MeetsComplex e x z := by
  obtain ⟨ψ, rfl, hψ⟩ := h
  obtain ⟨φ, rfl, hφ⟩ := h'
  refine ⟨φ ∘ ψ, rfl, ?_⟩
  filter_upwards [hψ, hψ.self_of_nhds.contDiffAt.continuousAt.eventually hφ] with r h1 h2
  exact h2.comp h1

theorem Meets.refl (c : FramedChart n W) (x : Coord n) : c.Meets c x x :=
  ⟨id, rfl, Eventually.of_forall fun r => ⟨⟨contDiffAt_id, rfl, by simp [jacobian_id]⟩,
    by simp [jacobian_id]⟩⟩

theorem Meets.trans (h : c.Meets d x y) (h' : d.Meets e y z) : c.Meets e x z := by
  obtain ⟨ψ, rfl, hψ⟩ := h
  obtain ⟨φ, rfl, hφ⟩ := h'
  refine ⟨φ ∘ ψ, rfl, ?_⟩
  filter_upwards [hψ, hψ.self_of_nhds.contDiffAt.continuousAt.eventually hφ] with r h1 h2
  exact h2.comp h1

/-- The Jacobian matrix of a change is invertible. -/
theorem isUnit_jacobian_of_gram (h : c.IsChange d ψ r) (hc : (c.gram r).PosDef) :
    IsUnit (jacobian ψ r) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h0
  refine hc.det_pos.ne' ?_
  rw [← h.gram_eq, Matrix.det_mul, h0, mul_zero]

theorem Meets.symm (h : c.Meets d x y) (hc : ∀ᶠ r in 𝓝 x, (c.gram r).PosDef) : d.Meets c y x := by
  obtain ⟨ψ, rfl, hψ⟩ := h
  have hdet : ∀ {r}, c.IsChange d ψ r → (c.gram r).PosDef → (fderiv ℝ ψ r).det ≠ 0 := by
    intro r h1 h2
    have h3 := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_jacobian_of_gram h1 h2)
    rw [det_jacobian_eq_det_fderiv] at h3
    exact h3.ne_zero
  have hd : ∀ {r} (h1 : c.IsChange d ψ r) (h2 : (c.gram r).PosDef), HasFDerivAt ψ
      ((fderiv ℝ ψ r).toContinuousLinearEquivOfDetNeZero (hdet h1 h2) :
        Coord n →L[ℝ] Coord n) r := by
    intro r h1 h2
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (h1.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have h0 := hψ.self_of_nhds
  let Φ := h0.contDiffAt.toOpenPartialHomeomorph ψ (hd h0 hc.self_of_nhds) (by simp)
  have hx : x ∈ Φ.source := h0.contDiffAt.mem_toOpenPartialHomeomorph_source _ (by simp)
  have hxy : Φ.symm (ψ x) = x := Φ.left_inv hx
  refine ⟨Φ.symm, hxy, ?_⟩
  have hcont : Tendsto Φ.symm (𝓝 (ψ x)) (𝓝 x) := by
    have := (Φ.continuousAt_symm (Φ.map_source hx)).tendsto
    rwa [show Φ x = ψ x from rfl, hxy] at this
  filter_upwards [hcont.eventually (hψ.and hc), Φ.open_target.mem_nhds (Φ.map_source hx)]
    with s hs ht
  have hr : ψ (Φ.symm s) = s := Φ.right_inv ht
  have hs' := Φ.contDiffAt_symm ht (hd hs.1 hs.2) hs.1.contDiffAt
  have e : ψ ∘ Φ.symm =ᶠ[𝓝 s] id := by
    filter_upwards [Φ.open_target.mem_nhds ht] with q hq using Φ.right_inv hq
  have hj : jacobian ψ (Φ.symm s) * jacobian Φ.symm s = 1 := by
    rw [← jacobian_comp (hs.1.contDiffAt.differentiableAt (by simp))
      (hs'.differentiableAt (by simp)), ← jacobian_id s]
    simp only [jacobian, e.fderiv_eq]
  have hj' := mul_eq_one_comm.1 hj
  refine ⟨⟨hs', by rw [← hs.1.chart_eq, hr], ?_⟩, ?_⟩
  · have h5 := hs.1.field_eq
    rw [hr] at h5
    calc jacobian Φ.symm s * d.field s
        = jacobian Φ.symm s * (d.field s * jacobian ψ (Φ.symm s)) * jacobian Φ.symm s := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hj, Matrix.mul_one]
      _ = c.field (Φ.symm s) * jacobian Φ.symm s := by
          rw [← h5, ← Matrix.mul_assoc, hj', Matrix.one_mul]
  · rw [← hs.1.gram_eq, hr, Matrix.mul_assoc, Matrix.mul_assoc, hj, Matrix.mul_one,
      ← Matrix.mul_assoc, ← Matrix.transpose_mul, hj, Matrix.transpose_one, Matrix.one_mul]

variable [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin n)) W]

/-- Where two charts meet, tangent vectors and their images under the almost complex structures are
the same in both. -/
theorem MeetsComplex.exists_mfderiv_eq (h : c.MeetsComplex d x y)
    (hd : MDifferentiableAt 𝓘(ℝ, Coord n) (𝓡 n) d.chart y) (v : Coord n) :
    ∃ w : Coord n, mfderiv 𝓘(ℝ, Coord n) (𝓡 n) c.chart x v =
        mfderiv 𝓘(ℝ, Coord n) (𝓡 n) d.chart y w ∧
      mfderiv 𝓘(ℝ, Coord n) (𝓡 n) c.chart x (WithLp.toLp 2 (c.field x *ᵥ fun μ => v μ)) =
        mfderiv 𝓘(ℝ, Coord n) (𝓡 n) d.chart y (WithLp.toLp 2 (d.field y *ᵥ fun μ => w μ)) := by
  obtain ⟨ψ, rfl, h⟩ := h
  have h0 := h.self_of_nhds
  have h1 := (hd.hasMFDerivAt.comp x
    (h0.contDiffAt.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq
      (f₁ := c.chart) (by filter_upwards [h] with r hr using hr.chart_eq.symm)
  refine ⟨fderiv ℝ ψ x v, DFunLike.congr_fun h1.mfderiv v,
    (DFunLike.congr_fun h1.mfderiv _).trans ?_⟩
  refine congrArg (mfderiv 𝓘(ℝ, Coord n) (𝓡 n) d.chart (ψ x)) (coord_ext fun ν => ?_)
  have h2 := congrFun (ExcisionCylinderDatum.jacobian_mulVec ψ x
    (WithLp.toLp 2 (c.field x *ᵥ fun μ => v μ))) ν
  refine h2.symm.trans ?_
  rw [Matrix.mulVec_mulVec, h0.field_eq, ← Matrix.mulVec_mulVec,
    ExcisionCylinderDatum.jacobian_mulVec]

end FramedChart

end FarTopology.Excision
