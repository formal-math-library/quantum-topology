/-
The unperturbed linearised operator over bifolds with cylindrical ends.
-/
import Canon.Lemmas.TopologicalTheories.Excision.ExtendForms
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.PointwiseDerivative
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsLinearSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FormFamilies

/-!
# The unperturbed operator over a bifold with ends

Over a bifold of dimension four with cylindrical ends the linearised equation of anti-self-duality
with gauge fixing has values which are sections and self-dual two-forms.  These are the values of
the linearised equation over the orbifold, if there is no perturbation.

## Main results

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_valueAt_eq`: values at a point.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_readValue_eq_deformation`: **the values
  of the unperturbed equation.**
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_operator_eq_deformation`: **the
  unperturbed operator.**
-/

open scoped Manifold ContDiff
open Set InstantonWeb
open FarTopology.Excision (selfDual valueAt)
open FarTopology.Excision.CobordismData (linearised.operator)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Official.BifoldEnds.Model

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {R : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W R} {κ : Type} {g : BifoldMetric A} {P : BifoldBundle A}
  {N : κ → BifoldSlice} {ε ρ : κ → ℝ} [LindelofSpace W] [T2Space W] {D : BifoldEnds g P N ε ρ}
  {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)} {S : ∀ e, SliceTerm (N e).quaternions}
  {δ : ℝ} (m : D.Model ho hA S δ)

/-- The values at a point and the components there. -/
theorem exists_valueAt_eq {i : A.Index} {z : Coord 4} (hz : z ∈ A.domain i) :
    ∃ (L : FormSpace →L[ℝ] End3 × (Fin 4 → Fin 4 → End3))
      (L' : End3 × (Fin 4 → Fin 4 → End3) →L[ℝ] FormSpace), ∀ v : SelfDualPair g P,
        valueAt v.1 i z = L (m.readValue v (A.chart i z)) ∧
          m.readValue v (A.chart i z) = L' (valueAt v.1 i z) := by
  obtain ⟨ψ, L, L', -, -, -, -, h⟩ := m.isReadAt_readValue hz
  obtain ⟨h1, h⟩ := h.self_of_nhds
  set k := m.frame.cover.index (OrbifoldSpace.lift (A.chart i z : Bifold A))
  have h2 (v : SelfDualPair g P) : m.bundle.values.cover.read k
      (m.readValue v ∘ OrbifoldSpace.proj) (ψ z) =
        m.bundle.values.cover.turn k (ψ z) (m.readValue v (A.chart i z)) :=
    congrArg (fun x => m.bundle.values.cover.turn k (ψ z) (m.readValue v x)) h1
  refine ⟨L z ∘L (m.bundle.values.cover.turn k (ψ z)).toContinuousLinearEquiv,
    (m.bundle.values.cover.turn k (ψ z)).symm.toContinuousLinearEquiv ∘L L' z, fun v => ⟨?_, ?_⟩⟩
  · exact (h v).1.trans (congrArg (L z) (h2 v))
  · exact (LinearIsometryEquiv.eq_symm_apply _).2 ((h2 v).symm.trans (h v).2)

variable {B u : FrameOneForm A} (hB : P.IsConnection B) (hu : P.IsOneForm u)
include hB hu

/-- **The values of the unperturbed equation** over the orbifold. -/
theorem exists_readValue_eq_deformation : ∃ v : SelfDualPair g P,
    m.readValue v = m.bundle.deformation (m.read (B - m.form)) (m.read u) ∧
      ∀ i, ∀ z ∈ A.domain i, covAdjoint g B u i z = v.1.1 i z ∧
        ∀ μ ν, selfDual g (covCurl B u) i z μ ν = v.1.2 i z μ ν := by
  have ha := m.isConnection_read (GaugeAnalysis.isOneForm_sub hB m.isConnection)
  have hb := m.isConnection_read hu
  obtain ⟨v, hv⟩ := m.exists_readValue_eq (MetricBundle.isSmooth_iff.2 fun x =>
    QuaternionBundle.isSmoothAt_deformation (ha.1.isSmoothAt x) (hb.1.isSmoothAt x))
      (QuaternionBundle.re_deformation_apply _ hb)
  refine ⟨v, hv, fun i z hz => ⟨?_, (m.deformation_read_succ_eq_iff hB hu v.2.2.1 v.2.2.2 hz).1
    fun a => by rw [hv]⟩⟩
  let w : SelfDualPair g P :=
    ⟨(fun i => (A.domain i).indicator (covAdjoint g B u i), v.1.2),
      isZeroForm_covAdjoint g ho hB hu, v.2.2⟩
  have hw : m.readValue w = m.readValue v := by
    refine funext fun x => PiLp.ext (Fin.cases ?_ fun a => ?_)
    · rw [hv, m.deformation_read hB hu, m.readValue_apply_zero, m.readValue_apply_zero]
      exact congrArg (fun q => -(m.turn x).symm (FarTopology.Excision.ParallelFrame.spinCLM q))
        (indicator_of_mem (Over.coord_mem (OrbifoldSpace.lift x)) _)
    · rw [m.readValue_apply_succ, m.readValue_apply_succ]
  obtain ⟨L, _, h⟩ := m.exists_valueAt_eq hz
  have h1 := (h w).1.trans ((congrArg L (congrFun hw (A.chart i z))).trans (h v).1.symm)
  exact (indicator_of_mem hz _).symm.trans (congrArg Prod.fst h1)

/-- **The unperturbed operator** on smooth one-forms is the linearised equation over the orbifold
without perturbation. -/
theorem exists_operator_eq_deformation : ∃ v : SelfDualPair g P,
    linearised.operator g B (fun _ => 0) u = (-v.1.1, v.1.2) ∧
      m.readValue v = m.bundle.deformation (m.read (B - m.form)) (m.read u) := by
  obtain ⟨v, hv, h1⟩ := m.exists_readValue_eq_deformation hB hu
  refine ⟨v, Prod.ext (funext₂ fun i z => ?_) (funext₂ fun i z => funext₂ fun μ ν => ?_), hv⟩
  · by_cases hz : z ∈ A.domain i
    · exact (if_pos hz).trans (congrArg Neg.neg (h1 i z hz).1)
    · exact (if_neg hz).trans ((congrArg Neg.neg (v.2.1.2.1 i z hz)).trans neg_zero).symm
  · by_cases hz : z ∈ A.domain i
    · refine (if_pos hz).trans ((congrArg₂ (· + ·) ((h1 i z hz).2 μ ν) ?_).trans (add_zero _))
      exact deriv_const _ _
    · exact (if_neg hz).trans (congrFun₂ (v.2.2.1.2.1 i z hz) μ ν).symm

end FurtherProofs.Orbifold.Official.BifoldEnds.Model
