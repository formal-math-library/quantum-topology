/-
The space of solutions of a path of equations together with points at which conditions hold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.SolutionSpace
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.ValueFamily
import Mathlib.Geometry.Manifold.Metrizable

/-!
# The space of solutions with insertions

The solutions of a path of equations together with points at which the conditions of a family of
insertions hold form a space with an isometric action of the gauge transformations, which do not
move the points.

## Main definition

* `FurtherProofs.PropertyP.InsertionSpace he P A₀ hC`: the solutions with points.
-/

open scoped Manifold ContDiff Quaternion ENNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {ι κ Φ : Type*} [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {C : Insertions e G ι κ Φ} {n : ℕ} {F : ι → κ → Set M} {W : Λ → ι → κ → M → ℝ}
  {φ : Λ → ι → M → Φ}

/-- The solutions near `A₀` of the equations with the perturbations `P t`, together with points in
the domains at which the conditions of a family of insertions hold. -/
@[ext]
structure InsertionSpace (he : IsLocalFrameOn I E ∞ e univ) (P : Λ → Perturbation (I := I) e q)
    (A₀ : Fin 4 → M → ℍ[ℝ]) (hC : C.IsFamily n F W φ) where
  /-- The solution. -/
  solution : SolutionSpace he P A₀
  /-- The points. -/
  point : ι → M
  mem_domain (i : ι) : point i ∈ C.domain i
  value_eq_zero : (C.vary (W solution.time) (φ solution.time)).value q solution.form point = 0

namespace InsertionSpace

variable {he : IsLocalFrameOn I E ∞ e univ} {P : Λ → Perturbation (I := I) e q}
  {A₀ : Fin 4 → M → ℍ[ℝ]} {hC : C.IsFamily n F W φ}

section Metric

variable [SigmaCompactSpace M] [T2Space M] [Fintype ι]

/-- The distance of the solutions and of the points. -/
instance : PseudoEMetricSpace (InsertionSpace he P A₀ hC) :=
  have := Manifold.metrizableSpace I M
  letI := TopologicalSpace.metrizableSpaceMetric M
  .induced (fun z => (z.solution, z.point)) inferInstance

theorem isInducing :
    Topology.IsInducing fun z : InsertionSpace he P A₀ hC => (z.solution, z.point) := ⟨rfl⟩

end Metric

variable [BoundarylessManifold I M] [ht : Fact (IsTwist e q)]

/-- Gauge transformations act on the solutions. -/
instance : MulAction (nearGauge e q A₀) (InsertionSpace he P A₀ hC) where
  smul g z :=
    { solution := g • z.solution
      point := z.point
      mem_domain := z.mem_domain
      value_eq_zero := hC.value_gaugeTransform_eq_zero ht.out he z.solution.isSolution.isConnection
        (g⁻¹).2.1 z.value_eq_zero }
  one_smul z := InsertionSpace.ext (one_smul _ z.solution) rfl
  mul_smul g h z := InsertionSpace.ext (mul_smul g h z.solution) rfl

@[simp]
theorem solution_smul (g : nearGauge e q A₀) (z : InsertionSpace he P A₀ hC) :
    (g • z).solution = g • z.solution := rfl

@[simp]
theorem point_smul (g : nearGauge e q A₀) (z : InsertionSpace he P A₀ hC) :
    (g • z).point = z.point := rfl

/-- The orbits are the classes of solutions with the same points. -/
theorem exists_smul_eq_iff {z w : InsertionSpace he P A₀ hC} :
    (∃ g : nearGauge e q A₀, g • z = w) ↔
      (∃ g : nearGauge e q A₀, g • z.solution = w.solution) ∧ z.point = w.point :=
  ⟨fun ⟨g, hg⟩ => ⟨⟨g, congrArg solution hg⟩, (point_smul g z).symm.trans (congrArg point hg)⟩,
    fun ⟨⟨g, hg⟩, h⟩ => ⟨g, InsertionSpace.ext hg h⟩⟩

variable [SigmaCompactSpace M] [T2Space M] [Fintype ι]

instance : IsIsometricSMul (nearGauge e q A₀) (InsertionSpace he P A₀ hC) where
  isometry_smul g z w := by
    have := Manifold.metrizableSpace I M
    let := TopologicalSpace.metrizableSpaceMetric M
    exact congrArg (max · (edist z.point w.point)) (edist_smul_left g z.solution w.solution)

end InsertionSpace

end FurtherProofs.PropertyP
