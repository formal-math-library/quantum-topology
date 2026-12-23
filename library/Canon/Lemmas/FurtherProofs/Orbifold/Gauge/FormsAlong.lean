/-
Functions and forms along a map.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CoveredAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FormAlgebra

/-!
# Functions and forms along a map

Over a part of a slice let a bundle be that of the functions and one-forms, and over a part of an
orbifold of dimension four that of the functions and self-dual two-forms.  These bundles correspond
along every map of the cylinder which keeps the orientation.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.isCoveredAt_of_forms`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I' M] {T : MetricFrame I X 3} {F : QuaternionBundle T}
  {R : MetricFrame I' M 4} {G : QuaternionBundle R}

/-- **Functions and forms along a map**: if `F` is the bundle of the functions and one-forms near a
point of the slice, and `G` that of the functions and self-dual two-forms near its image, they
correspond along the map. -/
theorem isCoveredAt_of_forms {A : Set X} {hA : IsOpen A} {V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hV : F.IsCovered T.formAlgebra.toMetricBundle (.ofSet A hA) V)
    {c : OpenPartialHomeomorph (ℝ × X) M} (hc : T.cylinder.IsPositive R c)
    {U : ℝ × X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : T.cylinder.selfDualAlgebra.IsCovered R.selfDualAlgebra.toMetricBundle c U)
    {W : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {p : ℝ × X} (hp : p ∈ c.source) (hpA : p.2 ∈ A)
    (hW : R.selfDualAlgebra.toMetricBundle.IsCoveredAt G.toMetricBundle id W (c p)) :
    F.cylinder.toMetricBundle.IsCoveredAt G.toMetricBundle c
      (fun z => ((V z.2).trans (U z)).trans (W (c z))) p := by
  have h1 : F.toMetricBundle.IsCoveredAt T.formAlgebra.toMetricBundle id V p.2 :=
    hV.isCoveredAt ((MetricBundle.AgreesAlong.refl F.toMetricBundle).of_eqOn
      (j' := .ofSet A hA) (subset_univ A) fun _ _ => rfl).isPositive hpA
  have h2 := T.agreesAlong_cylinder.isCovered.isCoveredAt T.agreesAlong_cylinder.isPositive
    (mem_univ p)
  exact hW.trans (((hU.isCoveredAt hc hp).trans h2 rfl).trans (h1.prodMap p.1) rfl) rfl

end FurtherProofs.Orbifold.QuaternionBundle
