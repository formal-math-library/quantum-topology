/-
Connections of an orbifold on its regular part.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Density
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Curvature
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Sections

/-!
# Connections on the regular part

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsConnection.comp_val`: connections.
* `FurtherProofs.Orbifold.QuaternionBundle.curvature_comp_val`: their curvature.
-/

open scoped Quaternion Topology
open Filter

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace
open RegularPart (val sheetAt isSheet_sheetAt mem_source_sheetAt)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {F : QuaternionBundle T} {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- The restriction of a connection to the regular part. -/
theorem IsConnection.comp_val (hA : F.IsConnection A) : F.onRegular.IsConnection (A ∘ val) :=
  ⟨F.toMetricBundle.isBelow_onRegular.forms.isSmooth_comp hA.1, fun x i => hA.2 (val x) i⟩

/-- The curvature on the regular part. -/
theorem curvature_comp_val (hA : F.IsConnection A) (i j : Fin n) (x : RegularPart I X) :
    F.onRegular.curvature (A ∘ val) i j x = F.curvature A i j x.val := by
  have h1 : A ∘ val =ᶠ[𝓝 x] (A ∘ proj) ∘ sheetAt x := by
    filter_upwards [(sheetAt x).open_source.mem_nhds (mem_source_sheetAt x)] with y hy
    exact congrArg A (isSheet_sheetAt x y hy).symm
  rw [InstantonKnot.QuaternionBundle.curvature_congr h1]
  refine (InstantonKnot.QuaternionBundle.curvature_comp (F' := F.onRegular) (F := F.onCover)
    (F.toMetricBundle.isIdentification_sheet (isSheet_sheetAt x)) (mem_source_sheetAt x)
    ((hA.1.isDiffAt _).cover) i j).trans ?_
  rw [curvature_proj (hA.1.isDiffAt _), isSheet_sheetAt x x (mem_source_sheetAt x)]

end FurtherProofs.Orbifold.QuaternionBundle
