/-
The density of the charge over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Density
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Curvature

/-!
# The density of the charge over orbifolds

The density of the second Chern number of a connection over an orbifold is continuous and depends on
the connection near the point only.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.curvature_congr`: the curvature at a point.
* `FurtherProofs.Orbifold.QuaternionBundle.continuous_chargeDensity`: continuity.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- The curvature at a point depends on the connection near the point. -/
theorem curvature_congr {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
    {A B : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {x : X} (h : A =ᶠ[𝓝 x] B) (i j : Fin n) :
    F.curvature A i j x = F.curvature B i j x :=
  InstantonKnot.QuaternionBundle.curvature_congr (F := F.onCover) (A := A ∘ proj) (B := B ∘ proj)
    (eventually_lift (p := fun y => A y = B y) h) i j

variable {T : MetricFrame I X 4} {F : QuaternionBundle T} {A B : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}

/-- The density of the charge at a point depends on the connection near the point. -/
theorem chargeDensity_congr {x : X} (h : A =ᶠ[𝓝 x] B) :
    F.chargeDensity A x = F.chargeDensity B x := by
  simp only [chargeDensity, curvature_congr h]

/-- The density of the charge is continuous. -/
theorem continuous_chargeDensity [I.Boundaryless] (hA : F.IsConnection A) :
    Continuous (F.chargeDensity A) :=
  (isOpenQuotientMap_proj I X).isQuotientMap.continuous_iff.2 <|
    (InstantonKnot.QuaternionBundle.continuous_chargeDensity
      (isConnection_comp_proj_iff.2 hA)).congr fun y => chargeDensity_proj (hA.1.isDiffAt (proj y))

end FurtherProofs.Orbifold.QuaternionBundle
