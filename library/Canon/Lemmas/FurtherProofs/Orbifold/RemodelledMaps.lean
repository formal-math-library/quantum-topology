/-
Isomorphisms of bundles over orbifolds with other charts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Paste
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Positive
import Canon.Lemmas.FurtherProofs.Orbifold.Remodel

/-!
# Isomorphisms over another model

An orbifold has charts in each other model of the same dimension.  Isomorphisms of bundles do not
depend on the model.

## Main result

* `FurtherProofs.Orbifold.isPositive_isCovered_remodel`
-/

open Set Manifold
open scoped Manifold Quaternion

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {M' : Type*} [TopologicalSpace M'] [OrbifoldSpace I M']
  {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I M' n} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}

/-- **Isomorphic bundles** stay isomorphic over the other model. -/
theorem isPositive_isCovered_remodel (c : ModelChange I I') {i : OpenPartialHomeomorph M M'}
    {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hT : T.IsPositive T' i) (hV : F.IsCovered F'.toMetricBundle i V) :
    (T.remodel c).IsPositive (T'.remodel c) (i : OpenPartialHomeomorph (Remodel c M) _) ∧
      (F.remodel c).IsCovered (F'.remodel c).toMetricBundle
        (i : OpenPartialHomeomorph (Remodel c M) (Remodel c M')) V := by
  let j : OpenPartialHomeomorph M (Remodel c M) := .refl M
  let j' : OpenPartialHomeomorph M' (Remodel c M') := .refl M'
  have h1 := F.isIdentification_remodel c
  have h2 := F'.isIdentification_remodel c
  have h3 : (j.symm.trans i).trans j' = i :=
    OpenPartialHomeomorph.ext _ _ (fun _ => rfl) (fun _ => rfl)
      (Set.ext fun x => ⟨fun h => h.1.2, fun h => ⟨⟨trivial, h⟩, trivial⟩⟩)
  have h4 := (h1.toIsIdentification.isPositive.symm.trans hT).trans h2.toIsIdentification.isPositive
  have h5 := (h1.isCovered.symm.trans hV).trans h2.isCovered
  rw [h3] at h4 h5
  exact ⟨h4, h5⟩

end FurtherProofs.Orbifold
