import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Part
import Canon.Lemmas.HeegaardFloer.PointModel
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic

/-!
# Parts and classes

Every class of discs between generators of a diagram with one basepoint has an index and a
multiplicity there, hence a degree: the part of a generator is made of those it is joined to.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.mem_part_iff`: membership.
-/

open scoped Manifold ContDiff

open Set Function HeegaardFloer FloerAnalysis HeegaardFloer.CurveFamily

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open _root_.FloerTheory.TorsionNonvanishing

/-- **A part consists of the generators joined by classes.** -/
theorem mem_part_iff {D : PointedDiagram} (hk : D.k = 1) {x y : D.Generator} :
    y ∈ part D x ↔ Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) := by
  refine ⟨fun ⟨_, φ, _⟩ => ⟨φ⟩, fun ⟨φ⟩ => ?_⟩
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ
  obtain ⟨f, hf⟩ := exists_isDomain φ
  exact ⟨_, φ, μ, fun i => f (D.w i), hμ, fun i => (hf (D.w i) (D.w_notMem i) _).2 rfl, rfl⟩

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

end
