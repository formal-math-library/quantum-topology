/-
Linear Lagrangians in complex symplectic vector spaces.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.CotangentForm
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LinearSubmanifold
import Canon.Lemmas.FurtherTheory.SkeinFloer.VolumeRoot

/-!
# Linear Lagrangians

## Main results

* `FurtherTheory.LagrangianFloer.exists_linearLagrangian`
-/

open Set Function FurtherTheory.SkeinFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

/-- **Linear Lagrangians**: a linear subspace of half the dimension on which a symplectic form
vanishes is a Lagrangian, with a spin structure. -/
theorem exists_linearLagrangian {n : ℕ} {s : (Coord n × Coord n) [⋀^Fin 2]→L[ℂ] ℂ}
    (hs : ∀ v, (∀ w, s ![v, w] = 0) → v = 0) {e : Coord n →L[ℂ] Coord n × Coord n}
    {r : Coord n × Coord n →L[ℂ] Coord n} (h : LeftInverse r e) (h0 : ∀ u v, s ![e u, e v] = 0) :
    ∃ L : SpinLagrangian (isHolomorphicSymplecticForm_const hs), L.carrier = range e ∧
      ∀ (x : L.carrier) (u : Coord n), (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n)
        (Subtype.val : L.carrier → Coord n × Coord n) x u : Coord n × Coord n) = e u := by
  obtain ⟨c, hM, hS, hd, η, hη⟩ := exists_linear_submanifold h
  refine ⟨⟨range e, hS, fun x v w => ?_, volumeRoot hη⟩, rfl, hd⟩
  exact (congrArg₂ (fun a b : Coord n × Coord n => s ![a, b]) (hd x v) (hd x w)).trans (h0 v w)

end FurtherTheory.LagrangianFloer

end
