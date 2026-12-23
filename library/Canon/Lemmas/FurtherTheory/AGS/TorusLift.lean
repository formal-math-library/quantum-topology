import Canon.Lemmas.FurtherTheory.AGS.Lift
import Canon.Lemmas.FurtherTheory.AGS.TorusLoops

/-!
# Lifts on the torus

A loop of the torus is known up to homotopy by how often it turns in the two directions.  So an
automorphism of the free group on the loops of a fat graph of the torus lifts the linear
diffeomorphism of a matrix exactly when it fixes the element around the cilium and acts on the
turns of the loops by the matrix.

## Main definitions

* `DefectTQFT.AGS.loopTurns e i`: how often the loops turn in the direction `i`.

## Main results

* `DefectTQFT.AGS.isLift_flatSL_iff`: the lifts of a linear diffeomorphism.
-/

open Manifold (FlatTorus)
open FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.AGS

variable {o : Manifold.Orientation (𝓡 2) (FlatTorus 2)} (e : FatGraph (standardPattern 1) o)

/-- How often the loop of an element turns in the direction `i` on a fat graph of the torus. -/
def loopTurns (i : Fin 2) : FreeGroup (Fin (2 * 1)) →* Multiplicative ℤ :=
  (turnsHom _ i).comp ((Concat.map e.toMap rfl).comp (graphClassHom (standardPattern 1)))

variable {e}

/-- A homeomorphism that is linear in coordinates acts on the fundamental group as an automorphism
that acts so on the turns. -/
theorem isInducedAlong_torus_iff {f : FlatTorus 2 ≃ₜ FlatTorus 2} {B : Fin 2 → Fin 2 → ℤ}
    (hf : ∀ q i, f q i = B i 0 • q 0 + B i 1 • q 1) {ρ : MulAut (FreeGroup (Fin (2 * 1)))} :
    IsInducedAlong e.toMap f ρ ↔ ∀ w i, (loopTurns e i (ρ w)).toAdd =
      B i 0 * (loopTurns e 0 w).toAdd + B i 1 * (loopTurns e 1 w).toAdd := by
  have key := fun (x : FlatTorus 2) (c : Concat (FlatTorus 2) x) i =>
    turnsHom_map_linear (f : C(FlatTorus 2, FlatTorus 2)) B hf c i
  constructor
  · rintro ⟨q, hq⟩ w i
    have h := congrArg (fun c => (turnsHom _ i c).toAdd) (hq w)
    rw [turnsHom_basepointChange] at h
    exact h.trans (key _ _ i)
  · intro h
    have : PathConnectedSpace (FlatTorus 2) :=
      inferInstanceAs (PathConnectedSpace (UnitAddTorus (Fin 2)))
    let q := PathConnectedSpace.somePath (f (e.toMap (basePoint (standardPattern 1))))
      (e.toMap (basePoint (standardPattern 1)))
    refine ⟨q, fun w => injective_turnsHom _ (funext fun i =>
      Multiplicative.toAdd.injective ((h w i).trans ?_))⟩
    dsimp only
    rw [turnsHom_basepointChange]
    exact (key _ _ i).symm

/-- **The lifts of a linear diffeomorphism of the torus**: the automorphisms that fix the element
around the cilium and act on the turns by the matrix. -/
theorem isLift_flatSL_iff {e : FatGraph (standardPattern 1) (FlatTorus.orientation 2)}
    (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (ρ : MulAut (FreeGroup (Fin (2 * 1)))) :
    IsLift 1 0 e (Surface.flatSL A) ρ ↔ ρ (boundaryWord 1) = boundaryWord 1 ∧
      ∀ w i, (loopTurns e i (ρ w)).toAdd =
        A.1 i 0 * (loopTurns e 0 w).toAdd + A.1 i 1 * (loopTurns e 1 w).toAdd := by
  rw [isLift_zero_iff Surface.flatTorusClosedOriented.2]
  exact and_congr_right fun _ => isInducedAlong_torus_iff (flatSL_apply A)

end DefectTQFT.AGS
