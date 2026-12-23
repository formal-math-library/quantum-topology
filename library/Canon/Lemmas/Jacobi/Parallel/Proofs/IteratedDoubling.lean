/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Links3.Proofs.Jacobi.StrandCabling
import Canon.Lemmas.StrandChord.PullComp

/-!
# Parallel strands as iterated doublings

The map that replaces a strand by `n + 1` parallels is the map that replaces it by `n` parallels,
followed by the doubling of any of these.

## Main results

* `Jacobi.Strands.strandPull_comp`: cablings compose.
* `Jacobi.strandPull_parallelStrands`
-/

open Jacobi.Strands Jacobi.StrandResolution

namespace Jacobi

variable {k : Type*} [CommRing k]

/-- Cabling along `f` and then along `g` is cabling along the composite map of strands. -/
theorem Strands.strandPull_comp {S X Y : Type} [Fintype S] [DecidableEq S] [Fintype X]
    [DecidableEq X] [Fintype Y] [DecidableEq Y] (f : X → Option S) (g : Y → Option X) :
    (strandPull k g).comp (strandPull k f) = strandPull k fun c => (g c).bind f := by
  refine AlgHom.ext fun x => ?_
  obtain ⟨a, rfl⟩ := (downEquiv k S).surjective x
  exact (congrArg (strandPull k g) (downEquiv_pull f a).symm).trans ((downEquiv_pull g _).symm.trans
    ((congrArg (downEquiv k Y) (StrandChord.ChordAlgebra.pull_pull k f g a)).trans
      (downEquiv_pull _ a)))

/-- **The iterates of the doubling of a strand.**  Doubling any of `n` parallels of a strand, in all
ways of lifting its legs to the double, gives `n + 1` parallels. -/
theorem strandPull_parallelStrands {n : ℕ} (i : Fin n)
    (x : TangleSpace k fun _ : Unit => SiteKind.interval) :
    strandPull k (fun j : Fin (n + 1) => some (i.predAbove j)) (parallelStrands k n x) =
      parallelStrands k (n + 1) x := by
  rw [← Published3.Links.strandPull_eq_parallelStrands,
    ← Published3.Links.strandPull_eq_parallelStrands]
  exact DFunLike.congr_fun (strandPull_comp _ _) x

end Jacobi
