/-
Half twists that lead an open book to the dual loops of another one.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Proofs.LoopPage

/-!
# Books that reach the loops of another book

Half twists lead from an open book with strips, made narrow, to one whose page contains the dual
loops of another open book.  Each of the old strips is crossed by one of the loops.

## Main definition

* `FurtherProofs.ContactClass.ReachesLoops`: the first book reaches the loops.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n d d' : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- Half twists lead from the open book with the strips `F`, made narrow, to one whose page contains
the loops `g` of another open book with the angle `π'`, moved by an isotopy that fixes `w`.  Every
strip `F k` is crossed by the moved loop `g (i k)`. -/
def ReachesLoops (o : Manifold.Orientation (𝓡 3) M) (T : Knot.Tube L) (π : M → ℂ) (δ : ℝ)
    (F : Fin d → ℝ × ℝ → M) (w : M) (π' : M → ℂ) (g : Fin d' → ℝ → M) : Prop :=
  ∃ (ε : ℝ) (ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (i : Fin d → Fin d'), ε ∈ Ioc 0 1 ∧
    Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧ (∀ t, ψ t w = w) ∧
    HasLoopBook o T π δ (fun k p => F k (p.1, ε * p.2)) w (fun l => ψ 1 ∘ g l)
      (fun y => -(π' ((ψ 1).symm y)).im) ∧
    ∀ k, ∃ u ∈ Icc (0 : ℝ) 1, ψ 1 (g (i k) u) = F k (1 / 2, 0)

end FurtherProofs.ContactClass

end
