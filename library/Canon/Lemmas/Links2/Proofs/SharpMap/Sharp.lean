/-
Sharp maps of simplicial sets in the proofs and the official ones.
-/
import Canon.CobordismProgram.Descent.Proofs.Sharp
import Canon.Lemmas.Links2.SharpMap
import Canon.Published2.SharpMap

/-!
# Sharp maps

The proofs ask of a sharp map that, over every simplex of the base, the fibre over a vertex includes
into the part over the simplex by a weak homotopy equivalence.  Officially a map is sharp if base
change along it keeps all weak homotopy equivalences.  Both conditions say the same.

## Main results

* `Published2.Links.SharpMap.isSharp_iff`: the two notions agree.
-/

universe u

namespace Published2.Links.SharpMap

open CategoryTheory CobordismProgram.Descent Simplicial

/-- **Sharp maps agree**, for all maps of simplicial sets. -/
theorem isSharp_iff {X B : SSet.{u}} (q : X ⟶ B) :
    CobordismProgram.Descent.IsSharp q ↔ Published2.SharpMap.IsSharp q := by
  have key : ∀ {n : ℕ} (b : Δ[n] ⟶ B) (v : Δ[0] ⟶ Δ[n]), HigherCat.IsWeakEquivalence
      ((Over.pullback q).map (Over.homMk v : Over.mk (v ≫ b) ⟶ Over.mk b)).left ↔
        HigherCat.IsWeakEquivalence (reindex v rfl q (a := b)) := fun b v =>
    SharpMap.isWeakEquivalence_baseChange_iff (Over.homMk v : Over.mk (v ≫ b) ⟶ Over.mk b)
      (isPullback b q) (isPullback_reindex v rfl q)
  constructor
  · intro h A' A w hw
    refine SharpMap.isWeakEquivalence_of_isPullback (fun n b v F T t ρ k r sq sq' => ?_) hw
      (IsPullback.of_hasPullback A.hom q).flip (SharpMap.isPullback_baseChange w q)
    exact (SharpMap.isWeakEquivalence_baseChange_iff
      (Over.homMk v : Over.mk (v ≫ b) ⟶ Over.mk b) sq sq').1 ((key b v).2 (h b v))
  · exact fun h n b v => (key b v).1 (h _ (HigherCat.isWeakEquivalence_of_homotopyInverse v _
      (vertex_homotopyInverse v).1 (vertex_homotopyInverse v).2))

end Published2.Links.SharpMap
