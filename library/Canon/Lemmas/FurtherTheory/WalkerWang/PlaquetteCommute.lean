/-
Any two plaquette terms of the half space commute.
-/
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.Crossing
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.OtherEnd
import Canon.Lemmas.FurtherTheory.WalkerWang.TwoLoops.Corners
import Canon.Lemmas.FurtherTheory.WalkerWang.TwoLoops.Product

/-!
# Plaquette terms commute

For every lattice of the half space, every theory and every braiding the loops of two different
plaquettes can be drawn without crossings on the graph of their nodes, so the two terms commute in
every volume that holds both.

## Main results

* `FurtherTheory.WalkerWang.commute_plaquetteTerm`: the plaquette terms commute.
-/

namespace FurtherTheory.WalkerWang

open HigherFusion.WalkerWang Quantum.Lattice

set_option synthInstance.maxSize 2000

variable {M : Type} [Fintype M] [DecidableEq M] {S : HalfSpaceLattice} {T : FusionTheory M}
  {B : T.Braiding} {P Q : Plaquette} {Λ : Finset Site}

/-- **Any two plaquette terms commute** in every volume that holds both. -/
theorem commute_plaquetteTerm (hP : plaquetteSites S P ⊆ Λ) (hQ : plaquetteSites S Q ⊆ Λ) :
    Commute (includeOp hP (plaquetteTerm S T B P)) (includeOp hQ (plaquetteTerm S T B Q)) := by
  by_cases hPQ : P = Q
  · subst hPQ
    exact Commute.refl _
  · obtain ⟨corner, hc⟩ := TwoLoops.exists_compatible (S := S) (pl := fun ℓ => cond ℓ Q P)
      (exists_disjoint_visitLoop hPQ) (edgeFirst_otherEnd hPQ)
    have hΛ : TwoLoops.Holds S (fun ℓ => cond ℓ Q P) Λ := fun ℓ => by
      cases ℓ
      · exact hP
      · exact hQ
    exact TwoLoops.commute_of_compatible hc hΛ

end FurtherTheory.WalkerWang
