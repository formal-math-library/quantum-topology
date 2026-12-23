import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.Powers
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.QuiverAlgebras

/-!
# The algebra of an unfolded datum

The unfolded datum of a Cartan datum is that of a quiver, whose vertices are those of the fibres. A
multiset of vertices of the datum gives the multiset of the vertices of their fibres.

* `FurtherTheorems.CanonicalBasis.foldQuiver`: the quiver of the fibres.
* `FurtherTheorems.CanonicalBasis.foldMultiset`: the multiset of the fibres.
-/

namespace FurtherTheorems.CanonicalBasis

open QuantumGroup KLRAlgebra QuantumGroup.PositivityRoute

variable {I : Type} [LinearOrder I] (C : CartanDatum I)

/-- The quiver of the unfolded datum: its arrows go upwards. -/
abbrev foldQuiver : Quiver (FoldVertex C) := ⟨fun x y => Fin (arrows (unfold C) x y)⟩

/-- The number of arrows. -/
theorem card_foldQuiver (x y : FoldVertex C) :
    Nat.card ((foldQuiver C).Hom x y) = arrows (unfold C) x y := Nat.card_fin _

/-- The vertices of the unfolded datum have square `2`. -/
instance : Fact (∀ x, (unfold C).pairing x x = 2) := ⟨pairing_unfold_self C⟩

/-- The relations of the algebras of the unfolded datum are homogeneous. -/
instance : Fact (IsHomogeneous (unfold C).pairing (orientedDatum (k := ℝ) (foldQuiver C))) :=
  ⟨isHomogeneous_orientedDatum_pairing _ _ (unfold C) (fun x y _ => card_foldQuiver C x y)
    (pairing_unfold_self C) fun _ _ => rfl⟩

variable (N : Multiset I)

omit [LinearOrder I] in
/-- The letters of the fibres of the letters of a multiset. -/
def foldMultiset : Multiset (FoldVertex C) := N.bind fun i => fibre C i

/-- The weight of the multiset of fibres. -/
theorem seqWeight_foldMultiset :
    seqWeight (foldMultiset C N) = foldWeight C fun i => N.count i := by
  obtain ⟨w, rfl⟩ := Quot.exists_rep N
  have h : foldMultiset C (w : Multiset I) = (foldList C w : Multiset (FoldVertex C)) :=
    Multiset.coe_bind w fun i => fibre C i
  exact funext fun x => (congrArg (Multiset.count x) h).trans ((Multiset.coe_count _ _).trans
    ((count_foldList C w x).trans (Multiset.coe_count _ _).symm))

end FurtherTheorems.CanonicalBasis
