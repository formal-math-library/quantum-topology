/-
Bordisms between bordisms as surfaces in a Hilbert space and as official bordisms with corners.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.UnorientedBiequivalence
import Canon.Lemmas.Links2.Proofs.ExtendedBordism.VerticalComposite

/-!
# Two-dimensional bordisms between bordisms

In the proofs a bordism `Canon.TwoBordism M N` between two bordisms of points is a surface in
`ℝ × ℝ × ℓ²`, with a height and a time.  Its part over a square of heights and times is an official
bordism with corners.  Every official bordism between the same bordisms is equivalent to one that
arises so, and two surfaces are equivalent exactly when the official bordisms are.  This holds for
oriented surfaces, with signs in `ℤˣ`, and for surfaces without orientation, with one sign.

## Main results

* `Published2.Links.ExtendedBordism.exists_equiv_orientedSquare`,
  `Published2.Links.ExtendedBordism.exists_equiv_square`: every official bordism arises.
* `Published2.Links.ExtendedBordism.equiv_orientedSquare_iff`,
  `Published2.Links.ExtendedBordism.equiv_square_iff`: equivalence.
* `Published2.Links.ExtendedBordism.twoCellEquiv_mk`,
  `Published2.Links.ExtendedBordism.unorientedTwoCellEquiv`: the classes.
-/

open Bridge.Bord2

noncomputable section

namespace Published2.Links.ExtendedBordism

section Oriented

variable {X Y : Canon.BordismPoints ℤˣ} {M N : Canon.MooreBordism X Y}

/-- **Equivalence of oriented surfaces.**  Two surfaces between oriented bordisms of points are
equivalent in the proofs exactly when they are equivalent as official bordisms with corners. -/
theorem equiv_orientedSquare_iff {S S' : Canon.TwoBordism M N} :
    (orientedSquare S).Equiv (orientedSquare S') ↔ S.IsEquivalent S' :=
  ⟨isEquivalent_of_equiv_orientedSquare, equiv_orientedSquare⟩

/-- The class of a surface goes to the class of the official bordism with corners. -/
theorem twoCellEquiv_mk (S : Canon.TwoBordism M N) :
    twoCellEquiv M N (Canon.TwoCell.mk S) = BordismB.TwoBordism.Class.mk (orientedSquare S) :=
  orientedSquareClass_mk S

/-- **Oriented surfaces.**  Every official bordism with corners between two oriented bordisms of
points is equivalent to a surface of the proofs. -/
theorem exists_equiv_orientedSquare
    (T : BordismB.TwoBordism (orientedSlab M) (orientedSlab N)) :
    ∃ S : Canon.TwoBordism M N, (orientedSquare S).Equiv T := by
  obtain ⟨x, hx⟩ := (twoCellEquiv M N).surjective (BordismB.TwoBordism.Class.mk T)
  obtain ⟨S, rfl⟩ := Canon.TwoCell.exists_rep x
  exact ⟨S, BordismB.TwoBordism.Class.mk_eq_mk_iff.1 ((twoCellEquiv_mk S).symm.trans hx)⟩

end Oriented

section Unoriented

variable {ε : Type} [InvolutiveNeg ε] [Unique ε] {X Y : Canon.BordismPoints ε}
  {M N : Canon.MooreBordism X Y}

/-- **Equivalence of surfaces without orientation.**  Two surfaces between bordisms of points are
equivalent in the proofs exactly when they are equivalent as official bordisms with corners. -/
theorem equiv_square_iff {S S' : Canon.TwoBordism M N} :
    (square S).Equiv (square S') ↔ S.IsEquivalent S' :=
  ⟨isEquivalent_of_equiv_square, equiv_square⟩

/-- The classes of surfaces without orientation are the official classes of unoriented bordisms with
corners. -/
def unorientedTwoCellEquiv (M N : Canon.MooreBordism X Y) :
    Canon.TwoCell M N ≃ Unoriented.BordismB.TwoBordism.Class (slab M) (slab N) :=
  Equiv.ofBijective squareClass ⟨squareClass_injective, squareClass_surjective M N⟩

/-- **Surfaces without orientation.**  Every official unoriented bordism with corners between two
bordisms of points is equivalent to a surface of the proofs. -/
theorem exists_equiv_square (T : Unoriented.BordismB.TwoBordism (slab M) (slab N)) :
    ∃ S : Canon.TwoBordism M N, (square S).Equiv T := by
  obtain ⟨x, hx⟩ := (unorientedTwoCellEquiv M N).surjective
    (Unoriented.BordismB.TwoBordism.Class.mk T)
  obtain ⟨S, rfl⟩ := Canon.TwoCell.exists_rep x
  exact ⟨S, Unoriented.BordismB.TwoBordism.Class.mk_eq_mk_iff.1 hx⟩

end Unoriented

end Published2.Links.ExtendedBordism
