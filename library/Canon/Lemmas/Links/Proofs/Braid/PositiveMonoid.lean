import Canon.Bridge.Proofs.Braid.Group
import Canon.Lemmas.Braid.Positive
import Canon.Other.Proofs.Braid.PositiveMonoid

/-!
# The two presentations of the positive braid monoid

The library presents the positive braid monoid on `n` strands twice, by Artin's generators and
relations. The two monoids are isomorphic by an isomorphism that keeps the generators, the class of
every positive word and the comparison homomorphism to the braid group.

## Main definitions

* `Published.Links.PositiveBraidMonoid.monoidEquiv`: the isomorphism.

## Main results

* `Published.Links.PositiveBraidMonoid.monoidEquiv_σ`: it keeps the generators.
* `Published.Links.PositiveBraidMonoid.monoidEquiv_mk`: it keeps the classes of words.
* `Published.Links.PositiveBraidMonoid.toBraidGroup_monoidEquiv`: it keeps the map to the braid
  group.
-/

namespace Published.Links.PositiveBraidMonoid

variable {n : ℕ}

/-- The relation between positive words that presents `Canon.PositiveBraidMonoid` is the one that
presents `Braid.PositiveBraidMonoid`. -/
theorem positiveBraidRel_eq (n : ℕ) : Canon.PositiveBraidRel n = Braid.artinMonoidRel n := by
  refine funext₂ fun u v => propext ⟨?_, ?_⟩
  · rintro (h | h)
    · exact Or.inl ⟨_, _, h, rfl, rfl⟩
    · exact Or.inr ⟨_, _, h, rfl, rfl⟩
  · rintro (⟨i, j, h, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩)
    · exact .comm h
    · exact .braid h

/-- `Canon.PositiveBraidMonoid` and `Braid.PositiveBraidMonoid` are isomorphic monoids, for every
number of strands: the isomorphism keeps the class of every positive word. -/
def monoidEquiv (n : ℕ) : Canon.PositiveBraidMonoid n ≃* Braid.PositiveBraidMonoid n :=
  Con.congr (MulEquiv.refl _) (congrArg conGen (positiveBraidRel_eq n))

/-- The isomorphism `monoidEquiv` sends the class of a positive word to the class of the same
word. -/
@[simp]
theorem monoidEquiv_mk (w : FreeMonoid (Fin (n - 1))) :
    monoidEquiv n (PresentedMonoid.mk (Canon.PositiveBraidRel n) w) =
      Braid.PositiveBraidMonoid.mk n w :=
  rfl

/-- The generators `Canon.PositiveBraidMonoid.σ` and `Braid.PositiveBraidMonoid.σ` of the same index
correspond under the isomorphism `monoidEquiv`. -/
@[simp]
theorem monoidEquiv_σ (i : Fin (n - 1)) :
    monoidEquiv n (Canon.PositiveBraidMonoid.σ i) = Braid.PositiveBraidMonoid.σ i :=
  rfl

/-- The isomorphism `monoidEquiv` keeps the comparison homomorphism to the braid group, up to the
isomorphism `Bridge.Braid.groupEquiv` of the two braid groups that keeps the generators. -/
theorem toBraidGroup_monoidEquiv (x : Canon.PositiveBraidMonoid n) :
    Bridge.Braid.groupEquiv n (Braid.PositiveBraidMonoid.toBraidGroup n (monoidEquiv n x)) =
      Canon.PositiveBraidMonoid.toBraidGroup x :=
  DFunLike.congr_fun (PresentedMonoid.ext (Canon.PositiveBraidRel n)
    (φ := ((Bridge.Braid.groupEquiv n).toMonoidHom.comp
      (Braid.PositiveBraidMonoid.toBraidGroup n)).comp (monoidEquiv n).toMonoidHom)
    (ψ := Canon.PositiveBraidMonoid.toBraidGroup) fun i => by
      change Bridge.Braid.groupEquiv n (Braid.PositiveBraidMonoid.toBraidGroup n
        (Braid.PositiveBraidMonoid.σ i)) = Canon.PositiveBraidMonoid.toBraidGroup
          (Canon.PositiveBraidMonoid.σ i)
      simp) x

end Published.Links.PositiveBraidMonoid
