import Canon.Braid.ArtinEndomorphism
import Canon.Bridge.Proofs.Braid.Group
import Canon.Other.Proofs.Lemmas.Braid.Artin.Action

/-!
# The braid group and Artin's action in two versions

`Braid.BraidGroup n` and `Canon.BraidGroup n` are both given by Artin's presentation. The relators
are the same words, and exactly one isomorphism keeps the Artin generators. The images of the free
generators that define `Canon.BraidGroup.artinAction` are the values of Artin's endomorphisms
`Braid.artinEndomorphism`, so the two actions on the free group correspond.

## Main results

* `Published2.Links.Braid.existsUnique_braidGroup_mulEquiv`: the two braid groups agree.
* `Published2.Links.Braid.artinEndomorphism_eq_lift_artinImage`: Artin's endomorphisms agree.
-/

namespace Published2.Links.Braid

variable {n : ℕ}

/-- Artin's relators are the same set of words in both versions of the braid group. -/
theorem braidRels_eq_artinRelators (n : ℕ) :
    Canon.braidRels n = _root_.Braid.artinRelators n :=
  rfl

/-- **The braid groups agree.** For every number `n` of strands there is exactly one isomorphism
from `Braid.BraidGroup n` to `Canon.BraidGroup n` that sends each Artin generator to the Artin
generator with the same index. -/
theorem existsUnique_braidGroup_mulEquiv (n : ℕ) :
    ∃! e : _root_.Braid.BraidGroup n ≃* Canon.BraidGroup n,
      ∀ i, e (_root_.Braid.BraidGroup.σ i) = Canon.BraidGroup.σ i := by
  refine ⟨Bridge.Braid.groupEquiv n, Bridge.Braid.groupEquiv_σ, fun e he => ?_⟩
  exact MulEquiv.toMonoidHom_injective (_root_.Braid.BraidGroup.hom_ext fun i =>
    (he i).trans (Bridge.Braid.groupEquiv_σ i).symm)

/-- **Artin's endomorphisms agree.** For every generator `i` of the braid group on `n` strands the
endomorphism `Braid.artinEndomorphism i` of the free group of rank `n` is the one that sends each
free generator `c` to `Canon.BraidGroup.artinImage i c`. -/
theorem artinEndomorphism_eq_lift_artinImage (i : Fin (n - 1)) :
    _root_.Braid.artinEndomorphism i = FreeGroup.lift (Canon.BraidGroup.artinImage i) :=
  rfl

/-- Artin's action of the braid group in the version of `Canon.BraidGroup` is the one in which
each generator acts by Artin's endomorphism of `Braid.artinEndomorphism`. -/
theorem artinAction_groupEquiv_σ (i : Fin (n - 1)) (x : FreeGroup (Fin n)) :
    Canon.BraidGroup.artinAction
        (Bridge.Braid.groupEquiv n (_root_.Braid.BraidGroup.σ i)) x =
      _root_.Braid.artinEndomorphism i x := by
  rw [Bridge.Braid.groupEquiv_σ, Canon.BraidGroup.artinAction_σ,
    artinEndomorphism_eq_lift_artinImage]
  rfl

end Published2.Links.Braid
