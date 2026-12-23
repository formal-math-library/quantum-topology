import Canon.Braid.ExponentSum
import Canon.Bridge.Proofs.Braid.Group
import Canon.Lemmas.Braid.CoxeterBraidGroup

/-!
# Braid words and exponent sums in the presentations of the braid group

The library holds the braid group on `n` strands as `Canon.BraidGroup n` and `Braid.BraidGroup n`,
both by Artin's presentation, and as `BraidGroup n`, the braid group of the Coxeter matrix of
type `A`. The isomorphisms that keep the generators carry the exponent sum of a braid, and the
braid of a word, to each other.

## Main definitions

* `Published.Links.Braid.coxeterEquiv`: the isomorphism from `BraidGroup n` to
  `Canon.BraidGroup n` that keeps the generators.

## Main results

* `Published.Links.Braid.exponentSum_groupEquiv`: the exponent sums agree.
* `Published.Links.Braid.coxeterEquiv_ofWord`: the braids of a word agree.
-/

namespace Published.Links.Braid

variable {n : ℕ}

/-- The exponent sum `Canon.BraidGroup.exponentSum` is the exponent sum
`Braid.BraidGroup.exponentSum`: the isomorphism `Bridge.Braid.groupEquiv` between the two braid
groups, which keeps the Artin generators, keeps the exponent sum of every braid. -/
theorem exponentSum_groupEquiv (β : _root_.Braid.BraidGroup n) :
    Canon.BraidGroup.exponentSum (Bridge.Braid.groupEquiv n β) =
      _root_.Braid.BraidGroup.exponentSum n β :=
  DFunLike.congr_fun
    (_root_.Braid.BraidGroup.hom_ext (φ := Canon.BraidGroup.exponentSum.comp
      (Bridge.Braid.groupEquiv n).toMonoidHom) fun i => by
        simp [_root_.Braid.BraidGroup.exponentSum]) β

/-- The isomorphism from the braid group of the Coxeter matrix of type `A` to the braid group of
Artin's presentation that sends each generator to the generator with the same index. -/
def coxeterEquiv (n : ℕ) : _root_.BraidGroup n ≃* Canon.BraidGroup n :=
  (_root_.BraidGroup.artinEquiv n).trans (Bridge.Braid.groupEquiv n)

/-- The isomorphism `coxeterEquiv` keeps the generators. -/
@[simp]
theorem coxeterEquiv_sigma (i : Fin (n - 1)) :
    coxeterEquiv n (_root_.BraidGroup.sigma i) = Canon.BraidGroup.σ i := by
  simp [coxeterEquiv]

/-- The braid `Canon.BraidGroup.ofWord` of a word is the braid `BraidGroup.ofWord` of the same
word: the isomorphism `coxeterEquiv` between the two braid groups, which keeps the generators,
carries one to the other. -/
theorem coxeterEquiv_ofWord (w : List (Fin (n - 1) × Bool)) :
    coxeterEquiv n (_root_.BraidGroup.ofWord n w) = Canon.BraidGroup.ofWord w := by
  rw [_root_.BraidGroup.ofWord, Canon.BraidGroup.ofWord, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun a _ => ?_)
  obtain ⟨i, b⟩ := a
  cases b <;> simp

end Published.Links.Braid
