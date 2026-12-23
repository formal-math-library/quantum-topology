import Canon.Bridge.Proofs.Braid.Pure
import Canon.Lemmas.BraidGroup.BandGenerator
import Canon.Other.Proofs.Braid.PositiveMonoid
import Canon.Topology.Knot.Braid.PositiveMonoid
import Canon.Topology.Knot.Braid.PureBraid

/-!
# The braid groups, pure braids and positive braids of the proofs

Some proofs about braids use a presentation of the braid group of their own,
`Canon.BraidGroup n`. This file compares its generators, the permutation of a braid, the pure braids
and the relations between positive words with the official notions.

## Main results

* `Published3.Links.exists_braidGroup_equiv_σ`: the generators correspond under an isomorphism of
  the two braid groups.
* `Published3.Links.braidGroup_toPerm_comp`: the permutation of a braid is the same on both sides.
* `Published3.Links.exists_braidGroup_equiv_map_pureBraidGroup`: the pure braid groups correspond
  under the isomorphism that matches the generators.
* `Published3.Links.positiveBraidRel_eq`: the relations between positive words are the same.
-/

namespace Published3.Links

/-- The two braid groups are isomorphic by an isomorphism that sends each official generator to
the generator with the same index, and no other homomorphism does so. -/
theorem exists_braidGroup_equiv_σ (n : ℕ) :
    ∃ e : Braid.BraidGroup n ≃* Canon.BraidGroup n,
      (∀ i, e (Braid.BraidGroup.σ i) = Canon.BraidGroup.σ i) ∧
        ∀ f : Braid.BraidGroup n →* Canon.BraidGroup n,
          (∀ i, f (Braid.BraidGroup.σ i) = Canon.BraidGroup.σ i) → f = e :=
  ⟨Bridge.Braid.groupEquiv n, Bridge.Braid.groupEquiv_σ, fun _ hf =>
    Braid.BraidGroup.hom_ext fun i => (hf i).trans (Bridge.Braid.groupEquiv_σ i).symm⟩

/-- Let `f` be the homomorphism between the two braid groups that matches the generators. Then a
braid and its image under `f` have the same permutation. -/
theorem braidGroup_toPerm_comp {n : ℕ} (f : Braid.BraidGroup n →* Canon.BraidGroup n)
    (hf : ∀ i, f (Braid.BraidGroup.σ i) = Canon.BraidGroup.σ i) :
    Canon.BraidGroup.toPerm.comp f = Braid.BraidGroup.toPerm n := by
  obtain rfl : f = (Bridge.Braid.groupEquiv n).toMonoidHom :=
    Braid.BraidGroup.hom_ext fun i => (hf i).trans (Bridge.Braid.groupEquiv_σ i).symm
  exact MonoidHom.ext Braid.toPerm_groupEquiv

/-- The braid group of the Coxeter matrix of type `A` is isomorphic to the braid group of the
proofs by an isomorphism that matches the generators. It carries the official pure braid group onto
the pure braid group of the proofs. -/
theorem exists_braidGroup_equiv_map_pureBraidGroup (n : ℕ) :
    ∃ e : BraidGroup n ≃* Canon.BraidGroup n,
      (∀ i, e (BraidGroup.sigma i) = Canon.BraidGroup.σ i) ∧
        (BraidGroup.pureBraidGroup n).map e.toMonoidHom = Canon.BraidGroup.pureBraidGroup n := by
  refine ⟨(BraidGroup.artinEquiv n).trans (Bridge.Braid.groupEquiv n), fun i => by simp, ?_⟩
  ext β
  rw [Subgroup.mem_map_equiv, BraidGroup.pureBraidGroup, Canon.BraidGroup.pureBraidGroup,
    MonoidHom.mem_ker, MonoidHom.mem_ker, ← BraidGroup.toPerm_artinEquiv, ← Braid.toPerm_groupEquiv,
    ← MulEquiv.trans_apply, MulEquiv.apply_symm_apply]

/-- The defining relations between positive words in Artin's generators are the same. -/
theorem positiveBraidRel_eq (n : ℕ) :
    Canon.PositiveBraidRel n = BraidGroup.ArtinRelation (n := n) := by
  ext a b
  constructor
  · rintro (h | h)
    exacts [.commute _ _ h, .braid _ _ h]
  · rintro (⟨i, j, h⟩ | ⟨i, j, h⟩)
    exacts [.comm h, .braid h]

end Published3.Links
