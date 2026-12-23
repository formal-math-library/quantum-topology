import Canon.Bridge.Proofs.Braid.Group
import Canon.Lemmas.Braid.CoxeterBraidGroup
import Canon.Other.Proofs.Lemmas.Braid.Word.BandGenerator
import Canon.Topology.Knot.Braid.BandGenerator

/-!
# Band generators defined by recursion

`Canon.BraidGroup.natBand n s t` is defined by recursion on the upper position `t`, for all natural
numbers. For two positions `s < t` of `n` strands it is the band generator
`BraidGroup.bandGenerator` of Birman, Ko and Lee of the letter `(t, s)`, under the isomorphism of
the two braid groups that keeps the Artin generators.

## Main results

* `Published2.Links.BandGenerator.mulEquiv_bandGenerator`: the two agree for every band letter.
-/

namespace Published2.Links.BandGenerator

open Canon.BraidGroup (natGen natGen_of_lt natBand natBand_succ natBand_succ_self)

variable {n : ℕ}

/-- An isomorphism of the braid groups that keeps the Artin generators keeps the generators with a
natural number as index. -/
theorem mulEquiv_sigmaOfNat (e : BraidGroup n ≃* Canon.BraidGroup n)
    (he : ∀ i, e (BraidGroup.sigma i) = Canon.BraidGroup.σ i) (k : ℕ) :
    e (BraidGroup.sigmaOfNat k) = natGen n k := by
  unfold BraidGroup.sigmaOfNat Canon.BraidGroup.natGen
  split_ifs with h
  · exact he _
  · exact map_one e

/-- **The band generators agree.** For positions `s < t` of `n` strands the element defined by
recursion is the band generator of the letter `(t, s)`, under any isomorphism of the braid groups
that keeps the Artin generators. -/
theorem mulEquiv_bandGenerator (e : BraidGroup n ≃* Canon.BraidGroup n)
    (he : ∀ i, e (BraidGroup.sigma i) = Canon.BraidGroup.σ i) (a : BraidGroup.BandLetter n) :
    e (BraidGroup.bandGenerator a) = natBand n a.1.2 a.1.1 := by
  obtain ⟨⟨⟨t, ht⟩, ⟨s, hs⟩⟩, h⟩ := a
  obtain ⟨d, rfl⟩ : ∃ d, t = s + 1 + d := ⟨t - (s + 1), by simp [Fin.lt_def] at h; omega⟩
  have key : ∀ d, ((List.range d).map fun r => natGen n (s + d - r)).prod * natGen n s *
      ((List.range d).map fun r => natGen n (s + d - r)).prod⁻¹ = natBand n s (s + 1 + d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have h2 : (fun r => natGen n (s + (d + 1) - r)) ∘ Nat.succ = fun r => natGen n (s + d - r) :=
        funext fun r => congrArg (natGen n) (by simp only [Nat.succ_eq_add_one]; omega)
      rw [show s + 1 + (d + 1) = s + 1 + d + 1 from rfl, natBand_succ (by omega), ← ih,
        List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map, h2,
        show s + (d + 1) - 0 = s + 1 + d by omega]
      group
  rw [← key d]
  simp only [BraidGroup.bandGenerator, map_mul, map_inv, map_list_prod, List.map_map,
    Function.comp_def, mulEquiv_sigmaOfNat e he, show s + 1 + d - 1 = s + d by omega,
    Nat.add_sub_cancel_left]

/-- The element defined by recursion is the image of the band generator under the isomorphism of
the two braid groups of the library. -/
theorem natBand_eq (a : BraidGroup.BandLetter n) :
    natBand n a.1.2 a.1.1 = ((BraidGroup.artinEquiv n).trans (Bridge.Braid.groupEquiv n))
      (BraidGroup.bandGenerator a) :=
  (mulEquiv_bandGenerator _ (fun i => by simp) a).symm

end Published2.Links.BandGenerator
