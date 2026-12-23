/-
The band generators of Birman, Ko and Lee in the two presentations of the braid group.
-/
import Canon.Lemmas.SharedLemmasB.Proofs.PureBraids
import Canon.Other.Proofs.Braid.GarsideElement
import Canon.Topology.Knot.Braid.BandGenerator

/-!
# The band generators of the braid group agree

The band generators are defined in the braid group `BraidGroup n` of the Coxeter matrix of type `A`
and in the group `Canon.BraidGroup n` of Artin's presentation.  The isomorphism
`SharedLemmasB.braidGroupEquiv` between the two groups keeps the generators `σ_i`, and this file shows
that it keeps the band generators too.

## Main results

* `Published.Links.Braid.braidGroupEquiv_bandGenerator`: the band generators correspond.
-/

namespace Published.Links.Braid

variable {n : ℕ}

/-- The isomorphism of the braid groups sends the generator with a natural number as its index to
the generator with the same index. -/
theorem braidGroupEquiv_sigmaOfNat {k : ℕ} (hk : k < n - 1) :
    SharedLemmasB.braidGroupEquiv n (BraidGroup.sigmaOfNat k) = Canon.BraidGroup.σ ⟨k, hk⟩ := by
  rw [BraidGroup.sigmaOfNat, dif_pos hk, SharedLemmasB.braidGroupEquiv_sigma]

/-- `BraidGroup.bandGenerator` agrees with `Canon.BraidGroup.bandGenerator`: the isomorphism of the
two braid groups that keeps the generators `σ_i` sends the band generator of the strands `s < t` to
the band generator of the strands `s < t`. -/
theorem braidGroupEquiv_bandGenerator (s t : Fin n) (h : s < t) :
    SharedLemmasB.braidGroupEquiv n (BraidGroup.bandGenerator ⟨(t, s), h⟩) =
      Canon.BraidGroup.bandGenerator s t h := by
  have hw : SharedLemmasB.braidGroupEquiv n ((List.range (t.val - 1 - s.val)).map
      fun r => BraidGroup.sigmaOfNat (t.val - 1 - r)).prod =
      (List.ofFn fun k : Fin (t.val - s.val - 1) =>
        Canon.BraidGroup.σ (n := n) ⟨t.val - 1 - k, by omega⟩).prod := by
    rw [map_list_prod, List.map_map]
    congr 1
    refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
    simp only [List.length_ofFn] at h₂
    simp [braidGroupEquiv_sigmaOfNat (n := n) (k := t.val - 1 - i) (by omega)]
  rw [BraidGroup.bandGenerator, map_mul, map_mul, map_inv, hw,
    braidGroupEquiv_sigmaOfNat (show s.val < n - 1 by omega)]
  rfl

end Published.Links.Braid
