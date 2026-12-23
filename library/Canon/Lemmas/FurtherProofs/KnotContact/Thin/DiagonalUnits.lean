import Canon.KnotContact.Augmentation
import Canon.KnotContact.StableTameIsomorphism
import Canon.Lemmas.NgDGA.IntegerTame
import Canon.Lemmas.NgDGA.KnotDifferential

/-!
# Scalings of the strands of a knot

The algebra of a braid that closes up to a knot depends on a scaling of its strands only through
the product of the units. So the framed knot algebra of a word comes from every scaling with the
product that the framing prescribes.

## Main results

* `KnotContact.isStableTameIsomorphic_braidGen`
-/

namespace KnotContact

variable {R : Type*} [CommRing R]

/-- The framed knot DGA of a word is the algebra of its braid with any scaling of the strands by
units that have the product prescribed by the framing. -/
theorem isStableTameIsomorphic_braidGen (lam μ U V : Rˣ) {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hw : IsKnotWord n w) {v : Fin n → Rˣ}
    (hv : ∏ i, v i = longitudeUnit lam μ U V n (Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))))) :
    IsStableTameIsomorphic NgDGA.Gen.deg
      (NgDGA.braidGen 1 (-(V * μ)) U (-μ) (Braid.BraidGroup.mk n (FreeGroup.mk w)) v)
      Generator.degree (differentialGen n lam μ U V w) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hw.1
  exact ((NgDGA.chainEquiv_braidGen_prod hw.2 (hv.trans (NgDGA.prod_firstScale _).symm)).trans
    (chainEquiv_differentialGen _ lam μ U V w)).stableEquiv.isStableTameIsomorphic

end KnotContact
