import Canon.Bridge.Proofs.Manifold3.TorusBundle.Necklace
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Links3.Proofs.Braid.SignedBand
import Canon.Published3.Braid.NecklaceBraid

/-!
# Necklace braids in two presentations

The proofs on torus bundles write the pure braid of a necklace of rings with squares of bands in
their own presentation of the braid group. It is the official necklace braid.

## Main results

* `Published3.Links.NecklaceBraid.groupEquiv_necklaceBraid`
-/

namespace Published3.Links.NecklaceBraid

/-- **Necklace braids.** The isomorphism of the presentations sends the official necklace braid to
the necklace braid of the proofs. -/
theorem groupEquiv_necklaceBraid (m : ℕ) (ε δ : ℤ) :
    Bridge.Braid.groupEquiv _ (necklaceBraid m ε δ) = Canon.BraidGroup.necklaceBraid m ε δ := by
  obtain rfl | hm := m.eq_zero_or_pos
  · have : Subsingleton (Braid.BraidGroup (2 * 0 + 1)) :=
      Braid.BraidGroup.subsingleton_of_le_one le_rfl
    exact (Bridge.Braid.groupEquiv _).symm.injective (Subsingleton.elim _ _)
  have h {s t : Fin (2 * m + 1)} (hst : s < t) (k : ℤ) :
      Bridge.Braid.groupEquiv _ (Braid.PureBraidGroup.A s t ^ k) =
        Canon.BraidGroup.natBand _ s t ^ (2 * k) := by
    rw [map_zpow, SignedBand.groupEquiv_A hst, zpow_mul, zpow_ofNat]
  have h1 : ((1 : Fin (2 * m + 1)) : ℕ) = 1 :=
    Nat.mod_eq_of_lt (show 1 < 2 * m + 1 by omega)
  have h01 : (0 : Fin (2 * m + 1)) < 1 := by rw [Fin.lt_def, h1]; exact Nat.one_pos
  have h1m : (1 : Fin (2 * m + 1)) < Fin.last (2 * m) := by
    rw [Fin.lt_def, h1, Fin.val_last]; omega
  have hr (k : ℕ) (f : ℕ → Canon.BraidGroup (2 * m + 1)) :
      (List.range k).map f = List.ofFn fun j : Fin k => f j :=
    List.ext_getElem (by simp) (by simp)
  rw [necklaceBraid, Canon.BraidGroup.necklaceBraid, map_mul, map_mul, map_list_prod,
    map_list_prod, map_mul, map_mul, h h01, h h1m, h h01, List.map_ofFn, List.map_ofFn, hr, hr]
  simp only [mul_neg, h1, Fin.val_zero, Fin.val_last]
  congr 4
  · exact funext fun j => h (Fin.lt_def.2 (Nat.lt_succ_self _)) ε
  · exact funext fun j => (h (Fin.lt_def.2 (Nat.lt_succ_self _)) (-ε)).trans (by rw [mul_neg])

end Published3.Links.NecklaceBraid
