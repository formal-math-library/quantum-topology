/-
Every braid is a positive word followed by a negative word.
-/
import Canon.Lemmas.Braid.PositiveSubmonoid
import Canon.Lemmas.FurtherProofs.RationalSurgery.Braid.GarsideValues

/-!
# Every braid is a positive word followed by a negative word

Multiplying a braid by a sufficiently high even power of the Garside element gives a positive
braid.  Since the square of the Garside element is central, the braid is that positive braid
times the inverse of a positive braid, so it is represented by a word whose letters are
generators followed by inverses of generators.

## Main results

* `Braid.exists_positive_negative_word`: every braid is the braid of a word that consists of
  generators followed by inverses of generators.
-/

namespace FurtherProofs.RationalSurgery.Braid

open _root_.Braid

/-- Every braid on `n` strands is represented by a word that consists of generators followed by
inverses of generators: a positive braid times the inverse of a positive braid (a power of the
full twist, which is central). -/
theorem exists_positive_negative_word {n : ℕ} (β : BraidGroup n) :
    ∃ ps ms : List (Fin (n - 1)),
      BraidGroup.mk n (FreeGroup.mk
        (ps.map (fun i => (i, true)) ++ ms.map (fun i => (i, false)))) = β := by
  obtain ⟨k, hk⟩ := exists_garside_pow_mul_mem β
  have hpos : (garside n ^ 2) ^ k * β ∈ positiveSubmonoid n := by
    have h1 : (garside n ^ 2) ^ k * β = garside n ^ k * (garside n ^ k * β) := by
      rw [← pow_mul, two_mul, pow_add, mul_assoc]
    rw [h1]
    exact Submonoid.mul_mem _ (Submonoid.pow_mem _ (garside_mem_positiveSubmonoid n) k) hk
  have hc : (garside n ^ 2) ^ k ∈ positiveSubmonoid n :=
    Submonoid.pow_mem _ (Submonoid.pow_mem _ (garside_mem_positiveSubmonoid n) 2) k
  have hcen : (garside n ^ 2) ^ k ∈ Subgroup.center (BraidGroup n) :=
    Subgroup.pow_mem _ (garside_sq_mem_center n) k
  obtain ⟨ps, hps⟩ := mem_positiveSubmonoid_iff_exists_word.1 hpos
  obtain ⟨v, hv⟩ := mem_positiveSubmonoid_iff_exists_word.1 hc
  refine ⟨ps, v.reverse, ?_⟩
  have hinv : (FreeGroup.mk (v.reverse.map fun i => (i, false)) : FreeGroup (Fin (n - 1))) =
      (FreeGroup.mk (v.map fun i => (i, true)))⁻¹ := by
    rw [FreeGroup.inv_mk, FreeGroup.invRev, List.map_map, List.map_reverse]
    rfl
  rw [← FreeGroup.mul_mk, map_mul, hinv, map_inv, ← hps, ← hv]
  rw [Subgroup.mem_center_iff] at hcen
  rw [← hcen β, mul_inv_cancel_right]

end FurtherProofs.RationalSurgery.Braid
