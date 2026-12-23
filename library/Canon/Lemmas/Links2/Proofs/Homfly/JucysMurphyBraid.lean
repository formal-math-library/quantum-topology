import Canon.Lemmas.Homfly.SkeinHeckeValue
import Canon.Published3.Braid.JucysMurphy

/-!
# The braid in which the last strand goes around the others

`Homfly.jmBraid m` is the official Young–Jucys–Murphy braid of the last of `m + 1` strands.

## Main results

* `Published2.Links.Homfly.jmBraid_eq_jucysMurphy`: the agreement for every number of strands.
-/

open Braid BraidGroup Garside

namespace Published2.Links.Homfly

/-- **The braid in which the last of `m + 1` strands goes once around the others is the official
Young–Jucys–Murphy braid of this strand.** -/
theorem jmBraid_eq_jucysMurphy : ∀ m : ℕ,
    Homfly.jmBraid m = Published3.Braid.jucysMurphy (Fin.last m)
  | 0 => (mul_one 1).symm
  | m + 1 => by
    have h : ∀ i, 0 ≤ i → i < 0 + m → inclSucc (m + 1) (σNat (m + 1) i) = σNat (m + 2) i :=
      fun i _ hi => by
        rw [σNat_of_lt (by omega), σNat_of_lt (by omega), inclSucc, lift_σ]
    rw [Homfly.jmBraid, jmBraid_eq_jucysMurphy m, Published3.Braid.jucysMurphy,
      Published3.Braid.jucysMurphy, Fin.val_last, Fin.val_last, map_mul, map_descRun, map_ascRun,
      descRun_congr h, ascRun_congr h, descRun_succ, ascRun_succ, zero_add, σNat_of_lt (by omega)]
    simp only [mul_assoc]

end Published2.Links.Homfly
