import Canon.Lemmas.Hecke.Generators
import Canon.Lemmas.Hecke.GenericSemisimple

/-!
# Change of rings in the tower of Hecke algebras

A homomorphism of ground rings induces homomorphisms of the Hecke algebras of the tower.  They send
generators to generators and commute with the maps of the tower.

## Main results

* `HeckeAlgebraB.Induced.mapRingHom_gen`
* `HeckeAlgebraB.Induced.mapRingHom_up`
-/

namespace HeckeAlgebraB

namespace Induced

variable {P K : Type*} [CommRing P] [CommRing K] (φ : P →+* K) {a b : P}

/-- The induced map of Hecke algebras sends generators to generators. -/
theorem mapRingHom_gen {m i : ℕ} (hi : i < m) :
    mapRingHom φ a b (m + 1) (gen m i) = gen m i := by
  rw [gen_of_lt hi, gen_of_lt hi, mapRingHom_T]

/-- The induced maps of Hecke algebras commute with the maps of the tower. -/
theorem mapRingHom_up (m : ℕ) (x : HeckeAlgebraB P a b (m + 1)) :
    mapRingHom φ a b (m + 1 + 1) (up m x) = up m (mapRingHom φ a b (m + 1) x) := by
  induction x using induction_gen with
  | h1 => simp only [map_one]
  | hadd u v hu hv => simp only [map_add, hu, hv]
  | hsmul r u hu => rw [map_smul, mapRingHom_smul, hu, mapRingHom_smul, map_smul]
  | hmul i hi u hu =>
    rw [map_mul, map_mul, hu, up_gen hi, mapRingHom_gen φ (show i < m + 1 by omega), map_mul,
      map_mul, mapRingHom_gen φ hi, up_gen hi]

end Induced

end HeckeAlgebraB
