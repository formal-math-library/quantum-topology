/-
The inverted state sum under a change of the ring of `Q`.
-/
import Canon.Lemmas.HomogeneousBraid.Basic

/-!
# The inverted state sum under ring homomorphisms

* `HomogeneousBraid.map_stateSum`: the state sum commutes with ring homomorphisms applied to the
  coefficients of the powers of `t`.

Lemma-level file: no notion of the library is defined here.
-/

namespace HomogeneousBraid

open MelvinMorton PowerSeries

variable {ι : Type*} {S S' : Type*} [CommRing S] [CommRing S'] (f : S →+* S')

/-- The integer powers of a unit under a ring homomorphism. -/
theorem map_val_zpow (Q : Sˣ) (e : ℤ) :
    f ((Q ^ e : Sˣ) : S) = ((Units.map (f : S →* S') Q ^ e : S'ˣ) : S') := by
  rw [← map_zpow]
  rfl

/-- The Gaussian binomial coefficients under a ring homomorphism. -/
theorem map_qChoose (Q : Sˣ) (a : ℤ) (k : ℕ) :
    f (qChoose Q a k) = qChoose (Units.map (f : S →* S') Q) a k := by
  unfold qChoose
  split_ifs
  · rw [map_gaussBinom]
    rfl
  · rw [map_mul, map_mul, map_pow, map_neg, map_one, map_gaussBinom, map_val_zpow]
    rfl

/-- The binomial coefficient of a crossing under a ring homomorphism. -/
theorem map_moveChoose (Q : Sˣ) (n l : ℤ) :
    f (moveChoose Q n l) = moveChoose (Units.map (f : S →* S') Q) n l := by
  unfold moveChoose
  split_ifs <;> exact map_qChoose f Q _ _

/-- `zprod` commutes with group homomorphisms. -/
theorem map_zprod {G H : Type*} [CommGroup G] [CommGroup H] (φ : G →* H) (g : ℤ → G) (n : ℤ) :
    φ (zprod g n) = zprod (fun z => φ (g z)) n := by
  cases n <;> simp [zprod, map_prod, map_inv]

/-- The factors of a crossing under a ring homomorphism. -/
theorem map_factor (Q : Sˣ) (c : Crossing ι) (e : ℤ) :
    Units.map ((PowerSeries.map f : PowerSeries S →+* PowerSeries S') :
        PowerSeries S →* PowerSeries S') (factor Q c e) =
      factor (Units.map (f : S →* S') Q) c e := by
  ext1
  simp only [Units.coe_map, factor, IsUnit.unit_spec, MonoidHom.coe_coe]
  split_ifs <;>
    simp [PowerSeries.map_C, PowerSeries.map_X, map_val_zpow f]

/-- The weight of a crossing under a ring homomorphism. -/
theorem map_weight (Q : Sˣ) (c : Crossing ι) (x y : ι → ℤ) :
    PowerSeries.map f (weight Q c x y) = weight (Units.map (f : S →* S') Q) c x y := by
  have h : ∀ (g : ℤ → (PowerSeries S)ˣ) (n : ℤ),
      PowerSeries.map f ((zprod g n : (PowerSeries S)ˣ) : PowerSeries S) =
        ((zprod (fun z => Units.map ((PowerSeries.map f : PowerSeries S →+* PowerSeries S') :
          PowerSeries S →* PowerSeries S') (g z)) n : (PowerSeries S')ˣ) : PowerSeries S') := by
    intro g n
    rw [← map_zprod]
    rfl
  simp only [weight, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X, h, map_factor,
    map_val_zpow f, map_moveChoose f]

variable [Fintype ι]

/-- The weight of a state under a ring homomorphism. -/
theorem map_stateWeight (Q : Sˣ) (inv : ι → Bool) (w : List (Crossing ι)) (o : ι)
    (r : Fin (w.length + 1) → ι → ℕ) :
    PowerSeries.map f (stateWeight Q inv w o r) =
      stateWeight (Units.map (f : S →* S') Q) inv w o r := by
  unfold stateWeight
  split_ifs
  · rw [map_mul, map_prod, PowerSeries.map_C, map_val_zpow f]
    simp only [map_weight]
  · exact map_zero _

/-- The state sum under a ring homomorphism. -/
theorem map_stateSum [DecidableEq ι] (Q : Sˣ) (inv : ι → Bool) (w : List (Crossing ι)) (o : ι)
    (M : ℕ) :
    PowerSeries.map f (stateSum Q inv w o M) =
      stateSum (Units.map (f : S →* S') Q) inv w o M := by
  simp only [stateSum, map_sum, map_stateWeight]

end HomogeneousBraid
