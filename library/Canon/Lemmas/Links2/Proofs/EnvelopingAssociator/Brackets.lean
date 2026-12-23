import Canon.Lemmas.Links2.EnvelopingAssociator.Brackets
import Canon.Lemmas.Links2.Proofs.EnvelopingAssociator.Gauge
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.NestedTwist

/-!
# Twists and exchanges for tensor powers with brackets

The proofs carry the R-matrix of a twisted coproduct to the exchange of two neighbouring factors in
a tensor power whose brackets are all on the left.  Their series for this exchange is the official
one.  Their nested twist of `n` factors is the official twist of the word with `n` letters and all
brackets on the left, for every twist that the counit in the first factor sends to one.

## Main results

* `Published2.Links.EnvelopingAssociator.bracketedExchange_eq`: the exchanges.
* `Published2.Links.EnvelopingAssociator.nestedTwist_eq`: the twists.
-/

namespace Published2.Links.EnvelopingAssociator

open Canon.FiniteType UniversalEnvelopingAlgebra StrandChord.BraidRep
open Published2.EnvelopingAssociator

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

/-- The maps of legs of invertible series are the official ones. -/
theorem legUnit_eq {m n : ℕ} (f : Fin n → Option (Fin m))
    (u : (PowerSeries (EnvelopingPower k g m))ˣ) : legUnit f u = seriesPullU k g f u :=
  Units.ext (legMapSeries_eq f u.val)

/-- **The exchange of two neighbouring factors** is the official one. -/
theorem bracketedExchange_eq (Φ : (PowerSeries (EnvelopingPower k g 3))ˣ)
    (E : (PowerSeries (EnvelopingPower k g 2))ˣ) (n i : ℕ) :
    bracketedExchange Φ E n i = exchange E Φ n i := by
  simp only [bracketedExchange, legUnit_eq]
  rfl

variable (G : (PowerSeries (EnvelopingPower k g 2))ˣ)

/-- The iterated twist of the first `m` of `n` factors, in `n + 1` factors. -/
theorem legUnit_twistPower {m n : ℕ} (h : m ≤ n) :
    legUnit (initialLegs n) (twistPower k g G n m) = twistPower k g G (n + 1) m := by
  induction m with
  | zero => exact map_one _
  | succ m ih =>
    rw [twistPower, map_mul, ih (by omega), legUnit_eq,
      seriesPullU_seriesPullU k g _ _ (fun j => ?_)]
    · rfl
    · rw [initialLegs_bind]
      unfold nest
      split_ifs <;> first | omega | rfl

/-- The nested twist is the iterated twist of all factors. -/
theorem nestedTwist_eq_twistPower (n : ℕ) : nestedTwist G n = twistPower k g G n n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : lastLeg n = nest (n + 1) n := funext fun j => by
      unfold lastLeg nest
      split_ifs <;> first | omega | rfl
    rw [nestedTwist_succ, ih, legUnit_twistPower G le_rfl, twistPower, legUnit_eq, h]

/-- **The nested twist** is the official twist of the word with all brackets on the left, if the
counit in the first factor sends the twist to one. -/
theorem nestedTwist_eq (h : PowerSeries.map (counitAt k g (0 : Fin 2)).toRingHom G.val = 1)
    (m : ℕ) : nestedTwist G (m + 1) = wordTwist G (m + 1) 0 (leftWord m) := by
  have h1 : legUnit ![some (1 : Fin 2)] G = 1 :=
    Units.ext ((map_counitAt_eq (f := ![some 1]) 0 (by decide) _).symm.trans h)
  have h2 : seriesPullU k g (nest (m + 1) 0) G = 1 := by
    rw [← legUnit_eq, ← legUnit_legUnit (f := ![some 1])
      (h := fun j : Fin (m + 1) => if j.val = 0 then some 0 else none) (fun j => ?_), h1, map_one]
    unfold nest
    split_ifs <;> first | omega | rfl
  rw [nestedTwist_eq_twistPower, twistPower_succ_eq, h2, one_mul]

end Published2.Links.EnvelopingAssociator
