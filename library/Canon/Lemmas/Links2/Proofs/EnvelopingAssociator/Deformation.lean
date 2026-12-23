import Canon.Lemmas.Links2.Proofs.EnvelopingAssociator.HexagonPair
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldQuantization.Obstruction
import Canon.Published2.EnvelopingAssociator.InfinitesimalDeformation

/-!
# Infinitesimal deformations of an associator

The first term in which two associators with the same R-matrix differ satisfies the linearised
relations of an associator.  The proofs ask for all three counits and state the second of the two
linearised hexagon relations.  The official version asks for the counit in the middle factor only
and states the first hexagon relation.  The two versions agree for every element of `U(g)^{⊗ 3}`,
over every commutative ring.

## Main results

* `Published2.Links.EnvelopingAssociator.linearRelations_iff`: the two notions agree.
-/

namespace Published2.Links.EnvelopingAssociator

open Canon.FiniteType Canon.FiniteType.EnvelopingPower UniversalEnvelopingAlgebra TopologicallyFree
open Published2.EnvelopingAssociator

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

/-- Two maps of legs in succession. -/
theorem legMap_comp {l m n : ℕ} {f : Fin m → Option (Fin n)} {e : Fin l → Option (Fin m)}
    {f' : Fin l → Option (Fin n)} (he : ∀ j, (e j).bind f = f' j) (u : EnvelopingPower k g n) :
    legMap e (legMap f u) = legMap f' u := by
  rw [legMap_legMap, funext he]

/-- An element that some map of legs kills is also killed by the maps through it. -/
theorem legMap_eq_zero {l m n : ℕ} {u : EnvelopingPower k g n} {f : Fin m → Option (Fin n)}
    (h : legMap f u = 0) (e : Fin l → Option (Fin m)) {f' : Fin l → Option (Fin n)}
    (he : ∀ j, (e j).bind f = f' j) : legMap f' u = 0 := by
  rw [← legMap_comp he, h, map_zero]

/-- The leg notation of the official library as maps of legs. -/
theorem legs_eq {m n : ℕ} (e : Fin m ↪ Fin n) {f : Fin n → Option (Fin m)}
    (hf : ∀ i j, f i = some j ↔ e j = i) (u : EnvelopingPower k g m) :
    legs k g e u = legMap f u := by
  rw [legMap_eq_tensorPowerMap, legs_eq_pull k g e f hf]
  rfl

/-- The official coproducts as maps of legs. -/
theorem comulAt_eq {n : ℕ} (i : Fin n) {f : Fin (n + 1) → Option (Fin n)}
    (hf : ∀ a, some (i.predAbove a) = f a) (u : EnvelopingPower k g n) :
    comulAt k g i u = legMap f u := by
  rw [legMap_eq_tensorPowerMap, comulAt, funext hf]

variable {φ : EnvelopingPower k g 3}

/-- In the linearised pentagon relation the counit in the middle factor gives the other counits. -/
theorem counit_of_linear_pentagon (h : legMap ![some 0, some 2] φ = 0)
    (hp : legMap ![none, some 0, some 1, some 2] φ + legMap ![some 0, some 1, some 1, some 2] φ +
        legMap ![some 0, some 1, some 2, none] φ =
      legMap ![some 0, some 1, some 2, some 2] φ + legMap ![some 0, some 0, some 1, some 2] φ)
    (i : Fin 3) : legMap (fun j : Fin 2 => some (i.succAbove j)) φ = 0 := by
  have h₀ : legMap ![none, some 1, some 2] φ = 0 := by
    have key := congrArg (legMap ![some 0, some 2, some 3]) hp
    rw [map_add, map_add, map_add, legMap_comp (f' := ![none, some 1, some 2]) (by decide),
      legMap_comp (f' := some) (by decide), legMap_comp (f' := ![some 0, some 2, none]) (by decide),
      legMap_comp (f' := ![some 0, some 2, some 2]) (by decide),
      legMap_comp (f' := some) (by decide),
      legMap_eq_zero (f' := ![some 0, some 2, none]) h ![some 0, some 1, none] (by decide),
      legMap_eq_zero (f' := ![some 0, some 2, some 2]) h ![some 0, some 1, some 1] (by decide),
      add_zero] at key
    exact add_eq_right.1 (key.trans (zero_add _))
  have h₂ : legMap ![some 0, some 1, none] φ = 0 := by
    have key := congrArg (legMap ![some 0, some 1, some 3]) hp
    rw [map_add, map_add, map_add, legMap_comp (f' := ![none, some 0, some 2]) (by decide),
      legMap_comp (f' := some) (by decide), legMap_comp (f' := ![some 0, some 1, none]) (by decide),
      legMap_comp (f' := some) (by decide),
      legMap_comp (f' := ![some 0, some 0, some 2]) (by decide),
      legMap_eq_zero (f' := ![none, some 0, some 2]) h ![none, some 0, some 1] (by decide),
      legMap_eq_zero (f' := ![some 0, some 0, some 2]) h ![some 0, some 0, some 1] (by decide),
      zero_add] at key
    exact add_left_cancel key
  fin_cases i
  · exact legMap_eq_zero h₀ ![some 1, some 2] (by decide)
  · exact legMap_eq_zero h ![some 0, some 1] (by decide)
  · exact legMap_eq_zero h₂ ![some 0, some 1] (by decide)

/-- The linearised pentagon relations are the same. -/
theorem linear_pentagon_iff :
    legs k g (Fin.succEmb 3) φ - comulAt k g (0 : Fin 3) φ + comulAt k g (1 : Fin 3) φ -
        comulAt k g (2 : Fin 3) φ + legs k g Fin.castSuccEmb φ = 0 ↔
      legMap ![none, some 0, some 1, some 2] φ + legMap ![some 0, some 1, some 1, some 2] φ +
          legMap ![some 0, some 1, some 2, none] φ =
        legMap ![some 0, some 1, some 2, some 2] φ +
          legMap ![some 0, some 0, some 1, some 2] φ := by
  rw [legs_eq (f := ![none, some 0, some 1, some 2]) _ (by decide),
    legs_eq (f := ![some 0, some 1, some 2, none]) _ (by decide),
    comulAt_eq (f := ![some 0, some 0, some 1, some 2]) _ (by decide),
    comulAt_eq (f := ![some 0, some 1, some 1, some 2]) _ (by decide),
    comulAt_eq (f := ![some 0, some 1, some 2, some 2]) _ (by decide), ← sub_eq_zero (b := _ + _)]
  exact Eq.congr_left (by abel)

/-- The first linearised hexagon relation is equivalent to the second. -/
theorem linear_hexagon_iff :
    legs k g (finRotate 3).symm.toEmbedding φ -
        legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding φ + φ = 0 ↔
      legMap ![some 2, some 0, some 1] φ + φ = legMap ![some 1, some 0, some 2] φ := by
  rw [legs_eq (f := ![some 1, some 2, some 0]) _ (by decide),
    legs_eq (f := ![some 0, some 2, some 1]) _ (by decide), sub_add_eq_add_sub, sub_eq_zero]
  constructor <;> intro h
  · have key := congrArg (legMap ![some 2, some 0, some 1]) h
    rw [map_add, legMap_comp (f' := some) (by decide), legMap_some_apply,
      legMap_comp (f' := ![some 1, some 0, some 2]) (by decide), add_comm] at key
    exact key
  · have key := congrArg (legMap ![some 1, some 2, some 0]) h
    rw [map_add, legMap_comp (f' := some) (by decide), legMap_some_apply,
      legMap_comp (f' := ![some 0, some 2, some 1]) (by decide), add_comm] at key
    exact key

/-- **The linearised relations of an associator** agree. -/
theorem linearRelations_iff : LinearRelations φ ↔ IsInfinitesimalDeformation k g φ := by
  have hc : counitAt k g (1 : Fin 3) φ = legMap (fun j => some ((1 : Fin 3).succAbove j)) φ :=
    DFunLike.congr_fun (legMap_eq_tensorPowerMap _).symm φ
  constructor
  · intro h
    exact
      { invariant := isInvariant_iff.1 h.invariant
        counit := hc.trans (h.counit 1)
        pentagon := linear_pentagon_iff.2 h.pentagon
        hexagon := linear_hexagon_iff.2 h.hexagon }
  · intro h
    have hp := linear_pentagon_iff.1 h.pentagon
    exact
      { invariant := isInvariant_iff.2 h.invariant
        counit := counit_of_linear_pentagon
          (legMap_eq_zero (hc.symm.trans h.counit) ![some 0, some 1] (by decide)) hp
        pentagon := hp
        hexagon := linear_hexagon_iff.1 h.hexagon }

end Published2.Links.EnvelopingAssociator
