import Canon.Lemmas.FurtherTheorems.IndexFour.CycleCount
import Canon.Lemmas.FurtherTheorems.IndexFour.Phase

/-!
# Pairs of configurations and their charges

The complex number `c` of modulus one acts on a configuration of `k` sites by the power of `c` whose
exponent is the charge of the configuration. The pairs of configurations whose charges differ by a
multiple of `n` are as many as the closed walks of length `2 k` on the cycle of length `2 n`.

## Main definitions

* `FurtherTheorems.IndexFour.charge`: the charge of a configuration.

## Main results

* `FurtherTheorems.IndexFour.card_charge_eq_cycleCount`: the count of the pairs.
-/

open Finset TensorTower

namespace FurtherTheorems.IndexFour

/-- The exponent of the phase of a configuration. -/
def charge (T : Finset ℕ) (p : Config 2 T) : ℤ :=
  ∑ m : T, if Even (m : ℕ) then ((p m : ℕ) : ℤ) else -((p m : ℕ) : ℤ)

/-- The phase of a configuration is a power. -/
theorem weight_eq_zpow (c : Circle) (T : Finset ℕ) (p : Config 2 T) :
    weight c T p = c ^ charge T p := by
  have h : ∀ s : Finset T, ∏ m ∈ s, siteWeight c m (p m) =
      c ^ ∑ m ∈ s, if Even (m : ℕ) then ((p m : ℕ) : ℤ) else -((p m : ℕ) : ℤ) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha, zpow_add, ih]
      congr 1
      obtain h0 | h0 : p a = 0 ∨ p a = 1 := by omega
      · simp [siteWeight, h0]
      · by_cases ha : Even (a : ℕ) <;> simp [siteWeight, h0, ha]
  exact h univ

/-- The configuration of `2 k` points that belongs to a pair of configurations of `k` points: the
two configurations are exchanged at the odd sites, and the second one of the result is turned
around. -/
private def pairConfig {T : Finset ℕ} (j : Config 2 T × Config 2 T) : T ⊕ T → Fin 2 :=
  Sum.elim (fun m => if Even (m : ℕ) then j.2 m else j.1 m)
    fun m => 1 - if Even (m : ℕ) then j.1 m else j.2 m

private theorem pairConfig_injective {T : Finset ℕ} :
    Function.Injective (pairConfig (T := T)) := by
  intro j l h
  have h1 : ∀ m : T, j.1 m = l.1 m ∧ j.2 m = l.2 m := fun m => by
    have e := congrFun h (.inl m)
    have e' := congrFun h (.inr m)
    simp only [pairConfig, Sum.elim_inl, Sum.elim_inr] at e e'
    rw [sub_right_inj] at e'
    split_ifs at e e' <;> exact ⟨by assumption, by assumption⟩
  exact Prod.ext (funext fun m => (h1 m).1) (funext fun m => (h1 m).2)

private theorem card_pairConfig {T : Finset ℕ} (j : Config 2 T × Config 2 T) :
    ((#{x | pairConfig j x = 1} : ℕ) : ℤ) - T.card = charge T j.2 - charge T j.1 := by
  have h : ∀ i : Fin 2, ((if i = 1 then 1 else 0 : ℕ) : ℤ) = ((i : ℕ) : ℤ) ∧
      ((if 1 - i = 1 then 1 else 0 : ℕ) : ℤ) = 1 - ((i : ℕ) : ℤ) := by decide
  have h2 : (T.card : ℤ) = ∑ m : T, 1 := by simp
  rw [card_filter, Nat.cast_sum, Fintype.sum_sum_type, charge, charge, ← sum_sub_distrib,
    ← sum_add_distrib, h2, ← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [pairConfig, Sum.elim_inl, Sum.elim_inr, (h _).1, (h _).2]
  split_ifs <;> ring

/-- **The pairs of configurations whose charges differ by a multiple of `n`.** -/
theorem card_charge_eq_cycleCount (n k : ℕ) :
    #{j : Config 2 (range k) × Config 2 (range k) |
      (n : ℤ) ∣ charge (range k) j.2 - charge (range k) j.1} = cycleCount n k := by
  let e : range k ⊕ range k ≃ Fin (2 * k) := Fintype.equivFinOfCardEq (by simp; ring)
  have hcard : Fintype.card (Config 2 (range k) × Config 2 (range k)) =
      Fintype.card (range k ⊕ range k → Fin 2) := by simp [pow_add]
  have hb := (Fintype.bijective_iff_injective_and_card _).2 ⟨pairConfig_injective, hcard⟩
  let f : Config 2 (range k) × Config 2 (range k) → Finset (Fin (2 * k)) := fun j =>
    (univ.filter fun x => pairConfig j x = 1).map e.toEmbedding
  have hf : ∀ j, ((#(f j) : ℕ) : ℤ) - k = charge (range k) j.2 - charge (range k) j.1 := fun j => by
    rw [card_map, ← card_pairConfig j, card_range]
  refine card_nbij f (fun j hj => ?_) (fun j _ l _ hjl => hb.1 (funext fun x => ?_)) fun S hS => ?_
  · rw [mem_coe, mem_filter_univ] at hj ⊢
    rwa [hf]
  · have h1 := Finset.ext_iff.1 (map_injective _ hjl) x
    simp only [mem_filter_univ] at h1
    omega
  · obtain ⟨j, hj⟩ := hb.2 fun x => if e x ∈ S then 1 else 0
    have hS' : f j = S := by
      ext y
      simp [f, hj]
    refine ⟨j, ?_, hS'⟩
    rw [mem_coe, mem_filter_univ] at hS ⊢
    rwa [← hf, hS']

/-- Exchanging the two basis vectors at every site turns the charges around. -/
theorem charge_permuteConfig_sub (T : Finset ℕ) (p q : Config 2 T) :
    charge T (permuteConfig (Equiv.swap 0 1) T q) - charge T (permuteConfig (Equiv.swap 0 1) T p) =
      -(charge T q - charge T p) := by
  have h : ∀ i : Fin 2, ((Equiv.swap 0 1 i : Fin 2) : ℕ) = (1 - (i : ℕ) : ℤ) := by decide
  simp only [charge, ← sum_sub_distrib, ← sum_neg_distrib, permuteConfig_apply, h]
  refine sum_congr rfl fun m _ => ?_
  split_ifs <;> ring

end FurtherTheorems.IndexFour
