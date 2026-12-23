import Canon.Lemmas.FoamCategories.Kirby.PolRep
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.Pi

/-!
# The Kirby colour does not vanish in the polynomial representation

On parallel strands the signed count of the monomials of one degree kills every turnback, so it
absorbs the symmetriser, and a dotted cup on two new strands changes it by the sign `-1` only.
Hence no composite of the maps `U_n = P_{n+2} (id ⊗ dotted cup) P_n` of the Kirby colour
(Hogancamp–Rose–Wedrich, Definition KarGens and §3.4) vanishes.

## Main results

* `FoamCat.Kirby.Pol.signedCount_symmetrizer`: the signed counts absorb the symmetriser.
* `FoamCat.Kirby.Pol.signedCount_dottedCup`: they detect a dotted cup.
* `FoamCat.Kirby.Pol.signedCount_unit`: the unit monomial has count one.
-/

namespace FoamCat.Kirby.Pol

open Equiv Finset

variable (k : Type*) [CommRing k] {n : ℕ}

/-- The sign of a monomial: each variable of an odd place contributes `-1`. -/
def sign (s : Fin n → Bool) : k := ∏ j, if s j then (-1) ^ (j : ℕ) else 1

/-- The number of the variables of a monomial. -/
def weight (s : Fin n → Bool) : ℕ := ∑ j, if s j then 1 else 0

/-- The signed count of the monomials in `r` variables. -/
def signedCount (r : ℕ) : ((Fin n → Bool) → k) →ₗ[k] k where
  toFun f := ∑ s, if weight s = r then sign k s * f s else 0
  map_add' f g := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    split_ifs <;> simp [mul_add]
  map_smul' c f := by
    rw [RingHom.id_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    split_ifs <;> simp [mul_left_comm]

/-- The dotted cup on two new last strands: multiplication by the product of their variables. -/
def dottedCup : ((Fin n → Bool) → k) →ₗ[k] (Fin (n + 1 + 1) → Bool) → k where
  toFun f s :=
    if s (Fin.last (n + 1)) && s (Fin.last n).castSucc then f (fun j => s j.castSucc.castSucc)
    else 0
  map_add' f g := by
    funext s
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c f := by
    funext s
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

variable {k}

/-- Exchanging two neighbours of different values keeps the weight and changes the sign. -/
theorem weight_sign_swap (i : Fin n) (s : Fin (n + 1) → Bool) (h : s i.castSucc ≠ s i.succ) :
    weight (s ∘ swap i.castSucc i.succ) = weight s ∧
      sign k (s ∘ swap i.castSucc i.succ) = -sign k s := by
  constructor
  · exact Equiv.sum_comp (swap i.castSucc i.succ) fun j => if s j then 1 else 0
  · have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
    have split : ∀ t : Fin (n + 1) → Bool, sign k t =
        (if t i.castSucc then (-1) ^ (i : ℕ) else 1) *
          ((if t i.succ then (-1) ^ ((i : ℕ) + 1) else 1) *
            ∏ j ∈ ((univ.erase i.castSucc).erase i.succ), if t j then (-1) ^ (j : ℕ) else 1) := by
      intro t
      unfold sign
      rw [← mul_prod_erase univ _ (mem_univ i.castSucc),
        ← mul_prod_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ _⟩)]
      simp
    have rest : ∀ j ∈ ((univ.erase i.castSucc).erase i.succ),
        (s ∘ swap i.castSucc i.succ) j = s j := by
      intro j hj
      simp only [mem_erase] at hj
      simp [swap_apply_of_ne_of_ne hj.2.1 hj.1]
    rw [split, split s, prod_congr rfl fun j hj => by rw [rest j hj]]
    cases ha : s i.castSucc <;> cases hb : s i.succ <;> simp_all [pow_succ]

/-- The signed count kills a turnback. -/
theorem signedCount_turn (r : ℕ) (i : Fin n) (f : (Fin (n + 1) → Bool) → k) :
    signedCount k r (turn k i.castSucc i.succ f) = 0 := by
  refine sum_involution (fun s _ => s ∘ swap i.castSucc i.succ) (fun s _ => ?_) (fun s _ hs => ?_)
    (fun s _ => mem_univ _) (fun s _ => by funext j; simp)
  · simp only [turn_apply, Function.comp_apply, swap_apply_left, swap_apply_right]
    by_cases h : s i.castSucc = s i.succ
    · simp [h]
    · have h2 : (s ∘ swap i.castSucc i.succ) ∘ swap i.castSucc i.succ = s := by funext j; simp
      rw [(weight_sign_swap (k := k) i s h).1, (weight_sign_swap (k := k) i s h).2, if_neg h,
        if_neg (Ne.symm h), h2]
      split_ifs
      · ring
      · rw [add_zero]
  · intro heq
    have h : s i.castSucc = s i.succ := by
      have := congrFun heq i.castSucc
      simpa using this.symm
    simp [turn_apply, h] at hs

/-- A dotted cup raises the degree by two and changes the signed count by `-1`. -/
theorem signedCount_dottedCup (r : ℕ) (f : (Fin n → Bool) → k) :
    signedCount k (r + 2) (dottedCup k f) = -signedCount k r f := by
  let e : (Fin n → Bool) → Fin (n + 1 + 1) → Bool := fun t => Fin.snoc (Fin.snoc t true) true
  have he : Function.Injective e := fun t t' h => by
    funext j
    simpa [e] using congrFun h j.castSucc.castSucc
  simp only [signedCount, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← sum_neg_distrib,
    ← sum_subset (subset_univ (univ.map ⟨e, he⟩)) fun s _ hs => ?_, sum_map]
  · refine sum_congr rfl fun t _ => ?_
    have hw : weight (e t) = weight t + 2 := by
      unfold weight
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [e, Fin.snoc_castSucc, Fin.snoc_last, if_true]
    have hsign : sign k (e t) = -sign k t := by
      simp [sign, e, Fin.prod_univ_castSucc, pow_succ, mul_assoc, ← mul_pow]
    simp only [Function.Embedding.coeFn_mk, hw, hsign, Nat.add_right_cancel_iff]
    split_ifs <;> simp [dottedCup, e]
  · by_cases h : s (Fin.last (n + 1)) = true ∧ s (Fin.last n).castSucc = true
    · refine absurd (mem_map.2 ⟨fun j => s j.castSucc.castSucc, mem_univ _, ?_⟩) hs
      funext j
      induction j using Fin.lastCases with
      | last => simp [e, h.1]
      | cast j =>
        induction j using Fin.lastCases with
        | last => simp [e, h.2]
        | cast j => simp [e]
    · rcases not_and_or.1 h with h' | h' <;> simp [dottedCup, Bool.eq_false_iff.2 h']

/-- The unit monomial has signed count one in degree zero. -/
theorem signedCount_unit :
    signedCount k 0 (fun s : Fin n → Bool => if weight s = 0 then 1 else 0) = 1 := by
  have h0 : ∀ s : Fin n → Bool, weight s = 0 ↔ s = fun _ => false := by
    intro s
    simp [weight, funext_iff]
  simp [signedCount, h0, sign]

section Field

variable {k : Type*} [Field k] [CharZero k]

/-- The signed count absorbs the symmetriser. -/
theorem signedCount_symmetrizer (r : ℕ) (f : (Fin (n + 1) → Bool) → k) :
    signedCount k r ((dottedTLTwo_pol k n).symmetrizer k f) = signedCount k r f := by
  have inv : ∀ (w : Perm (Fin (n + 1))) g,
      signedCount k r ((dottedTLTwo_pol k n).permHom w g) = signedCount k r g := by
    intro w
    have hw : w ∈ Submonoid.closure (Set.range fun i : Fin n => swap i.castSucc i.succ) := by
      rw [Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top w
    induction hw using Submonoid.closure_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      intro g
      rw [(dottedTLTwo_pol k n).toTLElements.permHom_swap, LinearMap.sub_apply,
        Module.End.one_apply, map_sub, signedCount_turn, sub_zero]
    | one => intro g; rw [map_one, Module.End.one_apply]
    | mul u v _ _ hu hv => intro g; rw [map_mul, Module.End.mul_apply, hu, hv]
  rw [TLElements.symmetrizer, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
    sum_congr rfl fun w _ => inv w f, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul k, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_smul]

end Field

end FoamCat.Kirby.Pol
