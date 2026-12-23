import Canon.Lemmas.JonesApproximation.PlatFormula.Main
import Canon.Lemmas.TemperleyLieb.Presentation
import Canon.Lemmas.TemperleyLieb.VertexModel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# The Jones polynomial of a plat closure in the vertex model

For a unit `A` of a commutative ring put `u = -A²`, `v = -A⁻²`. A letter of a braid word on `2n`
strands acts on functions of spin states by `A + A⁻¹ T i` or `A T i + A⁻¹`, where `T i` is the
operator of the vertex model of the Temperley–Lieb algebra with loop value `u + v`. The product of
these operators, evaluated between the vector of `n` cups and the pairing with `n` caps, is the
Kauffman bracket of the plat closure, normalised to one for the empty diagram
(`TemperleyLieb.VertexModel.capPairing_platOperator`), so it gives the Jones polynomial.

## Main definitions

* `TemperleyLieb.VertexModel.pairPairing`: the partial pairing with the caps on the first pairs.
* `TemperleyLieb.VertexModel.capPairing`: the pairing with `n` caps.
* `TemperleyLieb.VertexModel.cupVector`: the vector of `n` cups.
* `TemperleyLieb.VertexModel.platOperator`: the operator of a braid word.
-/

noncomputable section

namespace TemperleyLieb

namespace VertexModel

open Diagram LinkPoly

variable {R : Type*} [CommRing R]

/-- The state that has, on each of the first `m` pairs `2j`, `2j + 1`, the spins `ε j`, `¬ ε j`
and agrees with `s` elsewhere. -/
def override (m : ℕ) (ε : Fin m → Bool) (s : ℕ → Bool) (x : ℕ) : Bool :=
  if h : x / 2 < m then (if x % 2 = 0 then ε ⟨x / 2, h⟩ else !ε ⟨x / 2, h⟩) else s x

/-- The state with the spins `b`, `¬ b` at the pair `2j`, `2j + 1` and those of `s` elsewhere. -/
def setPair (j : ℕ) (b : Bool) (s : ℕ → Bool) (x : ℕ) : Bool :=
  if x / 2 = j then (if x % 2 = 0 then b else !b) else s x

/-- The partial pairing with caps on the first `m` pairs: the sum over the spins of the pairs, each
pair with its first spin up weighted by `u`. -/
def pairPairing (u : R) (m : ℕ) (f : (ℕ → Bool) → R) (s : ℕ → Bool) : R :=
  ∑ ε : Fin m → Bool, (∏ j, if ε j then u else 1) * f (override m ε s)

/-- With no pair the pairing is the value. -/
theorem pairPairing_zero (u : R) (f : (ℕ → Bool) → R) (s : ℕ → Bool) :
    pairPairing u 0 f s = f s := by
  have h : ∀ ε : Fin 0 → Bool, override 0 ε s = s := fun ε => funext fun x => by simp [override]
  simp [pairPairing, h]

/-- Overriding one more pair is setting that pair first. -/
theorem override_snoc (m : ℕ) (ε : Fin m → Bool) (b : Bool) (s : ℕ → Bool) :
    override (m + 1) (Fin.snoc ε b) s = override m ε (setPair m b s) := by
  funext x
  by_cases h : x / 2 < m
  · simp [override, h, Fin.snoc, show x / 2 < m + 1 by omega]
  · by_cases h' : x / 2 = m
    · simp [override, setPair, Fin.snoc, h']
    · simp [override, setPair, h, h', show ¬ x / 2 < m + 1 by omega]

/-- The pairing with one more cap. -/
theorem pairPairing_succ (u : R) (m : ℕ) (f : (ℕ → Bool) → R) (s : ℕ → Bool) :
    pairPairing u (m + 1) f s = u * pairPairing u m f (setPair m true s) +
      pairPairing u m f (setPair m false s) := by
  simp only [pairPairing, Finset.mul_sum]
  rw [← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, override_snoc, Bool.false_eq_true, if_false, if_true, mul_one]
  congr 1
  exact Finset.sum_congr rfl fun ε _ => by ring

/-- The operator of a pair, as a cup times a cap. -/
theorem T_apply_pair {u v : R} (huv : u * v = 1) (j : ℕ) (f : (ℕ → Bool) → R) (s : ℕ → Bool) :
    T u v (2 * j) f s = (if s (2 * j) = s (2 * j + 1) then 0 else if s (2 * j) then 1 else v) *
      (u * f (setPair j true s) + f (setPair j false s)) := by
  rw [T_apply]
  by_cases h : s (2 * j) = s (2 * j + 1)
  · rw [if_pos h, if_pos h, zero_mul]
  · rw [if_neg h, if_neg h]
    have hs : setPair j (s (2 * j)) s = s := by
      funext x
      simp only [setPair]
      split_ifs with h1 h2
      · rw [show x = 2 * j by omega]
      · rw [show x = 2 * j + 1 by omega]
        revert h
        cases s (2 * j) <;> cases s (2 * j + 1) <;> simp
      · rfl
    have hf : setPair j (!s (2 * j)) s = flip s (2 * j) := by
      funext x
      simp only [setPair]
      split_ifs with h1 h2
      · rw [show x = 2 * j by omega, flip_left]
        revert h
        cases s (2 * j) <;> cases s (2 * j + 1) <;> simp
      · rw [show x = 2 * j + 1 by omega, flip_right, Bool.not_not]
      · rw [flip_of_ne s (by omega) (by omega)]
    cases hb : s (2 * j) <;> rw [hb] at hs hf <;>
      simp only [Bool.false_eq_true, if_false, if_true, Bool.not_false, Bool.not_true] at hs hf ⊢ <;>
      rw [hs, hf]
    · linear_combination (-f (flip s (2 * j))) * huv
    · ring

/-- A pair beyond the first `m` commutes with the pairing. -/
theorem pairPairing_T {u v : R} (huv : u * v = 1) {m j : ℕ} (hmj : m ≤ j)
    (f : (ℕ → Bool) → R) (s : ℕ → Bool) :
    pairPairing u m (T u v (2 * j) f) s =
      (if s (2 * j) = s (2 * j + 1) then 0 else if s (2 * j) then 1 else v) *
        (u * pairPairing u m f (setPair j true s) + pairPairing u m f (setPair j false s)) := by
  simp only [pairPairing, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ε _ => ?_
  have h : ∀ x, ¬ x / 2 < m → override m ε s x = s x := fun x hx => by simp [override, hx]
  have hset : ∀ b, setPair j b (override m ε s) = override m ε (setPair j b s) := fun b => by
    funext x
    simp only [setPair, override]
    split_ifs <;> first | rfl | omega
  rw [T_apply_pair huv, h _ (by omega), h _ (by omega), hset, hset]
  ring

/-- The product of the pair operators below `m`, as cups times caps. -/
theorem rep_cupCap_apply {u v : R} (huv : u * v = 1) {n m : ℕ} (hm : 2 * m ≤ n)
    (f : (ℕ → Bool) → R) (s : ℕ → Bool) :
    rep u v huv n (cupCap R (u + v) n m) f s =
      (∏ j ∈ Finset.range m,
        if s (2 * j) = s (2 * j + 1) then 0 else if s (2 * j) then 1 else v) *
      pairPairing u m f s := by
  induction m generalizing f s with
  | zero =>
    rw [cupCap, dif_pos hm, List.ofFn_zero, List.prod_nil, map_one, Finset.range_zero,
      Finset.prod_empty, one_mul, pairPairing_zero]
    rfl
  | succ m ih =>
    rw [cupCap_succ _ n hm, map_mul, Module.End.mul_apply, ih (by omega), rep_e,
      pairPairing_T huv le_rfl, Finset.prod_range_succ, pairPairing_succ]
    ring

/-- The pairing with `n` caps: `∑ u ^ #{pairs with first spin up} f(state)`, over the states that
have different spins in each pair and no spin up beyond the pairs. -/
def capPairing (u : R) (n : ℕ) (f : (ℕ → Bool) → R) : R :=
  pairPairing u n f (comb n)

/-- The vector of `n` cups: at a state with different spins in each pair and no spin up beyond the
pairs, `v` to the number of pairs with first spin down. -/
def cupVector (v : R) (n : ℕ) (s : ℕ → Bool) : R :=
  haveI := Classical.dec (∀ x, 2 * n ≤ x → s x = false)
  if ∀ x, 2 * n ≤ x → s x = false then
    ∏ j ∈ Finset.range n, if s (2 * j) = s (2 * j + 1) then 0 else if s (2 * j) then 1 else v
  else 0

/-- The product of all pair operators sends the state `comb n` to a multiple of the cup vector. -/
theorem rep_cupCap_indicator {u v : R} (huv : u * v = 1) (n : ℕ) :
    rep u v huv (2 * n) (cupCap R (u + v) (2 * n) n) (Set.indicator {comb n} 1) =
      u ^ n • cupVector v n := by
  funext s
  rw [rep_cupCap_apply huv le_rfl, Pi.smul_apply, smul_eq_mul]
  by_cases h : ∀ x, 2 * n ≤ x → s x = false
  · have hp : pairPairing u n (Set.indicator {comb n} 1) s = u ^ n := by
      rw [pairPairing, Finset.sum_eq_single fun _ => true]
      · rw [show override n (fun _ => true) s = comb n from ?_]
        · rw [Set.indicator_of_mem (Set.mem_singleton (comb n))]
          simp
        · funext x
          by_cases hx : x / 2 < n
          · simp [override, comb, hx, show x < 2 * n by omega]
          · simp [override, comb, hx, h x (by omega)]
            omega
      · intro ε _ hε
        rw [Set.indicator_of_notMem, mul_zero]
        intro hc
        refine hε (funext fun j => ?_)
        have := congrFun (Set.mem_singleton_iff.1 hc) (2 * (j : ℕ))
        simp [override, comb, show 2 * (j : ℕ) / 2 = j by omega] at this
        exact this
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    rw [hp, cupVector, if_pos h, mul_comm]
  · have hp : pairPairing u n (Set.indicator {comb n} 1) s = 0 := by
      refine Finset.sum_eq_zero fun ε _ => ?_
      rw [Set.indicator_of_notMem, mul_zero]
      intro hc
      apply h
      intro x hx
      have := congrFun (Set.mem_singleton_iff.1 hc) x
      simpa [override, comb, show ¬ x / 2 < n by omega, show ¬ x < 2 * n by omega] using this
    rw [hp, cupVector, if_neg h, mul_zero, mul_zero]

/-- **The loops of a Temperley–Lieb word in a plat.** Between cups and caps the operators of a word
in the generators give the loop value to the number of circles of the plat closure of the word. -/
theorem capPairing_wordOperator {u v : R} (huv : u * v = 1) (n : ℕ) (L : List (Fin (2 * n - 1))) :
    capPairing u n ((L.map fun i : Fin (2 * n - 1) => T u v (i : ℕ)).prod (cupVector v n)) =
      (u + v) ^ Braid.platLoops n L := by
  obtain ⟨φ, hφ⟩ := TemperleyLiebB.TL.exists_algHom_of_relations (k := R) (δ := u + v)
    (n := 2 * n) (fun i => T u v i) (fun i _ => T_mul_self u v huv i)
    (fun i j _ _ hij => by
      rcases hij with rfl | rfl
      · exact T_braid' u v huv j
      · exact T_braid u v huv i)
    (fun i j _ _ hij => T_comm u v hij)
  have hgen : ∀ i, i + 1 < 2 * n →
      φ (TemperleyLiebB.TL.genOrOne R (u + v) (2 * n) i) = T u v i := fun i hi => by
    rw [TemperleyLiebB.TL.genOrOne_of_lt hi, hφ]
  have hW : φ (((Braid.capWord n).map (TemperleyLiebB.TL.genOrOne R (u + v) (2 * n))).prod) =
      rep u v huv (2 * n) (cupCap R (u + v) (2 * n) n) := by
    rw [cupCap, dif_pos le_rfl, map_list_prod, map_list_prod, List.map_map]
    congr 1
    refine List.ext_getElem (by simp [Braid.capWord]) fun l h1 h2 => ?_
    have hl : l < n := by simpa [Braid.capWord] using h1
    simp [Braid.capWord, hgen (2 * l) (by omega), rep_e]
  have hL : φ ((L.map fun i : Fin (2 * n - 1) =>
      TemperleyLiebB.TL.genOrOne R (u + v) (2 * n) i.val).prod) =
      (L.map fun i : Fin (2 * n - 1) => T u v (i : ℕ)).prod := by
    rw [map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    exact hgen i (by omega)
  have key := congrArg φ (Braid.capWord_mul_word_mul_capWord R (u + v) n L)
  rw [map_mul, map_mul, map_smul, hW, hL] at key
  have h := congrFun (LinearMap.congr_fun key (Set.indicator {comb n} 1)) (comb n)
  rw [Module.End.mul_apply, Module.End.mul_apply, LinearMap.smul_apply, rep_cupCap_indicator,
    map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, rep_cupCap_apply huv le_rfl]
    at h
  have hc : cupVector v n (comb n) = 1 := by
    rw [cupVector, if_pos fun x hx => by simp [comb]; omega]
    refine Finset.prod_eq_one fun j hj => ?_
    have := Finset.mem_range.1 hj
    simp [comb, this, Nat.add_mod]
  have hone : ∏ j ∈ Finset.range n,
      (if comb n (2 * j) = comb n (2 * j + 1) then (0 : R)
        else if comb n (2 * j) then 1 else v) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    have := Finset.mem_range.1 hj
    simp [comb, this, Nat.add_mod]
  rw [hone, one_mul, hc, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one] at h
  apply ((IsUnit.of_mul_eq_one v huv).pow n).mul_left_cancel
  rw [show capPairing u n _ = pairPairing u n _ (comb n) from rfl, h]
  ring

/-- The operator of a braid word in the vertex model: the letter `(i, true)` gives
`A + A⁻¹ T i`, its inverse `A T i + A⁻¹`. -/
def platOperator (A : Rˣ) {m : ℕ} (w : List (Fin m × Bool)) :
    Module.End R ((ℕ → Bool) → R) :=
  (w.map fun x =>
    if x.2 then (A : R) • 1 + ((A⁻¹ : Rˣ) : R) • T (-(A : R) ^ 2) (-((A⁻¹ : Rˣ) : R) ^ 2) x.1
    else (A : R) • T (-(A : R) ^ 2) (-((A⁻¹ : Rˣ) : R) ^ 2) x.1 + ((A⁻¹ : Rˣ) : R) • 1).prod

/-- The operator of a word as a sum over the states of the word. -/
theorem platOperator_eq_sum (A : Rˣ) {m : ℕ} (w : List (Fin m × Bool)) :
    platOperator A w = ∑ s : Fin w.length → Bool,
      ((A : R) ^ (Finset.univ.filter fun l => s l = false).card *
        ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun l => s l = true).card) •
      ((JonesApproximation.stateWord w s).map fun i : Fin m =>
        T (-(A : R) ^ 2) (-((A⁻¹ : Rˣ) : R) ^ 2) (i : ℕ)).prod := by
  induction w with
  | nil => simp [platOperator, JonesApproximation.stateWord_nil]
  | cons x w ih =>
    rw [platOperator, List.map_cons, List.prod_cons]
    change _ * platOperator A w = ∑ s : Fin (w.length + 1) → Bool, _
    rw [ih, ← (Fin.consEquiv fun _ : Fin (w.length + 1) => Bool).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.length_cons,
      JonesApproximation.stateWord_cons_cons]
    erw [JonesApproximation.card_filter_cons_eq, JonesApproximation.card_filter_cons_eq,
      JonesApproximation.card_filter_cons_eq, JonesApproximation.card_filter_cons_eq]
    obtain ⟨i, f⟩ := x
    cases f <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true,
        List.singleton_append, List.nil_append, List.map_cons, List.prod_cons, pow_add, pow_one,
        pow_zero, add_mul, smul_mul_assoc, one_mul, mul_smul_comm] <;>
      module

/-- **The plat formula in the vertex model.** For a braid word on `2n` strands, `n ≥ 1`, the
pairing of the caps with the operator of the word applied to the cups is the Kauffman bracket of
the plat closure, that is `(-A² - A⁻²)` times its normalised state sum. -/
theorem capPairing_platOperator (A : Rˣ) {n : ℕ} (hn : 1 ≤ n)
    (w : List (Fin (2 * n - 1) × Bool)) :
    capPairing (-(A : R) ^ 2) n (platOperator A w (cupVector (-((A⁻¹ : Rˣ) : R) ^ 2) n)) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * normBracket A (Braid.platClosure n w) := by
  have huv : -(A : R) ^ 2 * -((A⁻¹ : Rˣ) : R) ^ 2 = 1 := by
    rw [neg_mul_neg, ← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow]
  rw [delta_mul_normBracket A _
    (JonesApproximation.platClosure_numCrossings_pos_or_loops_pos hn w)]
  rw [platOperator_eq_sum, LinearMap.sum_apply]
  simp only [capPairing, pairPairing, Finset.sum_apply, Finset.mul_sum, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  unfold bracketAt
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Braid.numCircles_platClosure_eq_platLoops w s, sub_eq_add_neg,
    ← capPairing_wordOperator huv n (JonesApproximation.stateWord w s), capPairing, pairPairing,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  ring_nf
  rfl

end VertexModel

end TemperleyLieb

end
