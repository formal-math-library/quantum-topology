import Canon.Lemmas.LinkPoly.PlatVertexModel
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Functionals with the exchange rules of rays give the Jones polynomial of a plat closure

Let `q = A⁻⁴`, let permutations `σ i` of a set `M` stand for the generators of the braid group on
`2n` strands, and let `ψ J`, for the `n`-element sets `J` of strands, be functions on `M` such that

* `ψ J (σ i y) = ψ J y` when `J` holds both or none of `i`, `i + 1`;
* `ψ J (σ i y) = (1 - q) ψ J y + q ψ J' y` when `J` holds `i` only, `J'` having `i + 1` instead;
* `ψ J (σ i y) = ψ J' y` when `J` holds `i + 1` only, `J'` having `i` instead.

If on a point `T` the value of `ψ J` is the product over the pairs `2j`, `2j + 1` of `-q` for the
even and `1` for the odd strand chosen, and zero when a pair is missed, then the alternating sum of
the `ψ J` over the choices of one strand from each pair, at the image of `T` under a word, is
`A^(-(e + 2n))` times the Kauffman bracket of the plat closure of the word, `e` the exponent sum
(`TemperleyLieb.VertexModel.altSum_act_eq`), and gives its Jones polynomial
(`TemperleyLieb.VertexModel.mul_jonesAt_eq_zpow_mul_altSum`). These are the properties of the
intersection numbers with rays below the punctures in Bigelow's definition of the Jones polynomial,
at `t = -q⁻¹`.

The function that gives a spin state the value `A^(2 ∑ positions of ups) ψ (downs)` turns the rules
into the operator of the vertex model, divided by `A` to the exponent sum.
-/

noncomputable section

namespace TemperleyLieb

namespace VertexModel

open Diagram LinkPoly

variable {R : Type*} [CommRing R] {n : ℕ} {M : Type*}

/-- The strands of one spin state with spin down. -/
def downs (n : ℕ) (s : ℕ → Bool) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun x => s x = false

/-- Membership of `downs`. -/
theorem mem_downs {s : ℕ → Bool} {x : Fin (2 * n)} : x ∈ downs n s ↔ s x = false := by
  simp [downs]

/-- The state has as many ups as pairs, and none beyond the pairs. -/
def IsBalanced (n : ℕ) (s : ℕ → Bool) : Prop :=
  ups (2 * n) s = n ∧ ∀ x, 2 * n ≤ x → s x = false

/-- An exchange inside the first `2n` spins keeps a state balanced. -/
theorem isBalanced_flip {i : ℕ} (hi : i + 1 < 2 * n) (s : ℕ → Bool) :
    IsBalanced n (flip s i) ↔ IsBalanced n s := by
  unfold IsBalanced
  rw [ups_flip s hi]
  refine and_congr_right fun _ => forall₂_congr fun x hx => ?_
  rw [flip_of_ne s (by omega) (by omega)]

/-- A balanced state has `n` downs. -/
theorem card_downs {s : ℕ → Bool} (h : IsBalanced n s) : (downs n s).card = n := by
  have h1 : (Finset.univ.filter fun x : Fin (2 * n) => s x = true).card = ups (2 * n) s := by
    rw [ups, ← Finset.card_map Fin.valEmbedding]
    congr 1
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    exact ⟨fun ⟨a, ha, e⟩ => e ▸ ⟨a.isLt, ha⟩, fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * n))))
    (fun x => s x = true)
  rw [h1, h.1, Finset.card_univ, Fintype.card_fin] at h2
  simp only [Bool.not_eq_true] at h2
  rw [downs]
  omega

/-- The downs after an exchange of a down with an up. -/
theorem downs_flip {a b : Fin (2 * n)} (hab : (b : ℕ) = a + 1) {s : ℕ → Bool}
    (ha : s a = false) (hb : s b = true) :
    downs n (flip s a) = insert b ((downs n s).erase a) := by
  ext x
  simp only [mem_downs, Finset.mem_insert, Finset.mem_erase, ne_eq, Fin.ext_iff]
  by_cases h1 : (x : ℕ) = a
  · rw [h1, flip_left, ← hab, hb]
    simp
    omega
  · by_cases h2 : (x : ℕ) = a + 1
    · rw [h2, flip_right, ha]
      simp [hab]
    · rw [flip_of_ne s h1 h2]
      simp [hab, h1, h2]

/-- The downs after an exchange of an up with a down. -/
theorem downs_flip' {a b : Fin (2 * n)} (hab : (b : ℕ) = a + 1) {s : ℕ → Bool}
    (ha : s a = true) (hb : s b = false) :
    downs n (flip s a) = insert a ((downs n s).erase b) := by
  ext x
  simp only [mem_downs, Finset.mem_insert, Finset.mem_erase, ne_eq, Fin.ext_iff]
  by_cases h1 : (x : ℕ) = a
  · rw [h1, flip_left, ← hab, hb]
    simp
  · by_cases h2 : (x : ℕ) = a + 1
    · rw [h2, flip_right, ha]
      simp [hab]
    · rw [flip_of_ne s h1 h2]
      simp [hab, h1, h2]

/-- The sum of the positions of the ups among the first `2n` spins. -/
def upPositions (n : ℕ) (s : ℕ → Bool) : ℕ :=
  ∑ x ∈ Finset.range (2 * n), if s x then x else 0

/-- Moving an up one place to the left lowers the sum of their positions by one. -/
theorem upPositions_flip {i : ℕ} (hi : i + 1 < 2 * n) {s : ℕ → Bool} (hl : s i = false)
    (hr : s (i + 1) = true) : upPositions n (flip s i) + 1 = upPositions n s := by
  unfold upPositions
  have hmem : i + 1 ∈ (Finset.range (2 * n)).erase i :=
    Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 hi⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 (show i < 2 * n by omega)),
    ← Finset.add_sum_erase _ _ hmem,
    ← Finset.add_sum_erase _ (fun x => if s x then x else 0)
      (Finset.mem_range.2 (show i < 2 * n by omega)),
    ← Finset.add_sum_erase _ (fun x => if s x then x else 0) hmem, flip_left, flip_right, hl, hr]
  have hrest : ∀ x ∈ ((Finset.range (2 * n)).erase i).erase (i + 1),
      (if flip s i x then x else 0) = if s x then x else 0 := fun x hx => by
    rw [Finset.mem_erase, Finset.mem_erase] at hx
    rw [flip_of_ne s hx.2.1 hx.1]
  rw [Finset.sum_congr rfl hrest]
  simp
  omega

open Classical in
/-- The spin function of a point: at a balanced state, `A` to twice the sum of the positions of
the ups, times the value of the functional of the downs. -/
def spinFunction (A : Rˣ) (n : ℕ) (ψ : Finset (Fin (2 * n)) → M → R) (y : M) (s : ℕ → Bool) : R :=
  if IsBalanced n s then (A : R) ^ (2 * upPositions n s) * ψ (downs n s) y else 0

/-- The three exchange rules between permutations `σ i` and functionals `ψ J` of `n`-element sets
of strands, with parameter `q`. -/
structure ExchangeRules (q : R) (σ : Fin (2 * n - 1) → Equiv.Perm M)
    (ψ : Finset (Fin (2 * n)) → M → R) : Prop where
  /-- Both or none of the exchanged strands chosen. -/
  same : ∀ (i : Fin (2 * n - 1)) (a b : Fin (2 * n)), (a : ℕ) = i → (b : ℕ) = i + 1 →
    ∀ J : Finset (Fin (2 * n)), J.card = n → (a ∈ J ↔ b ∈ J) → ∀ y, ψ J (σ i y) = ψ J y
  /-- The left strand chosen. -/
  left : ∀ (i : Fin (2 * n - 1)) (a b : Fin (2 * n)), (a : ℕ) = i → (b : ℕ) = i + 1 →
    ∀ J : Finset (Fin (2 * n)), J.card = n → a ∈ J → b ∉ J → ∀ y,
      ψ J (σ i y) = (1 - q) * ψ J y + q * ψ (insert b (J.erase a)) y
  /-- The right strand chosen. -/
  right : ∀ (i : Fin (2 * n - 1)) (a b : Fin (2 * n)), (a : ℕ) = i → (b : ℕ) = i + 1 →
    ∀ J : Finset (Fin (2 * n)), J.card = n → b ∈ J → a ∉ J → ∀ y,
      ψ J (σ i y) = ψ (insert a (J.erase b)) y

variable {A : Rˣ} {σ : Fin (2 * n - 1) → Equiv.Perm M} {ψ : Finset (Fin (2 * n)) → M → R}

/-- A generator acts on spin functions as the vertex model, divided by `A`. -/
theorem spinFunction_apply (h : ExchangeRules (((A⁻¹ : Rˣ) : R) ^ 4) σ ψ) (i : Fin (2 * n - 1))
    (y : M) : spinFunction A n ψ (σ i y) = spinFunction A n ψ y + ((A⁻¹ : Rˣ) : R) ^ 2 •
      T (-(A : R) ^ 2) (-((A⁻¹ : Rˣ) : R) ^ 2) i (spinFunction A n ψ y) := by
  have hi : (i : ℕ) + 1 < 2 * n := by omega
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  funext s
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, T_apply]
  simp only [spinFunction]
  by_cases hs : IsBalanced n s
  · let a : Fin (2 * n) := ⟨i, by omega⟩
    let b : Fin (2 * n) := ⟨i + 1, hi⟩
    simp only [if_pos hs, if_pos ((isBalanced_flip hi s).2 hs)]
    cases hl : s i <;> cases hr : s (i + 1) <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true]
    · rw [h.same i a b rfl rfl _ (card_downs hs) (by simp [mem_downs, a, b, hl, hr]) y]
      ring
    · have he : downs n (flip s i) = insert b ((downs n s).erase a) :=
        downs_flip (a := a) (b := b) rfl hl hr
      have hp := upPositions_flip hi hl hr
      rw [h.left i a b rfl rfl _ (card_downs hs) (by simp [mem_downs, a, hl])
        (by simp [mem_downs, b, hr]) y, he, ← hp, Nat.mul_add, mul_one, pow_add]
      grobner
    · have he : downs n (flip s i) = insert a ((downs n s).erase b) :=
        downs_flip' (a := a) (b := b) rfl hl hr
      have hp : upPositions n s + 1 = upPositions n (flip s i) := by
        have := upPositions_flip (s := flip s i) hi (by rw [flip_left, hr])
          (by rw [flip_right, hl])
        rwa [flip_flip] at this
      rw [h.right i a b rfl rfl _ (card_downs hs) (by simp [mem_downs, b, hr])
        (by simp [mem_downs, a, hl]) y, he, ← hp, Nat.mul_add, mul_one, pow_add]
      grobner
    · rw [h.same i a b rfl rfl _ (card_downs hs) (by simp [mem_downs, a, b, hl, hr]) y]
      ring
  · simp only [if_neg hs, if_neg fun hb => hs ((isBalanced_flip hi s).1 hb), mul_zero, add_zero,
      ite_self]

/-- A word acts on spin functions as its operator in the vertex model, divided by `A` to the
exponent sum. -/
theorem spinFunction_word (h : ExchangeRules (((A⁻¹ : Rˣ) : R) ^ 4) σ ψ)
    (w : List (Fin (2 * n - 1) × Bool)) (y : M) :
    spinFunction A n ψ ((w.map fun x => if x.2 then σ x.1 else (σ x.1).symm).prod y) =
      ((A ^ (-(w.map fun x => if x.2 then (1 : ℤ) else -1).sum) : Rˣ) : R) •
        platOperator A w (spinFunction A n ψ y) := by
  induction w with
  | nil => simp [platOperator]
  | cons x w ih =>
    obtain ⟨i, c⟩ := x
    have huv : -(A : R) ^ 2 * -((A⁻¹ : Rˣ) : R) ^ 2 = 1 := by
      rw [neg_mul_neg, ← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow]
    rw [platOperator, List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      List.sum_cons, Equiv.Perm.mul_apply, Module.End.mul_apply, ← platOperator]
    generalize hz : (w.map fun x => if x.2 then σ x.1 else (σ x.1).symm).prod y = z at ih
    rw [neg_add, zpow_add, Units.val_mul, mul_smul, ← map_smul, ← ih]
    cases c
    · have hinv := spinFunction_apply h i ((σ i).symm z)
      rw [Equiv.apply_symm_apply] at hinv
      simp only [Bool.false_eq_true, if_false, neg_neg, zpow_one]
      rw [hinv]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, map_add,
        map_smul]
      have hT := LinearMap.congr_fun
        (T_mul_self (-(A : R) ^ 2) (-((A⁻¹ : Rˣ) : R) ^ 2) huv (i : ℕ))
        (spinFunction A n ψ ((σ i).symm z))
      rw [Module.End.mul_apply, LinearMap.smul_apply] at hT
      rw [hT]
      have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
      match_scalars <;> grobner
    · simp only [if_true, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
        zpow_neg_one, spinFunction_apply h i z]
      have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
      match_scalars <;> grobner

/-- The strands chosen by `ε`, the odd strand of pair `j` when `ε j` holds. -/
def chosen (ε : Fin n → Bool) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun x => (ε ⟨(x : ℕ) / 2, by omega⟩ = true ↔ (x : ℕ) % 2 = 1)

/-- The alternating sum of the functionals over the choices of one strand from each pair. -/
def altSum (ψ : Finset (Fin (2 * n)) → M → R) (y : M) : R :=
  ∑ ε : Fin n → Bool, (-1) ^ (Finset.univ.filter fun j => ε j = true).card * ψ (chosen ε) y

/-- The state of a choice of spins in the pairs is balanced. -/
theorem isBalanced_override (ε : Fin n → Bool) : IsBalanced n (override n ε (comb n)) := by
  refine ⟨?_, fun x hx => by
    simp [override, comb, show ¬ x / 2 < n by omega, show ¬ x < 2 * n by omega]⟩
  unfold ups
  refine Finset.card_eq_of_bijective
    (fun j hj => if ε ⟨j, hj⟩ then 2 * j else 2 * j + 1) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    refine ⟨x / 2, by omega, ?_⟩
    have h2 := hx.2
    simp only [override, dif_pos (show x / 2 < n by omega)] at h2
    split_ifs at h2 with hp
    · simp only [h2, if_true]; omega
    · simp only [Bool.not_eq_true'] at h2
      simp only [h2, Bool.false_eq_true, if_false]
      omega
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by split_ifs <;> omega, ?_⟩
    cases hb : ε ⟨j, hj⟩
    · simp [override, show (2 * j + 1) / 2 = j by omega, hj, hb, Nat.add_mod]
    · simp [override, show 2 * j / 2 = j by omega, hj, hb]
  · intro a b ha hb hab
    split_ifs at hab <;> omega

/-- The downs of the state of a choice of spins are the chosen strands. -/
theorem downs_override (ε : Fin n → Bool) : downs n (override n ε (comb n)) = chosen ε := by
  ext x
  have hx : (x : ℕ) / 2 < n := by omega
  simp only [mem_downs, chosen, Finset.mem_filter, Finset.mem_univ, true_and, override, dif_pos hx]
  rcases Nat.mod_two_eq_zero_or_one (x : ℕ) with h | h <;> simp [h]

/-- The sum of the positions of the ups of a choice of spins. -/
theorem upPositions_override (ε : Fin n → Bool) :
    upPositions n (override n ε (comb n)) =
      (∑ j ∈ Finset.range n, 2 * j) + (Finset.univ.filter fun j => ε j = false).card := by
  have hsum : ∀ (g : ℕ → ℕ) (m : ℕ), ∑ x ∈ Finset.range (2 * m), g x =
      ∑ j ∈ Finset.range m, (g (2 * j) + g (2 * j + 1)) := by
    intro g m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ]
      ring
  rw [upPositions, hsum, Finset.card_filter, Finset.sum_range, Finset.sum_range (fun j => 2 * j),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases hb : ε j <;>
    simp [override, show 2 * (j : ℕ) / 2 = j by omega, show (2 * (j : ℕ) + 1) / 2 = j by omega,
      hb, Nat.add_mod]

/-- The pairing with the caps of a spin function is the alternating sum. -/
theorem capPairing_spinFunction (A : Rˣ) (ψ : Finset (Fin (2 * n)) → M → R) (y : M) :
    capPairing (-(A : R) ^ 2) n (spinFunction A n ψ y) =
      (A : R) ^ (2 * ((∑ j ∈ Finset.range n, 2 * j) + n)) * altSum ψ y := by
  rw [altSum, Finset.mul_sum, capPairing, pairPairing]
  refine Finset.sum_congr rfl fun ε _ => ?_
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun j => ε j = true)
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  simp only [Bool.not_eq_true] at hcard
  rw [spinFunction, if_pos (isBalanced_override ε), downs_override, upPositions_override,
    Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, neg_pow, ← pow_mul]
  rw [show 2 * ((∑ j ∈ Finset.range n, 2 * j) + n) = 2 * ((∑ j ∈ Finset.range n, 2 * j) +
    (Finset.univ.filter fun j => ε j = false).card) +
    2 * (Finset.univ.filter fun j => ε j = true).card by omega]
  ring

/-- The spin function of a point with the values of the standard torus is the vector of cups. -/
theorem spinFunction_eq_cupVector (A : Rˣ) {y : M}
    (hy : ∀ J : Finset (Fin (2 * n)), J.card = n → ψ J y = ∏ j : Fin n,
      if (⟨2 * (j : ℕ), by omega⟩ : Fin (2 * n)) ∈ J then
        (if (⟨2 * (j : ℕ) + 1, by omega⟩ : Fin (2 * n)) ∈ J then 0 else -((A⁻¹ : Rˣ) : R) ^ 4)
      else if (⟨2 * (j : ℕ) + 1, by omega⟩ : Fin (2 * n)) ∈ J then 1 else 0) :
    spinFunction A n ψ y =
      (A : R) ^ (2 * ∑ j ∈ Finset.range n, 2 * j) •
        cupVector (-((A⁻¹ : Rˣ) : R) ^ 2) n := by
  funext s
  rw [Pi.smul_apply, smul_eq_mul, spinFunction, cupVector]
  by_cases hout : ∀ x, 2 * n ≤ x → s x = false
  · rw [if_pos hout]
    by_cases hpair : ∃ j < n, s (2 * j) = s (2 * j + 1)
    · obtain ⟨j, hj, he⟩ := hpair
      rw [Finset.prod_eq_zero (Finset.mem_range.2 hj) (by rw [if_pos he]), mul_zero]
      split_ifs with hb
      · rw [hy _ (card_downs hb), Finset.prod_eq_zero (Finset.mem_univ (⟨j, hj⟩ : Fin n)), mul_zero]
        cases h1 : s (2 * j) <;> rw [h1] at he <;> simp [mem_downs, h1, ← he]
      · rfl
    · push Not at hpair
      let ε : Fin n → Bool := fun j => s (2 * j)
      have hse : s = override n ε (comb n) := by
        funext x
        by_cases hx : x / 2 < n
        · have := hpair (x / 2) hx
          simp only [override, dif_pos hx, ε]
          split_ifs with hp
          · rw [show 2 * (x / 2) = x by omega]
          · rw [show 2 * (x / 2) + 1 = x by omega] at this
            revert this
            cases s (2 * (x / 2)) <;> cases s x <;> simp
        · simp [override, dif_neg hx, comb, show ¬ x < 2 * n by omega, hout x (by omega)]
      have hb : IsBalanced n s := hse ▸ isBalanced_override ε
      have hup := upPositions_override ε
      rw [← hse, Finset.card_filter] at hup
      rw [if_pos hb, hy _ (card_downs hb), hup, Finset.prod_range, Nat.mul_add, pow_add,
        mul_assoc, Finset.mul_sum (a := 2) (f := fun j : Fin n => if ε j = false then 1 else 0),
        ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      have hne := hpair j j.isLt
      have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
      cases h1 : s (2 * (j : ℕ)) <;> rw [h1] at hne <;>
        cases h2 : s (2 * (j : ℕ) + 1) <;> rw [h2] at hne <;>
        simp [mem_downs, h1, h2, ε] at hne ⊢
      grobner
  · rw [if_neg hout, mul_zero, if_neg fun hb => hout hb.2]

/-- **Functionals with the exchange rules give the Kauffman bracket of the plat closure.** -/
theorem altSum_act_eq (h : ExchangeRules (((A⁻¹ : Rˣ) : R) ^ 4) σ ψ) (hn : 1 ≤ n) {y : M}
    (hy : ∀ J : Finset (Fin (2 * n)), J.card = n → ψ J y = ∏ j : Fin n,
      if (⟨2 * (j : ℕ), by omega⟩ : Fin (2 * n)) ∈ J then
        (if (⟨2 * (j : ℕ) + 1, by omega⟩ : Fin (2 * n)) ∈ J then 0 else -((A⁻¹ : Rˣ) : R) ^ 4)
      else if (⟨2 * (j : ℕ) + 1, by omega⟩ : Fin (2 * n)) ∈ J then 1 else 0)
    (w : List (Fin (2 * n - 1) × Bool)) :
    altSum ψ ((w.map fun x => if x.2 then σ x.1 else (σ x.1).symm).prod y) =
      ((A ^ (-((w.map fun x => if x.2 then (1 : ℤ) else -1).sum + 2 * (n : ℤ))) : Rˣ) : R) *
        ((-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * normBracket A (Braid.platClosure n w)) := by
  have e := capPairing_spinFunction A ψ
    ((w.map fun x => if x.2 then σ x.1 else (σ x.1).symm).prod y)
  have hsmul : ∀ (c : R) (f : (ℕ → Bool) → R),
      capPairing (-(A : R) ^ 2) n (c • f) = c * capPairing (-(A : R) ^ 2) n f := fun c f => by
    simp only [capPairing, pairPairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ε _ => by ring
  rw [spinFunction_word h, spinFunction_eq_cupVector A hy, map_smul, hsmul, hsmul,
    capPairing_platOperator A hn w, Nat.mul_add, pow_add, mul_assoc] at e
  generalize hP : (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) *
    normBracket A (Braid.platClosure n w) = P at e ⊢
  generalize hC : (A : R) ^ (2 * ∑ j ∈ Finset.range n, 2 * j) = C at e
  have hCu : IsUnit C := hC ▸ A.isUnit.pow _
  have e' : (A : R) ^ (2 * n) *
      altSum ψ ((w.map fun x => if x.2 then σ x.1 else (σ x.1).symm).prod y) =
      ((A ^ (-(w.map fun x => if x.2 then (1 : ℤ) else -1).sum) : Rˣ) : R) * P := by
    apply hCu.mul_left_cancel
    rw [← e]
    ring
  apply (A.isUnit.pow (2 * n)).mul_left_cancel
  rw [e', ← mul_assoc, neg_add, zpow_add, Units.val_mul, mul_left_comm ((A : R) ^ (2 * n))]
  congr 1
  rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
  simp

/-- **Functionals with the exchange rules give the Jones polynomial of the plat closure**: the
Jones polynomial at `A⁻²` as square root of its variable, times `-A² - A⁻²`, is
`(-A³)^(-writhe) A^(e + 2n)` times the alternating sum. -/
theorem mul_jonesAt_eq_zpow_mul_altSum (h : ExchangeRules (((A⁻¹ : Rˣ) : R) ^ 4) σ ψ)
    (hn : 1 ≤ n) {y : M}
    (hy : ∀ J : Finset (Fin (2 * n)), J.card = n → ψ J y = ∏ j : Fin n,
      if (⟨2 * (j : ℕ), by omega⟩ : Fin (2 * n)) ∈ J then
        (if (⟨2 * (j : ℕ) + 1, by omega⟩ : Fin (2 * n)) ∈ J then 0 else -((A⁻¹ : Rˣ) : R) ^ 4)
      else if (⟨2 * (j : ℕ) + 1, by omega⟩ : Fin (2 * n)) ∈ J then 1 else 0)
    (w : List (Fin (2 * n - 1) × Bool)) (o : (Braid.platClosure n w).Orientation) :
    (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * jonesAt (A⁻¹ ^ 2) (Braid.platClosure n w) o =
      (((-A ^ 3) ^ (-(Braid.platClosure n w).writhe o) : Rˣ) : R) *
        ((A ^ ((w.map fun x => if x.2 then (1 : ℤ) else -1).sum + 2 * (n : ℤ)) : Rˣ) : R) *
        altSum ψ ((w.map fun x => if x.2 then σ x.1 else (σ x.1).symm).prod y) := by
  rw [altSum_act_eq h hn hy w, jonesAt_eq_zpow_mul_normBracket, mul_assoc, ← mul_assoc
    ((A ^ ((w.map fun x => if x.2 then (1 : ℤ) else -1).sum + 2 * (n : ℤ)) : Rˣ) : R),
    ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_mul]
  ring

end VertexModel

end TemperleyLieb

end
