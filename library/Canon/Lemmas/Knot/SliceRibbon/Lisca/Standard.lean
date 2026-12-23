/-
Embedded strings of negative excess.
-/
import Canon.Lemmas.Knot.SliceRibbon.Lisca.LevelOne
import Canon.Lemmas.Knot.SliceRibbon.Lisca.Fraction
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Embedded strings of negative excess give ribbon pairs

A string that embeds is the Gram matrix of a configuration that is one path, hence irreducible and,
its excess being negative, without bridges.  The classification leaves one of the shapes; a set of
columns meeting every row evenly makes the numerator even.

## Main results

* `Knot.SliceRibbon.Lisca.exists_isRibbonPair_of_embeds`: Lisca's theorem on strings.
-/

open Finset Matrix

namespace Knot.SliceRibbon.Lisca

variable {v : ℕ → ℕ → ℤ} {R C : Finset ℕ}

/-- A list without repetitions in steps of one runs through an interval, up or down. -/
theorem eq_range'_of_isChain {l : List ℕ} (hn : l.Nodup)
    (hc : l.IsChain fun x y => y = x + 1 ∨ x = y + 1) :
    ∃ b, l = List.range' b l.length ∨ l = (List.range' b l.length).reverse := by
  induction l with
  | nil => exact ⟨0, .inl rfl⟩
  | cons x l ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.1 hn
    rw [List.isChain_cons] at hc
    obtain ⟨b, hb⟩ := ih hn hc.2
    rcases hm : l.length with _ | m
    · exact ⟨x, .inl (by simp [List.length_eq_zero_iff.1 hm])⟩
    simp only [hm] at hb
    rw [List.length_cons, hm]
    rcases hb with e | e
    · have hh : l.head? = some b := by rw [e]; rfl
      rcases hc.1 b hh with c | c
      · exact ⟨x, .inl (by rw [e, c, List.range'_succ (s := x) (n := m + 1)])⟩
      · have : m = 0 := by
          by_contra hne
          exact hx (e ▸ List.mem_range'_1.2 (by omega))
        subst this
        exact ⟨b, .inr (by simp [e, c, List.range'_succ])⟩
    · have hh : l.head? = some (b + m) := by
        rw [e, List.head?_reverse, List.range'_1_concat]
        simp
      rcases hc.1 _ hh with c | c
      · have : m = 0 := by
          by_contra hne
          exact hx (e ▸ List.mem_reverse.2 (List.mem_range'_1.2 (by omega)))
        subst this
        exact ⟨x, .inl (by simp [e, List.range'_succ]; omega)⟩
      · exact ⟨b, .inr (by
          rw [e, List.range'_1_concat (n := m + 1), List.reverse_append, c]
          simp [Nat.add_assoc])⟩

/-- The rows `0, …, n - 1` along one path can be listed in two orders only. -/
theorem IsStd.eq_range {n : ℕ} {Z : List ℕ} (hZ : IsStd v (range n) C Z) :
    Z = List.range n ∨ Z = (List.range n).reverse := by
  obtain ⟨b, hb⟩ := eq_range'_of_isChain hZ.nodup
    (hZ.chain.imp fun _ _ ha => ha.imp (fun e => e.1) fun e => e.1)
  have hlen : Z.length = n := by
    rw [← List.toFinset_card_of_nodup hZ.nodup, hZ.rows, card_range]
  rw [hlen] at hb
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact .inl (by rw [List.length_eq_zero_iff.1 hlen]; rfl)
  obtain rfl : b = 0 := by
    have hmem : ∀ x, x ∈ List.range' b n ↔ x < n := fun x => by
      rw [← mem_range, ← hZ.rows, List.mem_toFinset]
      rcases hb with e | e <;> simp [e]
    have := (hmem 0).2 hn
    rw [List.mem_range'_1] at this
    omega
  rwa [List.range_eq_range']

/-- One path is irreducible. -/
theorem IsStd.irreducible {Z : List ℕ} (hZ : IsStd v R C Z) : Irreducible v R C := by
  intro T hT hne hcl
  have step : ∀ x y, Adj v R C x y → (x ∈ T ↔ y ∈ T) := fun x y ha => by
    obtain ⟨hxR, hyR, -, hip, -⟩ := ha.spec
    obtain ⟨k, hk, hk0⟩ : ∃ k ∈ C, v x k * v y k ≠ 0 :=
      exists_ne_zero_of_sum_ne_zero (by rw [← ip, hip]; decide)
    rw [mul_ne_zero_iff] at hk0
    exact ⟨fun h => hcl x h y hyR k hk hk0.1 hk0.2, fun h => hcl y h x hxR k hk hk0.2 hk0.1⟩
  have key : ∀ l : List ℕ, l.IsChain (Adj v R C) → (∃ x ∈ l, x ∈ T) → ∀ x ∈ l, x ∈ T := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hl hex
      rw [List.isChain_cons] at hl
      suffices ha : a ∈ T by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ha
        rcases l with _ | ⟨b, l⟩
        · simp at hx
        · exact ih hl.2 ⟨b, List.mem_cons_self, (step a b (hl.1 b rfl)).1 ha⟩ x hx
      obtain ⟨x, hx, hxT⟩ := hex
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hxT
      rcases l with _ | ⟨b, l⟩
      · simp at hx
      · exact (step a b (hl.1 b rfl)).2 (ih hl.2 ⟨x, hx, hxT⟩ b List.mem_cons_self)
  obtain ⟨x, hx⟩ := hne
  refine subset_antisymm hT fun y hy => key Z hZ.chain ⟨x, ?_, hx⟩ y ?_
  · rw [← List.mem_toFinset, hZ.rows]; exact hT hx
  · rwa [← List.mem_toFinset, hZ.rows]

/-- A single path of negative excess has no bridge. -/
theorem IsStd.bridges_eq_empty (h : IsConfig v R C) {Z : List ℕ} (hZ : IsStd v R C Z)
    (hI : configExcess v R C < 0) : bridges v R C = ∅ := by
  refine eq_empty_of_forall_notMem fun r hr => ?_
  obtain ⟨k, X, Y, P, hB⟩ := (mem_bridges.1 hr).exists_isBridged h
  have h3 : 3 ≤ ip v C r r := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h3⟩ := mem_bridges.1 hr
    exact h3
  have h' := hB.isConfig_cut h h3
  have hR : R \ (X ++ Y).toFinset = {r} := by
    refine eq_singleton_iff_unique_mem.2 ⟨hB.bridge_mem_cut, fun x hx => ?_⟩
    obtain ⟨hxR, hxn⟩ := IsBridged.mem_cut.1 hx
    have hxZ : x ∈ Z := List.mem_toFinset.1 (hZ.rows.symm ▸ hxR)
    have hrZ : r ∈ Z := List.mem_toFinset.1 (hZ.rows.symm ▸ hB.mem_rows r List.mem_cons_self)
    exact (List.mem_cons.1 (hB.closed.mem_of_isChain hZ.chain hrZ List.mem_cons_self x hxZ))
      |>.resolve_right hxn
  have hex := hB.configExcess_cut
  have hc := h'.card_eq
  rw [hR] at hex h' hc
  obtain ⟨d, hd⟩ := card_eq_one.1 (hc.symm.trans (card_singleton r))
  have h2 := h'.two_le r (mem_singleton_self r)
  rw [configExcess, sum_singleton] at hex
  simp only [hd, ip, sum_singleton] at hex h2
  have : 4 ≤ v r d * v r d := by
    rcases le_or_gt 2 (v r d) with e | e
    · nlinarith
    rcases le_or_gt (v r d) (-2) with e' | e'
    · nlinarith
    · rcases (show v r d = -1 ∨ v r d = 0 ∨ v r d = 1 by omega) with e | e | e <;> simp [e] at h2
  omega

/-- A single path of negative excess is one of the shapes. -/
theorem IsStd.shapes (h : IsConfig v R C) {Z : List ℕ} (hZ : IsStd v R C Z)
    (hI : configExcess v R C < 0) :
    IsTypeA v R C ∨ IsShape v R C ∨ IsShapeMinusOne v R C := by
  have hirr := hZ.irreducible
  have hnb := hZ.bridges_eq_empty h hI
  have hl : level v R C = configExcess v R C := by rw [level, hnb]; simp
  have := neg_three_le_level h hirr
  rcases (show configExcess v R C = -3 ∨ configExcess v R C = -2 ∨ configExcess v R C = -1 by
    omega) with e | e | e
  · exact .inl (isTypeA_of_level_le h hirr (by omega)).2
  · rcases levelTwo h hirr hnb e with hP | ⟨hS, -⟩
    · exact (hP.not_isStd hZ).elim
    · exact .inr (.inl hS)
  · exact .inr (.inr (levelOne h hirr hZ hnb e))

/-- Weights that are all `2`. -/
theorem wts_eq_replicate {M : List ℕ} (hM : ∀ x ∈ M, ip v C x x = 2) :
    wts v C M = List.replicate M.length 2 :=
  List.eq_replicate_iff.2 ⟨List.length_map .., fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact hM x hx⟩

/-- The string of type A gives a ribbon pair. -/
theorem IsTypeA.exists_isRibbonPair (hA : IsTypeA v R C) : ∃ Z, IsStd v R C Z ∧
    ∃ p q : ℕ, ncfPair (wts v C Z) = ((p : ℤ), (q : ℤ)) ∧ IsRibbonPair p q := by
  obtain ⟨m, c, f, u, X, Y, hA⟩ := hA
  exact ⟨_, hA.isStd, by
    simpa [hA.two] using hA.grow.exists_isRibbonPair⟩

/-- The strings of the shapes of excess `-2` without an even set give ribbon pairs. -/
theorem IsShape.exists_isRibbonPair (hS : IsShape v R C) (hev : ¬ HasEvenShape v R C) :
    ∃ Z, IsStd v R C Z ∧
      ∃ p q : ℕ, ncfPair (wts v C Z) = ((p : ℤ), (q : ℤ)) ∧ IsRibbonPair p q := by
  rcases hS with hE | ⟨L, M, A, B, Cc, D, ca, cb, cm, hS⟩ | ⟨L, M, A, B, Cc, D, ca, cb, cm, hS⟩
  · exact absurd hE hev
  · refine ⟨_, hS.isStd, ?_⟩
    rw [wts_append, wts_cons, wts_cons, wts_cons, wts_cons, hS.wtA, hS.wtB, hS.wtC, hS.wtD,
      wts_eq_replicate fun x hx => hS.twos x (List.mem_append_left _ hx),
      wts_eq_replicate fun x hx => hS.twos x (List.mem_append_right _ hx)]
    exact exists_isRibbonPair_one _ _
  · refine ⟨_, hS.isStd, ?_⟩
    rw [wts_append, wts_cons, wts_cons, wts_cons, wts_cons, hS.wtA, hS.wtB, hS.wtC, hS.wtD,
      wts_eq_replicate fun x hx => hS.twos x (List.mem_append_left _ hx),
      wts_eq_replicate fun x hx => hS.twos x (List.mem_append_right _ hx)]
    exact exists_isRibbonPair_two _ _

/-- The strings of the shapes of excess `-1` give ribbon pairs. -/
theorem IsShapeMinusOne.exists_isRibbonPair (hS : IsShapeMinusOne v R C) : ∃ Z, IsStd v R C Z ∧
    ∃ p q : ℕ, ncfPair (wts v C Z) = ((p : ℤ), (q : ℤ)) ∧ IsRibbonPair p q := by
  rcases hS with ⟨A, B, Cc, E, M, N, cl, co, hS, hA, hC, hE, hM⟩ |
    ⟨A, B, Cc, E, M, N, cl, co, hS, hA, hB, hE, hM⟩ |
    ⟨A, B, Cc, D, E, M, N, cl, co, hS, hA, hB, hD, hE, hM⟩
  · refine ⟨_, hS.isStd, ?_⟩
    simp only [wts_append, wts_cons, List.cons_append, List.nil_append, List.append_assoc,
      hA, hS.weight, hC, hE, wts_eq_replicate hM, wts_eq_replicate hS.twos,
      add_comm (2 : ℤ) (N.length : ℤ)]
    exact exists_isRibbonPair_three _ _
  · refine ⟨_, hS.isStd, ?_⟩
    simp only [wts_append, wts_cons, List.cons_append, List.nil_append, List.append_assoc,
      hA, hS.weight, hB, hE, wts_eq_replicate hM, wts_eq_replicate hS.twos,
      add_comm (3 : ℤ) (N.length : ℤ)]
    exact exists_isRibbonPair_four _ _
  · refine ⟨_, hS.isStd.reverse, ?_⟩
    simp only [wts_reverse, wts_append, wts_cons, wts_nil, List.cons_append, List.nil_append,
      hA, hS.weight, hB, hD, hE, wts_eq_replicate hM, wts_eq_replicate hS.twos,
      add_comm (3 : ℤ) (N.length : ℤ), List.reverse_append, List.reverse_cons,
      List.reverse_replicate, List.append_assoc]
    exact exists_isRibbonPair_five _ _

/-- A vector killed by the rows of a chain is determined by its last entry. -/
theorem eq_mul_ncfPair {K : Type*} [CommRing K] (l : List ℤ) (f : ℕ → K)
    (hf : ∀ i (hi : i < l.length), (l[i] : K) * f (i + 1) = f i + f (i + 2))
    (hend : f (l.length + 1) = 0) :
    f 0 = (ncfPair l).1 * f l.length ∧ f 1 = (ncfPair l).2 * f l.length ∧
      (f l.length = 0 → ∀ i ≤ l.length, f i = 0) := by
  induction l generalizing f with
  | nil => exact ⟨by simp, by simpa using hend, fun h i hi => by simpa [Nat.le_zero.1 hi] using h⟩
  | cons a l ih =>
    obtain ⟨h0, h1, hz⟩ := ih (fun i => f (i + 1))
      (fun i hi => by
        have := hf (i + 1) (by simpa using hi)
        simp only [List.getElem_cons_succ] at this
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this) (by simpa using hend)
    have ha := hf 0 (by simp)
    simp only [List.length_cons, ncfPair_cons, List.getElem_cons_zero, zero_add] at *
    have e0 : f 0 = ((a * (ncfPair l).1 - (ncfPair l).2 : ℤ) : K) * f (l.length + 1) := by
      push_cast
      linear_combination -ha + (a : K) * h0 - h1
    refine ⟨e0, h0, fun hc i hi => ?_⟩
    rcases i with _ | i
    · rw [e0, hc, mul_zero]
    · exact hz hc i (by omega)

/-- A chain whose Gram matrix is singular modulo two has an even numerator. -/
theorem even_of_vecMul_chainGram {a : List ℤ} {y : Fin a.length → ZMod 2} (hy : y ≠ 0)
    (hG : y ᵥ* (chainGram a).map (Int.cast : ℤ → ZMod 2) = 0) : Even (ncfPair a).1 := by
  let f : ℕ → ZMod 2 := fun i => if h : 1 ≤ i ∧ i ≤ a.length then y ⟨i - 1, by omega⟩ else 0
  have hfy : ∀ j : Fin a.length, f (j + 1) = y j := fun j => by simp [f]
  have hend : f (a.length + 1) = 0 := dif_neg (by omega)
  have hrow : ∀ i (hi : i < a.length), (a[i] : ZMod 2) * f (i + 1) = f i + f (i + 2) := by
    intro i hi
    have hi0 := congrFun hG ⟨i, hi⟩
    simp only [vecMul, dotProduct, Matrix.map_apply, chainGram, Pi.zero_apply] at hi0
    have hg : ∀ j : Fin a.length, y j * ((if j = (⟨i, hi⟩ : Fin a.length) then a.get j else
        if (j : ℕ) + 1 = i ∨ i + 1 = j then -1 else 0 : ℤ) : ZMod 2) =
        (if (j : ℕ) = i then (a[i] : ZMod 2) * f (j + 1) else 0) -
          (if (j : ℕ) + 1 = i then f (j + 1) else 0) -
            if (j : ℕ) = i + 1 then f (j + 1) else 0 := by
      intro j
      rw [hfy]
      by_cases h1 : (j : ℕ) = i
      · have : j = ⟨i, hi⟩ := Fin.ext h1
        subst this
        simp [mul_comm]
      have h1' : j ≠ ⟨i, hi⟩ := fun e => h1 (congrArg Fin.val e)
      by_cases h2 : (j : ℕ) + 1 = i
      · simp [h1', h1, h2, show (j : ℕ) ≠ i + 1 by omega]
      by_cases h3 : (j : ℕ) = i + 1
      · simp [h1', h3, show i + 1 + 1 ≠ i by omega]
      · simp [h1', h1, h2, h3, Ne.symm h3]
    rw [Finset.sum_congr rfl fun j _ => hg j, Fin.sum_univ_eq_sum_range
      (fun j => (if j = i then (a[i] : ZMod 2) * f (j + 1) else 0) -
        (if j + 1 = i then f (j + 1) else 0) - if j = i + 1 then f (j + 1) else 0)] at hi0
    simp only [sum_sub_distrib, sum_ite_eq', mem_range, hi, if_true] at hi0
    have hlo : (∑ j ∈ range a.length, if j + 1 = i then f (j + 1) else 0) = f i := by
      rcases i with _ | i
      · simp [f]
      · simp [show i < a.length by omega]
    have hhi : (if i + 1 < a.length then f (i + 1 + 1) else 0) = f (i + 2) := by
      split_ifs with hlt
      · rfl
      · rw [show i + 2 = a.length + 1 by omega, hend]
    rw [hlo, hhi] at hi0
    linear_combination hi0
  obtain ⟨h0, -, hz⟩ := eq_mul_ncfPair a f hrow hend
  by_contra ho
  rw [Int.not_even_iff_odd] at ho
  have hp : ((ncfPair a).1 : ZMod 2) = 1 := by
    obtain ⟨k, hk⟩ := ho
    rw [hk]
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
  rw [hp, one_mul, show f 0 = 0 from dif_neg (by omega)] at h0
  exact hy (funext fun j => by rw [← hfy j, hz h0.symm _ (by omega)]; rfl)

/-- **Lisca's theorem on strings**: a string with entries at least two, of negative excess and odd
numerator, that embeds gives a ribbon pair. -/
theorem exists_isRibbonPair_of_embeds {a : List ℤ} (ha : Embeds a) (h2 : ∀ x ∈ a, 2 ≤ x)
    (hneg : excess a < 0) (hodd : Odd (ncfPair a).1) :
    ∃ p q : ℕ, ncfPair a = ((p : ℤ), (q : ℤ)) ∧ IsRibbonPair p q := by
  obtain ⟨M, hM⟩ := ha
  let v : ℕ → ℕ → ℤ := fun r k =>
    if h : r < a.length ∧ k < a.length then M ⟨r, h.1⟩ ⟨k, h.2⟩ else 0
  set C := range a.length with hC
  have hv : ∀ r k : Fin a.length, v r k = M r k := fun r k => by simp [v]
  have hip : ∀ r s : Fin a.length, ip v C r s = chainGram a r s := fun r s => by
    rw [← hM, mul_apply, hC, ip, ← Fin.sum_univ_eq_sum_range (fun k => v r k * v s k)]
    simp [hv]
  have hdiag : ∀ r : Fin a.length, ip v C r r = a.get r := fun r => by simp [hip, chainGram]
  have h : IsConfig v C C := by
    refine ⟨rfl, fun r hr => ?_, fun r hr s hs hrs h1 h2 => ?_, fun r hr hr1 => ?_⟩
    · exact (h2 _ (List.get_mem _ _)).trans_eq (hdiag ⟨r, mem_range.1 hr⟩).symm
    · rw [show ip v C r s = _ from hip ⟨r, mem_range.1 hr⟩ ⟨s, mem_range.1 hs⟩]
      simp [chainGram, Fin.ext_iff, hrs, h1, h2]
    · rw [show ip v C r (r + 1) = _ from hip ⟨r, mem_range.1 hr⟩ ⟨r + 1, mem_range.1 hr1⟩]
      simp [chainGram, Fin.ext_iff]
  have hZ : IsStd v C C (List.range a.length) := by
    refine ⟨List.isChain_iff_getElem.2 fun i hi => ?_, List.nodup_range, List.toFinset_range _⟩
    simp only [List.length_range] at hi
    rw [List.getElem_range, List.getElem_range]
    refine .inl ⟨rfl, mem_range.2 (by omega), mem_range.2 hi, ?_⟩
    rw [show ip v C i (i + 1) = _ from hip ⟨i, by omega⟩ ⟨i + 1, hi⟩]
    simp [chainGram, Fin.ext_iff]
  have hwts : wts v C (List.range a.length) = a := List.ext_getElem (by simp [wts]) fun i h1 h2' =>
    by simpa [wts] using hdiag ⟨i, h2'⟩
  have hI : configExcess v C C < 0 := by
    rwa [configExcess_eq_excess hZ.nodup hZ.rows, hwts]
  suffices hs : ∃ Z, IsStd v C C Z ∧
      ∃ p q : ℕ, ncfPair (wts v C Z) = ((p : ℤ), (q : ℤ)) ∧ IsRibbonPair p q by
    obtain ⟨Z, hZ', hs⟩ := hs
    rcases hZ'.eq_range with rfl | rfl
    · rwa [hwts] at hs
    · rw [wts_reverse, hwts] at hs
      simpa using exists_isRibbonPair_reverse (fun x hx => h2 x (List.mem_reverse.1 hx)) hs
  rcases hZ.shapes h hI with hA | hS | hS
  · exact hA.exists_isRibbonPair
  · refine hS.exists_isRibbonPair fun ⟨_, _, Y, ⟨hY, ⟨k₀, hk₀⟩, heven⟩, _⟩ => ?_
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    set M' : Matrix (Fin a.length) (Fin a.length) (ZMod 2) := M.map (Int.cast : ℤ → ZMod 2)
    have hdet : M'.det = 0 := by
      refine exists_mulVec_eq_zero_iff.1 ⟨fun k => if (k : ℕ) ∈ Y then 1 else 0, ?_, ?_⟩
      · exact fun e => by simpa [hk₀] using congrFun e ⟨k₀, mem_range.1 (hY hk₀)⟩
      · funext r
        obtain ⟨e, he⟩ := heven r (mem_range.2 r.2)
        have : ((∑ k ∈ Y, v r k : ℤ) : ZMod 2) = 0 := by
          rw [he, Int.cast_add, CharTwo.add_self_eq_zero]
        have hsum : (∑ k ∈ Y, (v r k : ZMod 2)) =
            ∑ k ∈ range a.length, if k ∈ Y then (v r k : ZMod 2) else 0 := by
          rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hY]
        refine Eq.trans ?_ this
        rw [Int.cast_sum, hsum, ← Fin.sum_univ_eq_sum_range
          (fun k => if k ∈ Y then (v r k : ZMod 2) else 0)]
        simp [mulVec, dotProduct, M', hv]
    obtain ⟨y, hy, hy0⟩ := exists_vecMul_eq_zero_iff.2 hdet
    refine (Int.not_even_iff_odd.2 hodd) (even_of_vecMul_chainGram hy ?_)
    rw [← hM, show ((M * Mᵀ).map (Int.cast : ℤ → ZMod 2)) = M' * M'ᵀ by
      rw [← transpose_map]; exact Matrix.map_mul (f := Int.castRingHom (ZMod 2)),
      ← vecMul_vecMul, hy0, zero_vecMul]
  · exact hS.exists_isRibbonPair

end Knot.SliceRibbon.Lisca
