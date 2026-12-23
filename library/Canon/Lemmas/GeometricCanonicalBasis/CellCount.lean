/-
The number of cells of pairs of flags against the basis of the Khovanov–Lauda–Rouquier algebras.
-/
import Canon.Lemmas.KLR.BasisGraded
import Canon.Lemmas.KLR.Gamma.PairingCount
import Canon.Lemmas.QuantumGroup.LusztigShuffle
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Nat.Nth

/-!
# Counting cells of pairs of flags

Let `w` and `w'` be words in the vertices of a graph, with the same letters, and let `N i` be the
dimension of a vector space at the vertex `i`. The pairs of flags of types `w` and `w'` in the same
subspace fall into cells. Such a cell is given by the places `v p < N (w' p)` of the letters of
`w'`, different for equal letters, and by a permutation `u` that takes `w` to `w'`. Twice the number
of free places before the places `v p`, minus the sum of the pairings of the letters of `w` over the
inversions of `u`, is the degree of the cell.

## Main results

* `bijOn_freeBelow`: the places correspond to their numbers of free places.
* `natCard_flagCells_le`: there are at most as many cells of a degree as elements of this degree in
  the basis of the component `1_j R(ν) 1_i` of a Khovanov–Lauda–Rouquier algebra.
* `finsum_natCard_flagCells`, `finsum_natCard_flagCells_of_card_eq`: the generating function of the
  cells is the value of Lusztig's form at the two words times a product of factors `1 - q ^ (2 a)`.
-/

universe u

open Finset QuantumGroup LusztigAlgebraB

open KLRAlgebra (Seq invPairing basisDegree)

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I : Type u} [DecidableEq I] {n : ℕ} (w : Fin n → I) (v : Fin n → ℕ)

omit [DecidableEq I] in
/-- Only finitely many places are not free. -/
theorem infinite_setOf_free (p : Fin n) :
    (Set.ofPred fun b => ∀ q, p < q → w q = w p → v q ≠ b).Infinite :=
  (Set.finite_range v).infinite_compl.mono fun b (hb : b ∉ Set.range v) q _ _ h => hb ⟨q, h⟩

omit [DecidableEq I] in
/-- Places with given numbers of free places before them. -/
theorem exists_place (a : Fin n → ℕ) : ∃ v : Fin n → ℕ, ∀ p,
    v p = Nat.nth (fun b => ∀ q, p < q → w q = w p → v q ≠ b) (a p) := by
  refine ⟨(wellFounded_gt (α := Fin n)).fix fun p ih =>
    Nat.nth (fun b => ∀ q (h : p < q), w q = w p → ih q h ≠ b) (a p), fun p => ?_⟩
  exact WellFounded.fix_eq _ _ p

/-- The number of free places before the place `v p` of the `p`-th letter: the numbers `b < v p`
which are not the place of a later letter equal to the `p`-th one. -/
def freeBelow (p : Fin n) : ℕ :=
  Nat.count (fun b => ∀ q, p < q → w q = w p → v q ≠ b) (v p)

variable {w v}

/-- The free places below a bound `m` for the places of the later letters. -/
theorem count_free_add_card {p : Fin n} (hv : ∀ q r, w q = w r → v q = v r → q = r) {m : ℕ}
    (hm : ∀ q, p < q → w q = w p → v q < m) :
    Nat.count (fun b => ∀ q, p < q → w q = w p → v q ≠ b) m + #{q | p < q ∧ w q = w p} = m := by
  have h : #{q | p < q ∧ w q = w p} =
      #{b ∈ range m | ¬ ∀ q, p < q → w q = w p → v q ≠ b} := by
    refine card_bij (fun q _ => v q) (fun q hq => ?_) (fun q hq r hr h => ?_) fun b hb => ?_
    · obtain ⟨h1, h2⟩ := (mem_filter.1 hq).2
      exact mem_filter.2 ⟨mem_range.2 (hm q h1 h2), fun h => h q h1 h2 rfl⟩
    · exact hv q r ((mem_filter.1 hq).2.2.trans (mem_filter.1 hr).2.2.symm) h
    · have h := (mem_filter.1 hb).2
      push Not at h
      obtain ⟨q, h1, h2, h3⟩ := h
      exact ⟨q, mem_filter.2 ⟨mem_univ q, h1, h2⟩, h3⟩
  rw [Nat.count_eq_card_filter_range, h, card_filter_add_card_filter_not, card_range]

/-- The number of free places before the place of a letter leaves room for the later letters. -/
theorem freeBelow_add_card_lt {p : Fin n} (hv : ∀ q r, w q = w r → v q = v r → q = r) {m : ℕ}
    (hm : ∀ q, w q = w p → v q < m) : freeBelow w v p + #{q | p < q ∧ w q = w p} < m := by
  have h := count_free_add_card hv (p := p) fun q _ => hm q
  have h' : freeBelow w v p < Nat.count (fun b => ∀ q, p < q → w q = w p → v q ≠ b) m :=
    Nat.count_strict_mono (fun q hq h1 h2 => hq.ne' (hv q p h1 h2)) (hm p rfl)
  omega

/-- **Places and numbers of free places.** A word `w` has for each letter `i` the places
`0, …, N i - 1`. The choices of different places for equal letters of `w` correspond to the
functions `a` with `a p < N (w p) - #{q > p | w q = w p}`: the value `a p` is the number of free
places before the one of the `p`-th letter. -/
theorem bijOn_freeBelow (N : I → ℕ) (w : Fin n → I) :
    Set.BijOn (freeBelow w)
      {v | (∀ p, v p < N (w p)) ∧ ∀ p q, w p = w q → v p = v q → p = q}
      {a | ∀ p, a p + #{q | p < q ∧ w q = w p} < N (w p)} := by
  refine ⟨fun v hv p => freeBelow_add_card_lt hv.2 fun q hq => hq ▸ hv.1 q,
    fun v hv v' hv' h => ?_, fun a ha => ?_⟩
  · have key : ∀ p, v p = v' p := fun p => by
      induction p using WellFoundedGT.induction with
      | ind p ih =>
        have hP : (fun b => ∀ q, p < q → w q = w p → v q ≠ b) =
            fun b => ∀ q, p < q → w q = w p → v' q ≠ b :=
          funext fun b => forall_congr fun q => forall_congr fun hq => by rw [ih q hq]
        have h1 : Nat.nth (fun b => ∀ q, p < q → w q = w p → v q ≠ b) (freeBelow w v p) = v p :=
          Nat.nth_count fun q hq e1 e2 => hq.ne' (hv.2 q p e1 e2)
        have h2 : Nat.nth (fun b => ∀ q, p < q → w q = w p → v' q ≠ b) (freeBelow w v' p) =
            v' p :=
          Nat.nth_count fun q hq e1 e2 => hq.ne' (hv'.2 q p e1 e2)
        rw [← h1, ← h2, h, hP]
    exact funext key
  · obtain ⟨v, hv⟩ := exists_place w a
    have hfree : ∀ p q, p < q → w q = w p → v q ≠ v p := fun p => by
      have := Nat.nth_mem_of_infinite (infinite_setOf_free w v p) (a p)
      rwa [← hv p] at this
    have hinj : ∀ p q, w p = w q → v p = v q → p = q := fun p q h1 h2 => by
      rcases lt_trichotomy p q with h | h | h
      · exact absurd h2.symm (hfree p q h h1.symm)
      · exact h
      · exact absurd h2 (hfree q p h h1)
    have ha' : ∀ p, freeBelow w v p = a p := fun p => by
      have := Nat.count_nth_of_infinite (infinite_setOf_free w v p) (a p)
      rwa [← hv p] at this
    refine ⟨v, ⟨fun p => ?_, hinj⟩, funext ha'⟩
    induction p using WellFoundedGT.induction with
    | ind p ih =>
      by_contra hcon
      have h1 := count_free_add_card hinj (p := p) (m := N (w p)) fun q hq h => h ▸ ih q hq
      have h2 := Nat.count_monotone (fun b => ∀ q, p < q → w q = w p → v q ≠ b) (not_lt.1 hcon)
      have h3 := ha p
      have h4 := ha' p
      rw [freeBelow] at h4
      omega

/-- The cells of degree `t` for two words `w`, `w'`: pairs of different places for equal letters of
`w'`, below `N i` for the letter `i`, and of a permutation that takes `w` to `w'`. -/
def flagCells (c : I → I → ℤ) (N : I → ℕ) (w w' : Fin n → I) (t : ℤ) :
    Set ((Fin n → ℕ) × Equiv.Perm (Fin n)) :=
  {x | ((∀ p, x.1 p < N (w' p)) ∧ ∀ p q, w' p = w' q → x.1 p = x.1 q → p = q) ∧
    (∀ p, w' (x.2 p) = w p) ∧ 2 * ∑ p, (freeBelow w' x.1 p : ℤ) - invPairing c w x.2 = t}

/-- There are at most as many cells of degree `t` as elements of degree `t` of the basis of
`1_j R(ν) 1_i`. -/
theorem natCard_flagCells_le {c : I → I → ℤ} (hc : ∀ i, c i i = 2) (N : I → ℕ) {ν : Multiset I}
    (i j : Seq ν) (t : ℤ) :
    Nat.card (flagCells c N i j t) ≤
      Nat.card {q : Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) //
        i.comp q.1⁻¹ = j ∧ basisDegree c i q.1 q.2 = t} := by
  have hfin : Finite {q : Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) //
      i.comp q.1⁻¹ = j ∧ basisDegree c i q.1 q.2 = t} := by
    have := fun u => LaurentSeries.finite_exponents (fun b => c (i b) (i b)) (fun b => hc (i b))
      (t + invPairing c i u)
    refine Finite.of_surjective (α := {x : Σ u, {e : Fin (Multiset.card ν) →₀ ℕ //
        ∑ b, (e b : ℤ) * c (i b) (i b) = t + invPairing c i u} // i.comp x.1⁻¹ = j})
      (fun x => ⟨(x.1.1, x.1.2), x.2, sub_eq_iff_eq_add.2 x.1.2.2⟩) fun q =>
        ⟨⟨⟨q.1.1, q.1.2, sub_eq_iff_eq_add.1 q.2.2⟩, q.2.1⟩, rfl⟩
  have hmem : ∀ x ∈ flagCells c N i j t, i.comp x.2⁻¹ = j ∧
      basisDegree c i x.2 (Finsupp.equivFunOnFinite.symm (freeBelow j x.1)) = t := fun x hx => by
    refine ⟨KLRAlgebra.Seq.ext fun p => (hx.2.1 (x.2.symm p)).symm.trans ?_, ?_⟩
    · rw [Equiv.apply_symm_apply]
    · rw [← hx.2.2, basisDegree, Finset.mul_sum]
      simp [hc, mul_comm]
  refine Nat.card_le_card_of_injective (fun x =>
    ⟨(x.1.2, Finsupp.equivFunOnFinite.symm (freeBelow j x.1.1)), hmem x.1 x.2⟩) fun x y h => ?_
  have h1 := Prod.mk.inj (congrArg Subtype.val h)
  exact Subtype.ext (Prod.ext ((bijOn_freeBelow N j).injOn x.2.1 y.2.1
    (Finsupp.equivFunOnFinite.symm.injective h1.2)) h1.1)

/-- The number of cells of degree `t` in terms of the numbers of free places. -/
theorem natCard_flagCells_eq (c : I → I → ℤ) (N : I → ℕ) (w w' : Fin n → I) (t : ℤ) :
    Nat.card (flagCells c N w w' t) =
      #{x ∈ (Fintype.piFinset fun p => range (N (w' p) - #{q | p < q ∧ w' q = w' p})) ×ˢ
          ({u | ∀ p, w' (u p) = w p} : Finset (Equiv.Perm (Fin n))) |
        2 * ∑ p, (x.1 p : ℤ) - invPairing c w x.2 = t} := by
  have hb := bijOn_freeBelow N w'
  have hmem : ∀ x : (Fin n → ℕ) × Equiv.Perm (Fin n),
      x ∈ ({x ∈ (Fintype.piFinset fun p => range (N (w' p) - #{q | p < q ∧ w' q = w' p})) ×ˢ
          ({u | ∀ p, w' (u p) = w p} : Finset (Equiv.Perm (Fin n))) |
        2 * ∑ p, (x.1 p : ℤ) - invPairing c w x.2 = t} : Finset _) ↔
      (∀ p, x.1 p + #{q | p < q ∧ w' q = w' p} < N (w' p)) ∧ (∀ p, w' (x.2 p) = w p) ∧
        2 * ∑ p, (x.1 p : ℤ) - invPairing c w x.2 = t := fun x => by
    simp [Nat.lt_sub_iff_add_lt, and_assoc]
  rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun x _ => (freeBelow w' x.1, x.2)) (fun x hx => ?_)
    (fun x y hx hy h => ?_) fun y hy => ?_
  · exact (hmem _).2 ⟨hb.mapsTo hx.1, hx.2⟩
  · exact Prod.ext (hb.injOn hx.1 hy.1 (Prod.mk.inj h).1) (Prod.mk.inj h).2
  · have h := (hmem y).1 hy
    obtain ⟨v, hv, h'⟩ := hb.surjOn h.1
    exact ⟨(v, y.2), ⟨hv, h.2.1, h' ▸ h.2.2⟩, Prod.ext h' rfl⟩

/-- **The cells and Lusztig's form.** The generating function of the cells is the value of the form
at the monomials of the two words times the product of the `1 - q ^ (2 a)`, for the numbers `a` of
places that the later letters leave for each letter of `w'`. -/
theorem finsum_natCard_flagCells (C : CartanDatum I) (hC : ∀ i, C.d i = 1) (N : I → ℕ)
    (w w' : Fin n → I) :
    ∑ᶠ t : ℤ, (Nat.card (flagCells C.pairing N w w' t) : RatFunc ℚ) * RatFunc.X ^ t =
      form C (mk C (LusztigFree.word (List.ofFn w))) (mk C (LusztigFree.word (List.ofFn w'))) *
        ∏ p, (1 - RatFunc.X ^ (2 * (N (w' p) - #{q | p < q ∧ w' q = w' p}))) := by
  classical
  set S : Finset ((Fin n → ℕ) × Equiv.Perm (Fin n)) :=
    (Fintype.piFinset fun p => range (N (w' p) - #{q | p < q ∧ w' q = w' p})) ×ˢ
      ({u | ∀ p, w' (u p) = w p} : Finset (Equiv.Perm (Fin n))) with hS
  set f : (Fin n → ℕ) × Equiv.Perm (Fin n) → ℤ := fun x =>
    2 * ∑ p, (x.1 p : ℤ) - invPairing C.pairing w x.2 with hf
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hX2 : (RatFunc.X : RatFunc ℚ) ^ 2 ≠ 1 := LusztigFree.X_pow_ne_one two_ne_zero
  have h1 : ∑ᶠ t : ℤ, (Nat.card (flagCells C.pairing N w w' t) : RatFunc ℚ) * RatFunc.X ^ t =
      ∑ x ∈ S, (RatFunc.X : RatFunc ℚ) ^ f x := by
    rw [Finset.sum_comp (fun t : ℤ => (RatFunc.X : RatFunc ℚ) ^ t) f]
    refine (finsum_eq_sum_of_support_subset _ (s := S.image f) fun t ht => ?_).trans
      (Finset.sum_congr rfl fun t _ => ?_)
    · by_contra h
      refine ht ?_
      beta_reduce
      rw [natCard_flagCells_eq, Finset.card_eq_zero.2, Nat.cast_zero, zero_mul]
      exact Finset.filter_eq_empty_iff.2 fun x hx hxt =>
        h (Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, hx, hxt⟩))
    · rw [natCard_flagCells_eq, nsmul_eq_mul]
  have h2 : ∀ x : (Fin n → ℕ) × Equiv.Perm (Fin n), (RatFunc.X : RatFunc ℚ) ^ f x =
      (∏ p, (RatFunc.X ^ 2) ^ x.1 p) * RatFunc.X ^ (-invPairing C.pairing w x.2) := fun x => by
    rw [Finset.prod_pow_eq_pow_sum, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
      ← zpow_add₀ hX, ← sub_eq_add_neg]
    push_cast
    rfl
  rw [h1, Finset.sum_congr rfl fun x _ => h2 x, hS, Finset.sum_product]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.prod_univ_sum, form_mk_word_ofFn, Finset.sum_filter,
    mul_right_comm, ← Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun p _ => ?_)
    (Finset.sum_congr rfl fun u _ => by congr)
  rw [geom_sum_eq hX2, hC, pow_one, pow_mul, inv_mul_eq_div, ← neg_div_neg_eq, neg_sub, neg_sub]

omit [DecidableEq I] in
/-- A product over the members of a finite set, according to the number of greater members. -/
theorem prod_card_filter_lt {M : Type*} [CommMonoid M] (s : Finset (Fin n)) (f : ℕ → M) :
    ∏ p ∈ s, f #{q ∈ s | p < q} = ∏ a ∈ range s.card, f a := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert m s hm ih =>
    have h0 : m ∉ s := fun h => lt_irrefl m (hm m h)
    have h1 : ∀ p ∈ s, #{q ∈ insert m s | p < q} = #{q ∈ s | p < q} := fun p hp => by
      rw [filter_insert, if_neg (hm p hp).not_gt]
    have h2 : #{q ∈ insert m s | m < q} = s.card := by
      rw [filter_insert, if_neg (lt_irrefl m), filter_true_of_mem hm]
    rw [prod_insert h0, h2, prod_congr rfl fun p hp => by rw [h1 p hp], ih,
      card_insert_of_notMem h0, prod_range_succ, mul_comm]

/-- **The cells and Lusztig's form**, for as many places as there are letters: the generating
function of the cells is the value of the form at the monomials of the two words times the product
of the `1 - q ^ (2 a)` for `1 ≤ a ≤ d i` and all `i`. -/
theorem finsum_natCard_flagCells_of_card_eq [Fintype I] (C : CartanDatum I) (hC : ∀ i, C.d i = 1)
    {d : I → ℕ} (w w' : Fin n → I) (hd : ∀ i, #{p | w' p = i} = d i) :
    ∑ᶠ t : ℤ, (Nat.card (flagCells C.pairing d w w' t) : RatFunc ℚ) * RatFunc.X ^ t =
      form C (mk C (LusztigFree.word (List.ofFn w))) (mk C (LusztigFree.word (List.ofFn w'))) *
        ∏ i, ∏ a ∈ range (d i), (1 - RatFunc.X ^ (2 * (a + 1))) := by
  rw [finsum_natCard_flagCells C hC, ← Finset.prod_fiberwise _ w']
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := prod_card_filter_lt ({p | w' p = i} : Finset (Fin n))
    fun a => (1 : RatFunc ℚ) - RatFunc.X ^ (2 * (d i - a))
  rw [hd, ← Finset.prod_range_reflect] at h
  refine (Finset.prod_congr rfl fun p hp => ?_).trans (h.trans
    (Finset.prod_congr rfl fun a ha => ?_))
  · have hp' := (mem_filter.1 hp).2
    rw [hp', filter_filter]
    simp only [and_comm]
  · have ha' := mem_range.1 ha
    rw [show d i - (d i - 1 - a) = a + 1 by omega]

end ComparisonTheorems.GeometricCanonicalBasis
