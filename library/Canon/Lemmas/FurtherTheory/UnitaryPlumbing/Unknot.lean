/-
The framed unknots of U(N) coloured by the weights of a chamber.
-/
import Canon.Lemmas.FurtherTheory.UnitaryPlumbing.Twist
import Canon.Lemmas.FurtherTheory.UnitaryPlumbing.Vacuum
import Canon.Lemmas.GukovManolescu.AttachChain
import Canon.Lemmas.Inertia.Nondegenerate

/-!
# Framed unknots

The entries with the vacuum do not vanish on a chamber.  Summed over the chamber translated by
`(k + 1) / 2`, an unknot of framing `±1` has the value `ξ^(±1) / S_{ρρ}`, with the framing phase
`ξ`.

## Main results

* `FurtherTheory.UnitaryPlumbing.vacuum_entry_ne_zero_of_mem`
* `FurtherTheory.UnitaryPlumbing.chamberKirbySum_unknot`
-/

noncomputable section

open Finset
open scoped Real

open ChernSimons

namespace FurtherTheory.UnitaryPlumbing

variable {N k : ℕ}

/-- The entry with the vacuum of a tuple of distinct classes mod `l` does not vanish. -/
theorem vacuum_entry_ne_zero (hl : 0 < k + N) {a : Fin N → ℝ}
    (ha : ∀ i j, i ≠ j → ∀ n : ℤ, a i - a j ≠ n * ((k + N : ℕ) : ℝ)) :
    unitarySMatrix N k (weylVector N) a ≠ 0 := by
  have hl' : (0 : ℝ) < ((k + N : ℕ) : ℝ) := Nat.cast_pos.2 hl
  rw [vacuum_entry_eq_prod, Complex.ofReal_ne_zero]
  refine mul_ne_zero (Real.rpow_pos_of_pos hl' _).ne' (prod_ne_zero_iff.2 fun i _ =>
    prod_ne_zero_iff.2 fun j hj => mul_ne_zero two_ne_zero fun h => ?_)
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
  refine ha j i (mem_Ioi.1 hj).ne' n ?_
  field_simp at hn
  linarith

/-- `S_{ρρ}` does not vanish. -/
theorem vacuum_ne_zero (hl : 0 < k + N) :
    unitarySMatrix N k (weylVector N) (weylVector N) ≠ 0 := by
  refine vacuum_entry_ne_zero hl fun i j hij n h => ?_
  have h' : ((i : ℤ) - (j : ℤ)) = n * ((k + N : ℕ) : ℤ) := by
    have : ((i : ℝ) - (j : ℝ)) = n * ((k + N : ℕ) : ℝ) := by
      rw [← h, weylVector, weylVector]; ring
    exact_mod_cast this
  have hlt : |(i : ℤ) - (j : ℤ)| < ((k + N : ℕ) : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
  have := Int.eq_zero_of_abs_lt_dvd ⟨n, by rw [h']; ring⟩ hlt
  exact hij (Fin.ext (by omega))

/-- The entries with the vacuum do not vanish on a chamber. -/
theorem vacuum_entry_ne_zero_of_mem (hl : 0 < k + N) {e : ℤ} {a : Fin N → ℝ}
    (ha : a ∈ unitaryChamber N k e) : unitarySMatrix N k (weylVector N) a ≠ 0 := by
  refine vacuum_entry_ne_zero hl fun i j hij n h => ?_
  have hi := ha.2 i
  have hj := ha.2 j
  have hpos : (0 : ℝ) < ((k + N : ℕ) : ℝ) := Nat.cast_pos.2 hl
  have hn0 : n = 0 := by
    rcases lt_trichotomy n 0 with h0 | h0 | h0
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      nlinarith [mul_le_mul_of_nonneg_right this hpos.le]
    · exact h0
    · have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith [mul_le_mul_of_nonneg_right this hpos.le]
  exact hij (ha.1.injective (by simpa [hn0, sub_eq_zero] using h))

/-- The quantum dimensions do not vanish on a chamber. -/
theorem unitaryDimension_ne_zero (hl : 0 < k + N) {e : ℤ} {a : Fin N → ℝ}
    (ha : a ∈ unitaryChamber N k e) : unitaryDimension N k a ≠ 0 :=
  div_ne_zero (vacuum_entry_ne_zero_of_mem hl ha) (vacuum_ne_zero hl)

open Classical in
/-- The summand of the coloured value of a plumbing link. -/
theorem prod_dimension_mul_linkValue (hl : 0 < k + N) {s : ℕ} (Γ : Plumbing.Graph s)
    {e : Fin s → ℤ} {α : Fin s → Fin N → ℝ}
    (hα : α ∈ Set.univ.pi fun v => unitaryChamber N k (e v)) :
    (∏ v, unitaryDimension N k (α v)) * unitaryLinkValue N k Γ α =
      (∏ v, unitaryDimension N k (α v) ^ (2 - (Γ.degree v : ℤ)) *
          unitaryTwist N k (α v) ^ Γ.weight v) *
        ∏ e ∈ univ.filter fun e : Fin s × Fin s => e.1 < e.2 ∧ Γ.graph.Adj e.1 e.2,
          unitarySMatrix N k (α e.1) (α e.2) /
            unitarySMatrix N k (weylVector N) (weylVector N) := by
  rw [unitaryLinkValue, ← mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun v _ => ?_
  rw [← mul_assoc, ← zpow_one_add₀ (unitaryDimension_ne_zero hl (hα v (Set.mem_univ v)))]
  congr 2
  ring

open Classical in
/-- The value of one framed unknot. -/
theorem unitaryKirbySum_singleVertex (N k : ℕ) (w : ℤ) (T : Fin 1 → Set (Fin N → ℝ)) :
    unitaryKirbySum N k (Plumbing.singleVertex w) T =
      ∑ᶠ a ∈ T 0, unitaryDimension N k a ^ 2 * unitaryTwist N k a ^ w := by
  have hd : ∀ v, (Plumbing.singleVertex w).degree v = 0 := fun v => by
    simp [Plumbing.Graph.degree, Plumbing.singleVertex, SimpleGraph.neighborSet]
  have he : (univ.filter fun e : Fin 1 × Fin 1 =>
      e.1 < e.2 ∧ (Plumbing.singleVertex w).graph.Adj e.1 e.2) = ∅ := by
    ext e; simp [Plumbing.singleVertex]
  rw [unitaryKirbySum]
  refine finsum_mem_eq_of_bijOn (fun α => α 0) ⟨fun α hα => hα 0 (Set.mem_univ _), ?_, ?_⟩ ?_
  · exact fun α _ β _ h => funext fun v => by rwa [Subsingleton.elim v 0]
  · exact fun a ha => ⟨fun _ => a, fun v _ => by rwa [Subsingleton.elim v 0], rfl⟩
  · intro α _
    rw [unitaryLinkValue, he, prod_empty, mul_one, Fin.prod_univ_one, Fin.prod_univ_one, hd,
      Nat.cast_zero, sub_zero, zpow_one, ← mul_assoc, ← sq]
    rfl

/-- The unknots of framing `±1` have the values `ξ^(±1) / S_{ρρ}`. -/
theorem chamberKirbySum_unknot (hl : 0 < k + N) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    chamberKirbySum N k (Plumbing.singleVertex ε) 1 =
      unitaryFramingPhase N k ^ ε / unitarySMatrix N k (weylVector N) (weylVector N) := by
  set S := unitarySMatrix N k (weylVector N) (weylVector N) with hS
  have hS0 : S ≠ 0 := vacuum_ne_zero hl
  have hθ : unitaryTwist N k (weylVector N) = 1 := by simp [unitaryTwist]
  have h := sum_unitarySMatrix_twist hl hε (a := weylVector N) (D := (N : ℤ) - 1) (e := (k : ℤ) + 1)
    (fun i => ⟨(i : ℤ) - ((N : ℤ) - 1), by rw [weylVector]; push_cast; ring⟩)
    ⟨k + N, by push_cast; ring⟩
  have hfin : (unitaryChamber N k ((k : ℤ) + 1)).Finite := by
    rw [unitaryChamber_eq_image]
    exact (Set.toFinite _).image _
  rw [hθ, one_zpow, mul_one, ← hS, finsum_mem_eq_finite_toFinset_sum _ hfin] at h
  rw [chamberKirbySum, unitaryKirbySum_singleVertex, Pi.one_apply, mul_one,
    finsum_mem_eq_finite_toFinset_sum _ hfin, eq_div_iff hS0, sum_mul]
  refine mul_right_cancel₀ hS0 ?_
  rw [← h, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [unitaryDimension, ← hS]
  field_simp

/-- A product of powers of one number. -/
theorem prod_zpow_eq {ι K : Type*} [Field K] {x : K} (hx : x ≠ 0) (t : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ t, x ^ f i = x ^ ∑ i ∈ t, f i := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert i t hi ih => rw [prod_insert hi, sum_insert hi, ih, zpow_add₀ hx]

open Classical in
/-- The degrees count every edge twice. -/
theorem sum_degree_eq {s : ℕ} (Γ : Plumbing.Graph s) :
    ∑ v, (Γ.degree v : ℤ) =
      2 * ((univ.filter fun e : Fin s × Fin s => e.1 < e.2 ∧ Γ.graph.Adj e.1 e.2).card : ℤ) := by
  have hdeg : ∀ v, Γ.degree v = (univ.filter fun u => Γ.graph.Adj v u).card := fun v => by
    rw [Plumbing.Graph.degree, Set.ncard_eq_toFinset_card']
    exact congrArg Finset.card (by ext u; simp)
  have hsum : ∑ v, Γ.degree v =
      (univ.filter fun e : Fin s × Fin s => Γ.graph.Adj e.1 e.2).card := by
    simp only [hdeg, card_filter, Fintype.sum_prod_type]
  have hswap : (univ.filter fun e : Fin s × Fin s => e.2 < e.1 ∧ Γ.graph.Adj e.1 e.2).card =
      (univ.filter fun e : Fin s × Fin s => e.1 < e.2 ∧ Γ.graph.Adj e.1 e.2).card :=
    card_nbij' Prod.swap Prod.swap (fun e he => by simpa [Γ.graph.adj_comm] using he)
      (fun e he => by simpa [Γ.graph.adj_comm] using he) (fun _ _ => rfl) fun _ _ => rfl
  rw [← Nat.cast_sum, hsum, two_mul]
  nth_rewrite 2 [← hswap]
  rw [← Nat.cast_add, ← card_union_of_disjoint]
  · congr 2
    ext e
    simp only [mem_filter, mem_univ, true_and, mem_union, ← or_and_right]
    exact ⟨fun h => ⟨h.ne.lt_or_gt, h⟩, fun h => h.2⟩
  · exact disjoint_filter.2 fun e _ h h' => h.1.asymm h'.1

end FurtherTheory.UnitaryPlumbing

end
