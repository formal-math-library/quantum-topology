/-
Runs of two signs in the words of the orbit of a commutator.
-/
import Canon.Lemmas.GroupTheory.FreeGroup.GapShape

/-!
# Runs of two signs in the orbit of a commutator

Let a cyclic word of the orbit of the commutator of `x ^ n` and `y` contain letters `x` of one
sign, each followed by `y ^ k`, and then letters of the other sign with the gaps `k - R` between
them, where `3 ≤ |R|`. The gap where the sign changes is `± 1`, so `k = ± 1`, and if both runs have
inner gaps these differ, signed, by one at most, so `R = 3 * k`. Shifted to gaps in `{0, -k}` and
read in the other letter, two such inner gaps on either side would give an exponent `3` or more
beside an exponent `1`, so then one of the runs has one inner gap. In the same way the gaps on
the two sides of a change of sign cannot both be the one that becomes `0`.

## Main statements

* `FreeGroup.exists_signedGap_of_isConj_commutator`: the signed gaps of such a word.
* `FreeGroup.le_of_run_of_isConj_commutator`: the lengths of the two runs.
* `FreeGroup.le_of_run_before_change_of_isConj_commutator`: the runs of the inverse word.
* `FreeGroup.false_of_equal_flanks_of_isConj_commutator`: the two sides of a change of sign.

This file contains lemmas and auxiliary definitions only.
-/

namespace FreeGroup

open List Knot.GenusOneFibred

/-- The gap of a syllable times its sign. -/
private def signedGap (p : Bool × ℤ) : ℤ := bif p.1 then p.2 else -p.2

/-- The pairs of a block of one sign that goes into the other. -/
private theorem signedGap_of_block {e : Bool} {K τ : ℤ} {r : Bool × ℤ} (hr : r.1 = !e) :
    ∀ {c : List ℤ}, (∀ g ∈ c, g = K ∨ g = K + 1) →
      ∀ q ∈ ((c ++ [τ]).map fun g => (e, bif e then g else -g)).succPairs r,
        (q.1.1 = q.2.1 → signedGap q.1 = K ∨ signedGap q.1 = K + 1) ∧
          (q.1.1 ≠ q.2.1 → signedGap q.1 = τ) := by
  intro c hc q hq
  induction c with
  | nil =>
    obtain rfl : q = ((e, bif e then τ else -τ), r) := by simpa [succPairs] using hq
    cases e <;> simp_all [signedGap]
  | cons g c ih =>
    rw [forall_mem_cons] at hc
    obtain ⟨g', t, ht⟩ : ∃ g' t, c ++ [τ] = g' :: t := by cases c <;> simp
    rw [cons_append, ht] at hq
    simp only [map_cons, succPairs, mem_cons] at hq
    rcases hq with rfl | hq
    · have := hc.1
      cases e <;> simpa [signedGap] using this
    · refine ih hc.2 ?_
      rw [ht, map_cons]
      exact hq

/-- **The signed gaps.** In a word of the orbit of the commutator that is not just two syllables,
those between equal signs take two adjacent values and those between opposite signs are one value
`± 1`. -/
theorem exists_signedGap_of_isConj_commutator (φ : MulAut (FreeGroup (Fin 2))) {n : ℤ}
    (hn : n ≠ 0) {s : List (Bool × ℤ)} (hs : IsTight s)
    (h : IsConj (syllableProd s) (φ (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹)))
    (hlen : 3 ≤ s.length) :
    ∃ K τ : ℤ, (τ = 1 ∨ τ = -1) ∧ ∀ q ∈ s.cyclicPairs,
      (q.1.1 = q.2.1 → (bif q.1.1 then q.1.2 else -q.1.2) = K ∨
          (bif q.1.1 then q.1.2 else -q.1.2) = K + 1) ∧
        (q.1.1 ≠ q.2.1 → (bif q.1.1 then q.1.2 else -q.1.2) = τ) := by
  rcases exists_isRotated_of_isConj_commutator φ hn hs h with ⟨p, q, K, τ, hτ, hK, hr⟩ | ⟨a, hr⟩
  swap
  · have := hr.perm.length_eq
    simp at this
    omega
  refine ⟨K, τ, hτ, fun x hx => ?_⟩
  replace hx := (cyclicPairs_perm_of_isRotated hr).mem_iff.2 hx
  obtain ⟨u, t, hu, hu1⟩ : ∃ (u : Bool × ℤ) (t : List (Bool × ℤ)),
      ((p ++ [τ]).map fun g => ((true : Bool), g)) = u :: t ∧ u.1 = true := by
    cases p <;> simp
  obtain ⟨v, w, hv, hv1⟩ : ∃ (v : Bool × ℤ) (w : List (Bool × ℤ)),
      ((q ++ [τ]).map fun g => (false, -g)) = v :: w ∧ v.1 = false := by
    cases q <;> simp
  rw [hu, cons_append, cyclicPairs, ← cons_append, ← hu, hv, succPairs_append, ← hv,
    mem_append] at hx
  rcases hx with hx | hx
  · exact signedGap_of_block (e := true) (by simpa using hv1)
      (fun g hg => hK g (mem_append_left _ hg)) x hx
  · exact signedGap_of_block (e := false) (by simpa using hu1)
      (fun g hg => hK g (mem_append_right _ hg)) x hx

/-! ### The shift of the gaps -/

/-- The substitution `x ↦ x * y ^ c`. -/
private def shear (c : ℤ) : MulAut (FreeGroup (Fin 2)) :=
  MonoidHom.toMulEquiv (lift ![of 0 * of 1 ^ c, of 1]) (lift ![of 0 * of 1 ^ (-c), of 1])
    (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp)
    (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp)

/-- The power of `y` that the shift puts in front of a syllable. -/
private def lead (c : ℤ) (p : Bool × ℤ) : ℤ := bif p.1 then 0 else c

/-- A syllable with the gap it has after the shift. -/
private def shiftPair (c : ℤ) (q : (Bool × ℤ) × (Bool × ℤ)) : Bool × ℤ :=
  (q.1.1, q.1.2 + (c - lead c q.1) - lead c q.2)

private theorem mk_letter (e : Bool) :
    (mk [((0 : Fin 2), e)] : FreeGroup (Fin 2)) = bif e then of 0 else (of 0)⁻¹ := by
  cases e <;> rfl

private theorem shear_syllableVal (c : ℤ) (p : Bool × ℤ) :
    shear c (syllableVal p) =
      of 1 ^ (-lead c p) * syllableVal (p.1, p.2 + (c - lead c p)) := by
  have h0 : shear c (of 0) = of 0 * of 1 ^ c := by simp [shear, MonoidHom.toMulEquiv]
  have h1 : shear c (of 1) = of 1 := by simp [shear, MonoidHom.toMulEquiv]
  obtain ⟨e, g⟩ := p
  simp only [syllableVal, mk_letter]
  cases e <;>
    simp only [lead, cond_true, cond_false, _root_.map_mul, _root_.map_inv, _root_.map_zpow,
      h0, h1] <;> group

private theorem shear_syllableProd (c : ℤ) : ∀ (a : Bool × ℤ) (l : List (Bool × ℤ)) (r),
    shear c (syllableProd (a :: l)) = of 1 ^ (-lead c a) *
      syllableProd (((a :: l).succPairs r).map (shiftPair c)) * of 1 ^ lead c r
  | a, [], r => by
    simp only [succPairs, map_cons, map_nil, syllableProd_cons, syllableProd_nil, mul_one,
      shear_syllableVal]
    simp only [syllableVal, shiftPair]
    group
  | a, b :: l, r => by
    rw [syllableProd_cons, _root_.map_mul, shear_syllableVal, shear_syllableProd c b l r,
      succPairs, map_cons, syllableProd_cons]
    simp only [syllableVal, shiftPair]
    group

/-! ### The other letter -/

/-- The syllables in the other letter of a word whose gaps are `0` or `± 1` and that goes on with
a negative letter, and the sum of the exponents before the first of them. -/
private def readRuns : List (Bool × ℤ) → ℤ × List (Bool × ℤ)
  | [] => (-1, [])
  | (e, g) :: l =>
    if g = 0 then ((bif e then 1 else -1) + (readRuns l).1, (readRuns l).2)
    else (bif e then 1 else -1, (decide (0 < g), (readRuns l).1) :: (readRuns l).2)

private theorem readRuns_spec : ∀ (l : List (Bool × ℤ)),
    (∀ q ∈ l.succPairs (false, 0), |q.1.2| ≤ 1 ∧ (q.1.2 = 0 → q.1.1 = q.2.1)) →
    exchange (syllableProd l) * (of 1)⁻¹ = of 1 ^ (readRuns l).1 * syllableProd (readRuns l).2 ∧
      (∀ p ∈ (readRuns l).2, p.2 ≠ 0) ∧
      ∀ a t, l = a :: t → if a.1 then 1 ≤ (readRuns l).1 else (readRuns l).1 ≤ -1
  | [], _ => by
    refine ⟨?_, fun p hp => absurd hp List.not_mem_nil,
      fun a t h => absurd h.symm (cons_ne_nil a t)⟩
    simp only [readRuns, syllableProd_nil, _root_.map_one, one_mul, mul_one, zpow_neg, zpow_one]
  | (e, g) :: l, h => by
    have htail : ∀ q ∈ l.succPairs (false, 0), |q.1.2| ≤ 1 ∧ (q.1.2 = 0 → q.1.1 = q.2.1) := by
      intro q hq
      cases l with
      | nil => simp [succPairs] at hq
      | cons b l => exact h q (by simp [succPairs, hq])
    obtain ⟨hg1, hg0⟩ : |g| ≤ 1 ∧ (g = 0 → e = (l.headD (false, 0)).1) := by
      cases l with
      | nil => exact h ((e, g), (false, 0)) (by simp [succPairs])
      | cons b l => exact h ((e, g), b) (by simp [succPairs])
    obtain ⟨ihv, ihn, ihs⟩ := readRuns_spec l htail
    have hhead : if (l.headD (false, 0)).1 then 1 ≤ (readRuns l).1 else (readRuns l).1 ≤ -1 := by
      cases l with
      | nil => simp [readRuns]
      | cons b l => exact ihs b l rfl
    have hx : exchange (of 0) = of 1 ∧ exchange (of 1) = of 0 := by decide
    have hval : exchange (syllableVal (e, g)) = of 1 ^ (bif e then 1 else -1 : ℤ) * of 0 ^ g := by
      cases e <;> simp [syllableVal, mk_letter, hx.1, hx.2]
    rw [syllableProd_cons, _root_.map_mul, mul_assoc, ihv, hval]
    rcases eq_or_ne g 0 with rfl | hg
    · simp only [readRuns, ↓reduceIte]
      refine ⟨by rw [zpow_add]; group, ihn, fun a t ht => ?_⟩
      obtain rfl : a = (e, 0) := (List.cons.inj ht).1.symm
      rw [← hg0 rfl] at hhead
      cases e <;> simp at hhead ⊢ <;> omega
    · simp only [readRuns, if_neg hg]
      have hsgn : g = 1 ∨ g = -1 := by rw [abs_le] at hg1; omega
      refine ⟨?_, ?_, fun a t ht => ?_⟩
      · rw [syllableProd_cons]
        rcases hsgn with rfl | rfl <;> simp [syllableVal, mk_letter] <;> group
      · simp only [forall_mem_cons]
        refine ⟨?_, ihn⟩
        cases hh : (l.headD (false, 0)).1 <;> rw [hh] at hhead <;> simp at hhead <;> omega
      · obtain rfl : a = (e, g) := (List.cons.inj ht).1.symm
        cases e <;> simp

/-! ### The runs -/

/-- A rotated list has a conjugate product. -/
private theorem isConj_of_isRotated {s t : List (Bool × ℤ)} (h : s.IsRotated t) :
    IsConj (syllableProd t) (syllableProd s) := by
  obtain ⟨i, rfl⟩ := h
  induction i with
  | zero => rw [rotate_zero]
  | succ i ih =>
    rw [← rotate_rotate]
    refine IsConj.trans ?_ ih
    cases s.rotate i with
    | nil => simp
    | cons p l =>
      rw [show (p :: l).rotate 1 = l ++ [p] by simp, syllableProd_append, syllableProd_cons,
        syllableProd_cons, syllableProd_nil, mul_one]
      exact isConj_iff.2 ⟨syllableVal p, by group⟩

/-- Neighbours of a list are neighbours in its cyclic order. -/
private theorem mem_cyclicPairs_of_infix {s : List (Bool × ℤ)} {x y : Bool × ℤ}
    {l l' : List (Bool × ℤ)} (h : s.IsRotated (l ++ x :: y :: l')) : (x, y) ∈ s.cyclicPairs := by
  rw [← (cyclicPairs_perm_of_isRotated h).mem_iff]
  obtain ⟨u, t, ht⟩ : ∃ u t, l ++ x :: y :: l' = u :: t := by cases l <;> simp
  rw [ht, cyclicPairs, ← ht, succPairs_append, mem_append]
  exact .inr (by simp [succPairs])

/-- After the shift by the negative of one of the two values the gaps are `0` or `± 1`, and `0`
lies between equal signs. -/
private theorem abs_shiftPair_le {K τ c : ℤ} (hτ : τ = 1 ∨ τ = -1) (hc : c = -K ∨ c = -(K + 1))
    {q : (Bool × ℤ) × (Bool × ℤ)}
    (h₁ : q.1.1 = q.2.1 → (bif q.1.1 then q.1.2 else -q.1.2) = K ∨
      (bif q.1.1 then q.1.2 else -q.1.2) = K + 1)
    (h₂ : q.1.1 ≠ q.2.1 → (bif q.1.1 then q.1.2 else -q.1.2) = τ) :
    |(shiftPair c q).2| ≤ 1 ∧ ((shiftPair c q).2 = 0 → (shiftPair c q).1 = q.2.1) := by
  obtain ⟨⟨e, u⟩, ⟨e', u'⟩⟩ := q
  cases e <;> cases e' <;> simp only [shiftPair, lead, cond_true, cond_false, ne_eq,
    not_true, not_false_iff, forall_true_left, Bool.false_eq_true, Bool.true_eq_false,
    IsEmpty.forall_iff] at h₁ h₂ ⊢
  all_goals
    rw [abs_le]
    refine ⟨by omega, fun h0 => ?_⟩
    first | rfl | omega

/-- The pairs of the shifted gaps are shifted pairs. -/
private theorem succPairs_shifted (c : ℤ) : ∀ (u : List (Bool × ℤ)) (r : Bool × ℤ), r.1 = false →
    ∀ q ∈ ((u.succPairs r).map (shiftPair c)).succPairs (false, 0),
      ∃ q' ∈ u.succPairs r, q.1 = shiftPair c q' ∧ q.2.1 = q'.2.1
  | [], r, _ => by simp [succPairs]
  | [x], r, hr => by
    intro q hq
    obtain rfl : q = (shiftPair c (x, r), (false, 0)) := by simpa [succPairs] using hq
    exact ⟨(x, r), by simp [succPairs], rfl, hr.symm⟩
  | x :: y :: u, r, hr => by
    intro q hq
    obtain ⟨v, w, hv, hv1⟩ : ∃ v w, ((y :: u).succPairs r).map (shiftPair c) = v :: w ∧
        v.1 = y.1 := by
      cases u <;> simp [succPairs, shiftPair]
    rw [succPairs, map_cons, hv, succPairs, mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨(x, y), by simp [succPairs], rfl, hv1⟩
    · rw [← hv] at hq
      obtain ⟨q', hq', h⟩ := succPairs_shifted c (y :: u) r hr q hq
      exact ⟨q', by simp [succPairs, hq'], h⟩

/-- Shifted and read in the other letter, a word of the orbit is one of the orbit. -/
private theorem exists_isConj_readRuns (φ : MulAut (FreeGroup (Fin 2))) {n : ℤ}
    {s : List (Bool × ℤ)}
    (h : IsConj (syllableProd s) (φ (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹)))
    {a : Bool × ℤ} {l : List (Bool × ℤ)} (ha : a.1 = false) (hrot : s.IsRotated (a :: l)) {c : ℤ}
    (hhead : ∀ b ∈ (((a :: l).succPairs a).map (shiftPair c)).head?, b.2 ≠ 0)
    (hpair : ∀ q ∈ s.cyclicPairs,
      |(shiftPair c q).2| ≤ 1 ∧ ((shiftPair c q).2 = 0 → (shiftPair c q).1 = q.2.1)) :
    ∃ v, v = (readRuns (((a :: l).succPairs a).map (shiftPair c))).2 ∧ IsTight v ∧
      ∃ ψ : MulAut (FreeGroup (Fin 2)),
        IsConj (syllableProd v) (ψ (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹)) := by
  set t := ((a :: l).succPairs a).map (shiftPair c) with ht
  have hpairs : ∀ q ∈ t.succPairs (false, 0), |q.1.2| ≤ 1 ∧ (q.1.2 = 0 → q.1.1 = q.2.1) := by
    intro q hq
    obtain ⟨q', hq', e₁, e₂⟩ := succPairs_shifted c (a :: l) a ha q hq
    rw [e₁, e₂]
    exact hpair q' ((cyclicPairs_perm_of_isRotated hrot).mem_iff.1 hq')
  obtain ⟨hval, hne, -⟩ := readRuns_spec t hpairs
  obtain ⟨u, t', htu, hu⟩ : ∃ u t', t = u :: t' ∧ u.1 = a.1 := by
    cases l <;> simp [ht, succPairs, shiftPair]
  have hread : (readRuns t).1 = -1 := by
    obtain ⟨e, g⟩ := u
    have hg : g ≠ 0 := hhead (e, g) (by simp [htu])
    obtain rfl : e = false := hu.trans ha
    simp [htu, readRuns, hg]
  refine ⟨_, rfl, fun q hq h0 => absurd h0 (hne _ (mem_of_mem_cyclicPairs hq).1),
    exchange * (shear c * φ), ?_⟩
  have hshift : IsConj (syllableProd t)
      ((shear c * φ) (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹)) := by
    refine IsConj.trans ?_ ((shear c).toMonoidHom.map_isConj ((isConj_of_isRotated hrot).trans h))
    refine isConj_iff.2 ⟨of 1 ^ (-lead c a), ?_⟩
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    rw [shear_syllableProd _ _ _ a, ← zpow_neg, neg_neg]
  refine IsConj.trans ?_ (exchange.toMonoidHom.map_isConj hshift)
  rw [hread] at hval
  refine isConj_iff.2 ⟨(of 1)⁻¹, ?_⟩
  simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  rw [eq_mul_inv_iff_mul_eq.1 hval.symm |>.symm]
  simp only [zpow_neg, zpow_one]
  group

/-- Two inner gaps on either side cannot be: the rising case of `le_of_run_of_isConj_commutator`. -/
private theorem not_two_inner (φ : MulAut (FreeGroup (Fin 2))) {n : ℤ} (hn : n ≠ 0)
    {s : List (Bool × ℤ)} (hs : IsTight s)
    (h : IsConj (syllableProd s) (φ (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹)))
    {k g : ℤ} (hk : k = 1 ∨ k = -1) {rest : List (Bool × ℤ)}
    (hrot : s.IsRotated ((false, k) :: (false, k) :: (false, k) :: (true, -2 * k) ::
      (true, -2 * k) :: (true, g) :: rest)) : False := by
  set l := (false, k) :: (false, k) :: (false, k) :: (true, -2 * k) ::
    (true, -2 * k) :: (true, g) :: rest with hl
  obtain ⟨K, τ, hτ, hgap⟩ := exists_signedGap_of_isConj_commutator φ hn hs h
    (by rw [hrot.perm.length_eq]; simp [hl])
  have hτk : τ = -k := by
    have := (hgap _ (mem_cyclicPairs_of_infix (x := (false, k)) (y := (true, -2 * k))
      (l := [(false, k), (false, k)]) hrot)).2 (by simp)
    simpa using this.symm
  have hK₁ := (hgap _ (mem_cyclicPairs_of_infix (x := (false, k)) (y := (false, k)) (l := [])
    hrot)).1 rfl
  have hK₂ := (hgap _ (mem_cyclicPairs_of_infix (x := (true, -2 * k)) (y := (true, -2 * k))
    (l := [(false, k), (false, k), (false, k)]) hrot)).1 rfl
  simp only [cond_false, cond_true] at hK₁ hK₂
  -- shifted by `2 * k` the gaps are `0` or `± 1`
  set a := (false, k)
  set t := (l.succPairs a).map (shiftPair (2 * k)) with ht
  have hpair : ∀ q ∈ s.cyclicPairs, |(shiftPair (2 * k) q).2| ≤ 1 ∧
      ((shiftPair (2 * k) q).2 = 0 → (shiftPair (2 * k) q).1 = q.2.1) := fun q hq =>
    abs_shiftPair_le hτ (by omega) (hgap q hq).1 (hgap q hq).2
  obtain ⟨v', hv', htight, ψ, hconj⟩ := exists_isConj_readRuns φ h (a := a) rfl hrot
    (c := 2 * k) (by simp [succPairs, shiftPair, lead, a]; omega) hpair
  -- the segment in the other letter
  obtain ⟨m, u, hread, hm⟩ : ∃ m u, readRuns t = (-1,
      (decide (0 < -k), -1) :: (decide (0 < -k), -1) :: (decide (0 < k), m) :: u) ∧ 3 ≤ m := by
    have e : t = (false, -k) :: (false, -k) :: (false, k) :: (true, 0) :: (true, 0) ::
        ((((true, g) :: rest).succPairs a).map (shiftPair (2 * k))) := by
      simp [ht, hl, succPairs, shiftPair, lead, a]
      ring_nf
    obtain ⟨v, w, hv, hv1⟩ : ∃ v w,
        (((true, g) :: rest).succPairs a).map (shiftPair (2 * k)) = v :: w ∧ v.1 = true := by
      cases rest <;> simp [succPairs, shiftPair]
    have h1 := (readRuns_spec (v :: w) fun q hq => ?_).2.2 v w rfl
    · rw [hv1, if_pos rfl] at h1
      refine ⟨1 + (1 + (readRuns (v :: w)).1), (readRuns (v :: w)).2, ?_, by omega⟩
      rw [e, hv]
      rcases hk with rfl | rfl <;> simp [readRuns]
    · rw [← hv] at hq
      obtain ⟨q', hq', e₁, e₂⟩ := succPairs_shifted _ _ a rfl q hq
      rw [e₁, e₂]
      exact hpair q' ((cyclicPairs_perm_of_isRotated hrot).mem_iff.1
        (by simp [hl, cyclicPairs, succPairs, hq']))
  set v := (readRuns t).2
  have hv : v = (decide (0 < -k), -1) :: (decide (0 < -k), -1) :: (decide (0 < k), m) :: u := by
    simp [v, hread]
  have hv'' : v' = v := hv'
  rw [hv''] at htight hconj
  obtain ⟨L, σ, hσ, hgap'⟩ := exists_signedGap_of_isConj_commutator ψ
    hn htight hconj (by simp [hv])
  rw [hv] at hgap'
  have h₁ := (hgap' _ (mem_cyclicPairs_of_infix (l := []) (IsRotated.refl _))).1 rfl
  have h₂ := (hgap' _ (mem_cyclicPairs_of_infix (l := [(decide (0 < -k), -1)])
    (IsRotated.refl _))).2 (by rcases hk with rfl | rfl <;> simp)
  obtain ⟨w, hw⟩ : ∃ w, ((decide (0 < k), m), w) ∈ List.cyclicPairs
      ((decide (0 < -k), (-1 : ℤ)) :: (decide (0 < -k), -1) :: (decide (0 < k), m) :: u) := by
    cases u with
    | nil => exact ⟨(decide (0 < -k), -1), by simp [cyclicPairs, succPairs]⟩
    | cons b u =>
      exact ⟨b, mem_cyclicPairs_of_infix (l := [(decide (0 < -k), -1), (decide (0 < -k), -1)])
        (IsRotated.refl _)⟩
  obtain ⟨h₃, h₄⟩ := hgap' _ hw
  by_cases hw1 : decide (0 < k) = w.1
  · have := h₃ hw1
    rcases hk with rfl | rfl <;> simp at h₁ h₂ this <;> omega
  · have := h₄ hw1
    rcases hk with rfl | rfl <;> simp at h₁ h₂ this <;> omega

/-- The syllables read in the other letter are as many as the gaps that are not `0`. -/
private theorem length_readRuns (l : List (Bool × ℤ)) :
    (readRuns l).2.length = l.countP fun p => decide (p.2 ≠ 0) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨e, g⟩ := p
    by_cases hg : g = 0 <;> simp [readRuns, hg, ih]

/-- Of the runs read in the other letter the first after positive letters begins at one of them. -/
private theorem exists_of_head_readRuns : ∀ {l : List (Bool × ℤ)} {r : Bool × ℤ},
    (∀ q ∈ l.succPairs r, q.1.2 = 0 → q.1.1 = q.2.1) → (∀ p ∈ l.head?, p.1 = true) →
      ∀ p ∈ (readRuns l).2.head?, ∃ g, (true, g) ∈ l ∧ g ≠ 0 ∧ p.1 = decide (0 < g)
  | [], _, _, _ => by simp [readRuns]
  | (e, g) :: l, r, h, hhead => by
    obtain rfl : e = true := hhead (e, g) (by simp)
    by_cases hg : g = 0
    · intro p hp
      simp only [readRuns, hg, ↓reduceIte] at hp
      cases l with
      | nil => simp [readRuns] at hp
      | cons b l =>
        have hb : b.1 = true := (h ((true, g), b) (by simp [succPairs]) hg).symm
        obtain ⟨g', hmem, h'⟩ := exists_of_head_readRuns (r := r)
          (fun q hq => h q (by simp [succPairs, hq])) (by simpa using hb) p hp
        exact ⟨g', mem_cons_of_mem _ hmem, h'⟩
    · intro p hp
      simp only [readRuns, hg, if_false, head?_cons, Option.mem_some_iff] at hp
      exact ⟨g, by simp, hg, by rw [← hp]⟩

/-- The last run read in the other letter begins at a letter followed by a negative one and goes
on to the end. -/
private theorem exists_of_getLast_readRuns : ∀ {l : List (Bool × ℤ)},
    (∀ q ∈ l.succPairs (false, 0), q.1.2 = 0 → q.1.1 = q.2.1) →
      ((readRuns l).2 = [] → (readRuns l).1 = -1 - (l.length : ℤ) ∧ ∀ p ∈ l, p = (false, 0)) ∧
      ∀ p ∈ (readRuns l).2.getLast?, ∃ q ∈ l.succPairs (false, 0), q.1.2 ≠ 0 ∧ q.2.1 = false ∧
        p.1 = decide (0 < q.1.2) ∧ (l.getLast? = some (false, 0) → p.2 ≤ -2)
  | [], _ => by simp [readRuns]
  | (e, g) :: l, h => by
    have htail : ∀ q ∈ l.succPairs (false, 0), q ∈ ((e, g) :: l).succPairs (false, 0) := by
      intro q hq
      cases l with
      | nil => simp [succPairs] at hq
      | cons b l => simp [succPairs, hq]
    obtain ⟨ih₁, ih₂⟩ := exists_of_getLast_readRuns fun q hq => h q (htail q hq)
    obtain ⟨y, hy, hy1⟩ : ∃ y, ((e, g), y) ∈ ((e, g) :: l).succPairs (false, 0) ∧
        y.1 = (l.headD (false, 0)).1 := by
      cases l <;> simp [succPairs]
    have hall : (readRuns l).2 = [] → y.1 = false := fun h0 => by
      cases l with
      | nil => simpa using hy1
      | cons b l => simpa [(ih₁ h0).2 b (by simp)] using hy1
    by_cases hg : g = 0
    · simp only [readRuns, hg, ↓reduceIte]
      refine ⟨fun h0 => ?_, fun p hp => ?_⟩
      · obtain ⟨h1, h2⟩ := ih₁ h0
        obtain rfl : e = false := (h _ hy hg).trans (hall h0)
        refine ⟨by simp [h1]; ring, ?_⟩
        simp only [forall_mem_cons]
        exact ⟨trivial, h2⟩
      · obtain ⟨q, hq, h1, h2, h3, h4⟩ := ih₂ p hp
        refine ⟨q, by simpa [hg] using htail q hq, h1, h2, h3, fun hlast => h4 ?_⟩
        cases l with
        | nil => simp [readRuns] at hp
        | cons b l => simpa using hlast
    · simp only [readRuns, hg, if_false]
      refine ⟨fun h0 => absurd h0 (cons_ne_nil _ _), fun p hp => ?_⟩
      rcases eq_or_ne (readRuns l).2 [] with h0 | h0
      · rw [h0, getLast?_singleton, Option.mem_some_iff] at hp
        subst hp
        refine ⟨_, hy, hg, hall h0, rfl, fun hlast => ?_⟩
        have : l ≠ [] := by rintro rfl; simp [hg] at hlast
        have := (ih₁ h0).1
        have : 0 < l.length := length_pos_iff.2 ‹_›
        simp only
        omega
      · rw [getLast?_cons_of_ne_nil h0] at hp
        obtain ⟨q, hq, h1, h2, h3, h4⟩ := ih₂ p hp
        refine ⟨q, htail q hq, h1, h2, h3, fun hlast => h4 ?_⟩
        cases l with
        | nil => simp [readRuns] at h0
        | cons b l => simpa using hlast

/-- With a positive letter before a negative end some letter turns. -/
private theorem exists_turn : ∀ {l : List (Bool × ℤ)} {r : Bool × ℤ}, r.1 = false →
    (∃ p ∈ l, p.1 = true) → ∃ q ∈ l.succPairs r, q.1.1 = true ∧ q.2.1 = false
  | [x], r, hr, ⟨p, hp, hp1⟩ => by
    obtain rfl := mem_singleton.1 hp
    exact ⟨(p, r), by simp [succPairs], hp1, hr⟩
  | x :: y :: l, r, hr, ⟨p, hp, hp1⟩ => by
    by_cases hxy : x.1 = true ∧ y.1 = false
    · exact ⟨(x, y), by simp [succPairs], hxy⟩
    obtain ⟨q, hq, h⟩ := exists_turn (l := y :: l) hr (by
      rcases mem_cons.1 hp with rfl | hp
      · exact ⟨y, by simp, by simpa [hp1] using hxy⟩
      · exact ⟨p, hp, hp1⟩)
    exact ⟨q, by simp [succPairs, hq], h⟩

/-- The inverse of the first letter. -/
private def invFirst : MulAut (FreeGroup (Fin 2)) :=
  MonoidHom.toMulEquiv (lift ![(of 0)⁻¹, of 1]) (lift ![(of 0)⁻¹, of 1])
    (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp)
    (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp)

/-- The inversion of the first letter changes the signs. -/
private theorem invFirst_syllableProd (l : List (Bool × ℤ)) :
    invFirst (syllableProd l) = syllableProd (l.map fun p => (!p.1, p.2)) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨d, u⟩ := p
    simp only [map_cons, syllableProd_cons, _root_.map_mul, ih, syllableVal, mk_letter]
    congr 2
    · cases d <;> simp [invFirst, MonoidHom.toMulEquiv]
    · simp [invFirst, MonoidHom.toMulEquiv]

/-- **The lengths of two runs.** If a word of the orbit of the commutator of `x ^ n` and `y` has
`a + 1` letters of one sign followed by the gap `k` each and then `b + 1` of the other sign with the
gaps `k - R` between them, `3 ≤ |R|`, then `k = ± 1`, and unless one run is a single letter,
`R = 3 * k` and one run has at most two letters. -/
theorem le_of_run_of_isConj_commutator (φ : MulAut (FreeGroup (Fin 2))) {n : ℤ} (hn : n ≠ 0)
    {s : List (Bool × ℤ)} (hs : IsTight s)
    (h : IsConj (syllableProd s) (φ (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹)))
    {a b : ℕ} (hab : 1 ≤ a + b) {k R g : ℤ} (hR : 3 ≤ |R|) {e : Bool} {rest : List (Bool × ℤ)}
    (hrot : s.IsRotated
      (replicate (a + 1) (e, k) ++ replicate b (!e, k - R) ++ (!e, g) :: rest)) :
    (k = 1 ∨ k = -1) ∧ (a = 0 ∨ b = 0 ∨ R = 3 * k ∧ (a ≤ 1 ∨ b ≤ 1)) := by
  wlog he : e = false generalizing φ s e rest with H
  · replace he : e = true := by simpa using he
    subst he
    set f : Bool × ℤ → Bool × ℤ := fun p => (!p.1, p.2)
    have hprod : ∀ l, invFirst (syllableProd l) = syllableProd (l.map f) := invFirst_syllableProd
    refine H (φ := invFirst * φ) (s := s.map f) (e := false) (rest := rest.map f) ?_ ?_ ?_ rfl
    · intro q hq
      rw [cyclicPairs_map, List.mem_map] at hq
      obtain ⟨q, hq, rfl⟩ := hq
      intro h0
      simp [f, hs q hq h0]
    · rw [← hprod]
      exact invFirst.toMonoidHom.map_isConj h
    · simpa [f] using hrot.map f
  subst he
  simp only [Bool.not_false] at hrot
  obtain ⟨K, τ, hτ, hgap⟩ := exists_signedGap_of_isConj_commutator φ hn hs h (by
    rw [hrot.perm.length_eq]
    simp
    omega)
  -- the gap at the change of sign
  have hturn : -k = τ := by
    obtain ⟨y, l', hy, hy1⟩ : ∃ y l',
        replicate b (true, k - R) ++ (true, g) :: rest = y :: l' ∧ y.1 = true := by
      cases b <;> simp [replicate_succ]
    have hm : ((false, k), y) ∈ s.cyclicPairs :=
      mem_cyclicPairs_of_infix (l := replicate a (false, k)) (l' := l') (by
        rw [← hy]
        simpa [replicate_succ', List.append_assoc] using hrot)
    simpa using (hgap _ hm).2 (by simp [hy1])
  have hk : k = 1 ∨ k = -1 := by omega
  refine ⟨hk, ?_⟩
  rcases Nat.eq_zero_or_pos a with ha | ha
  · exact .inl ha
  rcases Nat.eq_zero_or_pos b with hb | hb
  · exact .inr (.inl hb)
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have h₁ : -k = K ∨ -k = K + 1 := by
    have hm : ((false, k), (false, k)) ∈ s.cyclicPairs :=
      mem_cyclicPairs_of_infix (l := replicate a' (false, k))
        (l' := replicate (b' + 1) (true, k - R) ++ (true, g) :: rest) (by
          simpa [replicate_succ', List.append_assoc] using hrot)
    simpa using (hgap _ hm).1 rfl
  have h₂ : k - R = K ∨ k - R = K + 1 := by
    obtain ⟨y, l', hy, hy1⟩ : ∃ y l',
        replicate b' (true, k - R) ++ (true, g) :: rest = y :: l' ∧ y.1 = true := by
      cases b' <;> simp [replicate_succ]
    have hm : ((true, k - R), y) ∈ s.cyclicPairs :=
      mem_cyclicPairs_of_infix (l := replicate (a' + 2) (false, k)) (l' := l') (by
        rw [← hy]
        simpa [replicate_succ, List.append_assoc] using hrot)
    simpa using (hgap _ hm).1 (by simp [hy1])
  have hRk : R = 3 * k := by
    rcases le_or_gt 0 R with h0 | h0
    · rw [abs_of_nonneg h0] at hR
      omega
    · rw [abs_of_neg h0] at hR
      omega
  refine .inr (.inr ⟨hRk, ?_⟩)
  by_contra hlong
  rw [not_or, not_le, not_le] at hlong
  obtain ⟨c, rfl⟩ : ∃ c, a' = c + 1 := ⟨a' - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, b' = d + 1 := ⟨b' - 1, by omega⟩
  rw [hRk, show k - 3 * k = -2 * k by ring] at hrot
  -- turn the word to start with the last three letters of the first run
  obtain ⟨g', r', hd⟩ : ∃ g' r', replicate d (true, -2 * k) ++ (true, g) :: rest =
      (true, g') :: r' := by
    cases d <;> simp [replicate_succ]
  refine not_two_inner φ hn hs h hk (g := g') (rest := r' ++ replicate c (false, k))
    (hrot.trans ?_)
  rw [show c + 1 + 1 + 1 = c + 3 by ring, replicate_add c 3, show d + 1 + 1 = 2 + d by ring,
    replicate_add 2 d]
  simp only [List.append_assoc]
  rw [hd]
  exact List.isRotated_append.trans (by simp [replicate_succ, IsRotated.refl])

/-- The inverse of the second letter. -/
private def invSecond : MulAut (FreeGroup (Fin 2)) :=
  MonoidHom.toMulEquiv (lift ![of 0, (of 1)⁻¹]) (lift ![of 0, (of 1)⁻¹])
    (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp)
    (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp)

/-- The syllable of the inverse word between two letters. -/
private def invPair (q : (Bool × ℤ) × (Bool × ℤ)) : Bool × ℤ := (!q.2.1, -q.1.2)

/-- The entries of a reversed list, in pairs, are pairs of the list exchanged. -/
private theorem mem_zip_of_reverse {α : Type*} : ∀ {l : List α} {r : α} {q : α × α},
    q ∈ l.reverse.succPairs r → (q.2, q.1) ∈ (r :: l).zip l
  | [], _, _, h => by simp [succPairs] at h
  | a :: l, r, q, h => by
    rw [reverse_cons, succPairs_append, mem_append] at h
    rw [zip_cons_cons, mem_cons]
    rcases h with h | h
    · exact .inr (mem_zip_of_reverse h)
    · obtain rfl : q = (a, r) := by simpa [succPairs] using h
      exact .inl rfl

/-- The cyclic pairs of a reversed list are those of the list exchanged. -/
private theorem mem_cyclicPairs_of_reverse {α : Type*} {z : α} {u : List α} {q₁ q₂ : α}
    (h : (q₁, q₂) ∈ (z :: u).reverse.cyclicPairs) : (q₂, q₁) ∈ (z :: u).succPairs z := by
  obtain ⟨y, v, hy⟩ : ∃ y v, (z :: u).reverse = y :: v := exists_cons_of_ne_nil (by simp)
  rw [hy, cyclicPairs, ← hy] at h
  have hin : ∀ (l : List α) (a r : α) (q : α × α), q ∈ (a :: l).zip l →
      q ∈ (a :: l).succPairs r := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih =>
      intro a r q hq
      rw [zip_cons_cons, mem_cons] at hq
      rw [succPairs, mem_cons]
      exact hq.imp_right (ih b r q)
  have hlast : ∀ (l : List α) (a r : α), ((a :: l).getLast (cons_ne_nil _ _), r) ∈
      (a :: l).succPairs r := by
    intro l
    induction l with
    | nil => simp [succPairs]
    | cons b l ih => intro a r; rw [succPairs, getLast_cons_cons]; exact mem_cons_of_mem _ (ih b r)
  have hyl : y = (z :: u).getLast (cons_ne_nil _ _) := by
    have := congrArg head? hy
    rw [head?_reverse, getLast?_eq_some_getLast (cons_ne_nil _ _)] at this
    simpa using this.symm
  have := mem_zip_of_reverse h
  rw [zip_cons_cons, mem_cons] at this
  rcases this with e | e
  · rw [hyl, Prod.ext_iff] at e
    simp only at e
    rw [e.1, e.2]
    exact hlast u z z
  · exact hin u z z _ e

/-- Pairs that follow each other share an entry. -/
private theorem fst_eq_snd_of_mem_succPairs {α : Type*} : ∀ {l : List α} {a r : α} {z : α × α},
    z.1 = r → ∀ {q : (α × α) × (α × α)},
      q ∈ ((a :: l).succPairs r).succPairs z → q.1.2 = q.2.1
  | [], a, r, z, hz, q, h => by
    obtain rfl : q = ((a, r), z) := by simpa [succPairs] using h
    exact hz.symm
  | b :: l, a, r, z, hz, q, h => by
    obtain ⟨w, v, hw, hwb⟩ : ∃ w v, (b :: l).succPairs r = w :: v ∧ w.1 = b := by
      cases l <;> simp [succPairs]
    rw [succPairs, hw, succPairs, mem_cons] at h
    rcases h with rfl | h
    · exact hwb.symm
    · exact fst_eq_snd_of_mem_succPairs hz (hw ▸ h)

/-- The last pair ends at the end value. -/
private theorem snd_of_getLast_succPairs {α : Type*} : ∀ {l : List α} {r : α} {q : α × α},
    (l.succPairs r).getLast? = some q → q.2 = r
  | [], _, _, h => by simp [succPairs] at h
  | [a], r, q, h => by simp [succPairs] at h; simp [← h]
  | a :: b :: l, r, q, h => by
    obtain ⟨w, v, hw⟩ : ∃ w v, (b :: l).succPairs r = w :: v := by cases l <;> simp [succPairs]
    rw [succPairs, hw, getLast?_cons_cons, ← hw] at h
    exact snd_of_getLast_succPairs h

/-- The syllables of the inverse word. -/
private theorem syllableProd_invPair : ∀ (a : Bool × ℤ) (l : List (Bool × ℤ)) (r : Bool × ℤ),
    syllableProd (((a :: l).succPairs r).map invPair).reverse =
      (mk [((0 : Fin 2), r.1)])⁻¹ * (syllableProd (a :: l))⁻¹ * mk [((0 : Fin 2), a.1)]
  | a, [], r => by
    obtain ⟨e, g⟩ := a
    obtain ⟨e', g'⟩ := r
    cases e <;> cases e' <;> simp [succPairs, invPair, syllableVal, mk_letter] <;> group
  | a, b :: l, r => by
    rw [succPairs, map_cons, reverse_cons, syllableProd_append, syllableProd_invPair b l r]
    simp only [syllableProd_cons, syllableProd_nil]
    obtain ⟨e, g⟩ := a
    obtain ⟨e', g'⟩ := b
    cases e <;> cases e' <;> simp [invPair, syllableVal, mk_letter] <;> group

/-- The mirror of `le_of_run_of_isConj_commutator`: if the gap at the change of sign goes on in
the second run, and the first has the gaps `k - R` before it. -/
theorem le_of_run_before_change_of_isConj_commutator (φ : MulAut (FreeGroup (Fin 2))) {n : ℤ}
    (hn : n ≠ 0) {s : List (Bool × ℤ)} (hs : IsTight s)
    (h : IsConj (syllableProd s) (φ (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹)))
    {a b : ℕ} (hab : 1 ≤ a + b) {k R g : ℤ} (hR : 3 ≤ |R|) {e : Bool} {rest : List (Bool × ℤ)}
    (hrot : s.IsRotated
      (replicate a (e, k - R) ++ (e, k) :: (replicate b (!e, k) ++ (!e, g) :: rest))) :
    (k = 1 ∨ k = -1) ∧ (b = 0 ∨ a = 0 ∨ R = 3 * k ∧ (b ≤ 1 ∨ a ≤ 1)) := by
  obtain ⟨x, l, hl, hx⟩ : ∃ x l,
      replicate a (e, k - R) ++ (e, k) :: (replicate b (!e, k) ++ (!e, g) :: rest) = x :: l ∧
        x.1 = e := by
    cases a <;> simp [replicate_succ]
  have hrot' : s.IsRotated (x :: l) := hl ▸ hrot
  set t := (((x :: l).succPairs x).map invPair).reverse with ht
  have hmem : ∀ q ∈ (x :: l).succPairs x, q.1.2 = 0 → q.1.1 = q.2.1 := fun q hq =>
    hs q ((cyclicPairs_perm_of_isRotated hrot').mem_iff.1 hq)
  have htight : IsTight t := by
    obtain ⟨z, u, hu, hz⟩ : ∃ z u, (x :: l).succPairs x = z :: u ∧ z.1 = x := by
      cases l <;> simp [succPairs]
    intro q hq h0
    rw [ht, hu, ← map_reverse, cyclicPairs_map, mem_map] at hq
    obtain ⟨⟨q₁, q₂⟩, hq, rfl⟩ := hq
    have hswap : (q₂, q₁) ∈ (z :: u).succPairs z := mem_cyclicPairs_of_reverse hq
    have hadj := fst_eq_snd_of_mem_succPairs hz (hu ▸ hswap)
    have hq₁ : q₁ ∈ (x :: l).succPairs x := hu ▸ mem_reverse.1 (mem_of_mem_cyclicPairs hq).1
    have h1 := hmem q₁ hq₁ (by simpa [invPair] using h0)
    simp only at hadj
    simp [invPair, hadj, h1]
  obtain ⟨u, hu⟩ := isConj_iff.1
    ((isConj_of_isRotated hrot').trans h)
  have hconj : IsConj (syllableProd t)
      ((φ * invSecond) (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹)) := by
    have e2 : invSecond (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹) =
        (of 1)⁻¹ * (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹)⁻¹ * of 1 := by
      simp [invSecond, MonoidHom.toMulEquiv, mul_assoc]
    rw [MulAut.mul_apply, e2, ht, syllableProd_invPair, _root_.map_mul, _root_.map_mul,
      _root_.map_inv, _root_.map_inv, ← hu]
    exact isConj_iff.2 ⟨(φ (of 1))⁻¹ * u * mk [((0 : Fin 2), x.1)], by group⟩
  -- the inverse word starts with the second run
  obtain ⟨g', r', hr'⟩ : ∃ g' r', t.IsRotated
      (replicate (b + 1) (e, -k) ++ replicate a (!e, -k + R) ++ (!e, g') :: r') := by
    have hP : (x :: l).succPairs x =
        (replicate a (e, k - R)).succPairs (e, k) ++ ((e, k) :: (replicate b (!e, k) ++
          (!e, g) :: rest)).succPairs x := by rw [← hl, succPairs_append]
    have h₁ : ((replicate a (e, k - R)).succPairs (e, k)).map invPair =
        replicate a (!e, -k + R) := by
      have key : ∀ (a : ℕ) (c : ℤ), (((replicate a ((e, c) : Bool × ℤ)).succPairs (e, k)).map
          invPair) = replicate a (!e, -c) := by
        intro a c
        induction a with
        | zero => rfl
        | succ a ih =>
          cases a with
          | zero => simp [succPairs, invPair]
          | succ a =>
            rw [replicate_succ, replicate_succ, succPairs, map_cons, ← replicate_succ, ih]
            simp [invPair, replicate_succ]
      rw [key]
      ring_nf
    obtain ⟨w, h₂⟩ : ∃ w, ((((e, k) :: (replicate b (!e, k) ++ (!e, g) :: rest))).succPairs x).map
        invPair = replicate (b + 1) (e, -k) ++ w ∧ w ≠ [] ∧ ∀ p ∈ w.getLast?, p.1 = !e := by
      have key : ∀ (b : ℕ) (d : Bool), ((((d, k) :: (replicate b (!e, k) ++ (!e, g) :: rest))
          ).succPairs x).map invPair = replicate (b + 1) (e, -k) ++
            ((((!e, g) :: rest).succPairs x).map invPair) := by
        intro b
        induction b with
        | zero => simp [succPairs, invPair]
        | succ b ih =>
          intro d
          rw [replicate_succ, cons_append, succPairs, map_cons, ih (!e)]
          simp [invPair, replicate_succ]
      refine ⟨_, key b e, by cases rest <;> simp [succPairs], fun p hp => ?_⟩
      rw [getLast?_map, Option.mem_def, Option.map_eq_some_iff] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      simp [invPair, snd_of_getLast_succPairs hq, hx]
    obtain ⟨w', ⟨p, hp⟩, hp1⟩ : ∃ w', (∃ p, w = w' ++ [p]) ∧ ∀ p ∈ w.getLast?, p.1 = !e := by
      have hne := h₂.2.1
      exact ⟨w.dropLast, ⟨w.getLast hne, (dropLast_append_getLast hne).symm⟩, h₂.2.2⟩
    subst hp
    simp only [getLast?_append, getLast?_singleton, Option.some_or, Option.mem_def,
      Option.some.injEq, forall_eq'] at hp1
    obtain ⟨pe, pg⟩ := p
    simp only at hp1
    subst hp1
    refine ⟨pg, w'.reverse, ?_⟩
    rw [ht, hP, map_append, reverse_append, h₁, h₂.1]
    simp only [reverse_append, reverse_replicate, reverse_singleton, append_assoc]
    exact (isRotated_append (l := (!e, pg) :: w'.reverse)
      (l' := replicate (b + 1) (e, -k) ++ replicate a (!e, -k + R))).trans
        (by simp [append_assoc, IsRotated.refl])
  obtain ⟨hk, hcase⟩ := le_of_run_of_isConj_commutator (φ * invSecond) hn htight hconj
    (show 1 ≤ b + a by omega) (k := -k) (R := -R) (g := g') (by rwa [abs_neg]) (rest := r')
    (by simpa using hr')
  exact ⟨by omega, hcase.imp_right fun h => h.imp_right fun h => ⟨by omega, h.2⟩⟩

/-- **The two sides of a change of sign.** In a word of the orbit of the commutator whose signed
gaps between equal signs take two values, the gaps just before and just after a change of sign
have different ones. -/
theorem false_of_equal_flanks_of_isConj_commutator (φ : MulAut (FreeGroup (Fin 2))) {n : ℤ}
    (hn : n ≠ 0) {s : List (Bool × ℤ)} (hs : IsTight s)
    (h : IsConj (syllableProd s) (φ (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹)))
    {e : Bool} {g₀ g₁ g₂ g₃ : ℤ} {rest : List (Bool × ℤ)}
    (hrot : s.IsRotated ((e, g₀) :: (e, g₁) :: (!e, g₂) :: (!e, g₃) :: rest))
    (heq : g₂ = -g₀)
    (hne : ∃ q ∈ s.cyclicPairs, q.1.1 = q.2.1 ∧
      (bif q.1.1 then q.1.2 else -q.1.2) ≠ bif e then g₀ else -g₀) : False := by
  wlog he : e = false generalizing φ s e rest with H
  · replace he : e = true := by simpa using he
    subst he
    set f : Bool × ℤ → Bool × ℤ := fun p => (!p.1, p.2)
    have hprod : ∀ l, invFirst (syllableProd l) = syllableProd (l.map f) := fun l =>
      invFirst_syllableProd l
    refine H (φ := invFirst * φ) (s := s.map f) (e := false) (rest := rest.map f) ?_ ?_ ?_ ?_ rfl
    · intro q hq
      rw [cyclicPairs_map, List.mem_map] at hq
      obtain ⟨q, hq, rfl⟩ := hq
      intro h0
      simp [f, hs q hq h0]
    · rw [← hprod]
      exact invFirst.toMonoidHom.map_isConj h
    · simpa [f] using hrot.map f
    · obtain ⟨q, hq, hqs, hqne⟩ := hne
      refine ⟨Prod.map f f q, by rw [cyclicPairs_map]; exact mem_map_of_mem hq,
        by simp [f, hqs], fun hc => hqne ?_⟩
      rcases hh : q.1.1 <;> simp [f, hh] at hc ⊢ <;> omega
  subst he
  simp only [Bool.not_false, cond_false] at hrot hne
  obtain ⟨K, τ, hτ, hgap⟩ := exists_signedGap_of_isConj_commutator φ hn hs h (by
    rw [hrot.perm.length_eq]
    simp)
  have hturn : -g₁ = τ := by
    simpa using (hgap _ (mem_cyclicPairs_of_infix (x := (false, g₁)) (y := (true, g₂))
      (l := [(false, g₀)]) hrot)).2 (by simp)
  have hg₀ : -g₀ = K ∨ -g₀ = K + 1 := by
    simpa using (hgap _ (mem_cyclicPairs_of_infix (x := (false, g₀)) (y := (false, g₁)) (l := [])
      hrot)).1 rfl
  obtain ⟨q₁, hq₁, hq₁s, hq₁ne⟩ := hne
  set δ := (bif q₁.1.1 then q₁.1.2 else -q₁.1.2) + g₀ with hδ
  have hδ1 : δ = 1 ∨ δ = -1 := by
    rcases (hgap q₁ hq₁).1 hq₁s with hh | hh <;> omega
  have hval : ∀ q ∈ s.cyclicPairs,
      (q.1.1 = q.2.1 → (bif q.1.1 then q.1.2 else -q.1.2) + g₀ = 0 ∨
        (bif q.1.1 then q.1.2 else -q.1.2) + g₀ = δ) ∧
      (q.1.1 ≠ q.2.1 → (bif q.1.1 then q.1.2 else -q.1.2) = τ) := fun q hq =>
    ⟨fun hs' => by
      rcases (hgap q hq).1 hs' with hh | hh <;> rcases (hgap q₁ hq₁).1 hq₁s with hh' | hh' <;>
        omega, (hgap q hq).2⟩
  -- start at the change of sign
  set a : Bool × ℤ := (false, g₁)
  set l := a :: (true, g₂) :: (true, g₃) :: (rest ++ [(false, g₀)]) with hl
  have hrot' : s.IsRotated l := by
    refine hrot.trans ?_
    simpa [hl, a] using (List.isRotated_append (l := [(false, g₀)])
      (l' := a :: (true, g₂) :: (true, g₃) :: rest))
  have hmem : ∀ q ∈ l.succPairs a, q ∈ s.cyclicPairs := fun q hq =>
    (cyclicPairs_perm_of_isRotated hrot').mem_iff.1 hq
  obtain ⟨v, hv, htight, ψ, hconj⟩ := exists_isConj_readRuns φ h (a := a) rfl hrot' (c := g₀)
    (by simp [succPairs, shiftPair, lead, a]; omega)
    fun q hq => abs_shiftPair_le hτ (by omega) (hgap q hq).1 (hgap q hq).2
  set t := (l.succPairs a).map (shiftPair g₀) with ht
  have hraw : ∀ q ∈ s.cyclicPairs,
      (q.1.1 = true → q.2.1 = true → (shiftPair g₀ q).2 = 0 ∨ (shiftPair g₀ q).2 = δ) ∧
      (q.1.1 = true → q.2.1 = false → (shiftPair g₀ q).2 = τ) ∧
      (q.1.1 = false → q.2.1 = false → (shiftPair g₀ q).2 = 0 ∨ (shiftPair g₀ q).2 = -δ) ∧
      (q.1.1 = false → q.2.1 = true → (shiftPair g₀ q).2 = -τ) := by
    intro q hq
    obtain ⟨h₁, h₂⟩ := hval q hq
    obtain ⟨⟨x, u⟩, ⟨y, w⟩⟩ := q
    cases x <;> cases y <;>
      simp [shiftPair, lead] at h₁ h₂ ⊢ <;> omega
  -- the letters after the change and before it
  obtain ⟨t', ht', hlast⟩ : ∃ t', t = (false, -τ) :: (true, 0) :: t' ∧
      t'.getLast? = some (false, 0) := by
    refine ⟨(((true, g₃) :: (rest ++ [(false, g₀)])).succPairs a).map (shiftPair g₀), ?_, ?_⟩
    · simp [ht, hl, succPairs, shiftPair, lead, a, heq]
      omega
    · rw [show (true, g₃) :: (rest ++ [(false, g₀)]) = ((true, g₃) :: rest) ++ (false, g₀) :: []
        from rfl, succPairs_append]
      simp [succPairs, shiftPair, lead, a]
  have hpairs : ∀ q ∈ ((true, 0) :: t').succPairs (false, 0), ∃ q' ∈ s.cyclicPairs,
      q.1 = shiftPair g₀ q' ∧ q.2.1 = q'.2.1 := by
    intro q hq
    obtain ⟨q', hq', hh⟩ := succPairs_shifted g₀ l a rfl q (by
      rw [← ht, ht', succPairs]; exact mem_cons_of_mem _ hq)
    exact ⟨q', hmem q' hq', hh⟩
  have hzero : ∀ q ∈ ((true, 0) :: t').succPairs (false, 0), q.1.2 = 0 → q.1.1 = q.2.1 := by
    intro q hq
    obtain ⟨q', hq', e₁, e₂⟩ := hpairs q hq
    rw [e₁, e₂]
    exact (abs_shiftPair_le hτ (c := g₀) (by omega) (hgap q' hq').1 (hgap q' hq').2).2
  obtain ⟨p₁, u, hread, hp₁⟩ : ∃ p₁ u, v = p₁ :: u ∧ p₁.1 = decide (0 < -τ) := by
    exact ⟨(decide (0 < -τ), (readRuns ((true, 0) :: t')).1), (readRuns ((true, 0) :: t')).2,
      by rw [hv, ht', readRuns, if_neg (by omega)], rfl⟩
  have hu : u = (readRuns ((true, 0) :: t')).2 := by
    have := hread.symm.trans hv
    rw [ht', readRuns, if_neg (by omega)] at this
    exact (List.cons.inj this).2
  have hp₁2 : 2 ≤ p₁.2 := by
    have := hread.symm.trans hv
    rw [ht', readRuns, if_neg (by omega)] at this
    rw [(List.cons.inj this).1]
    show 2 ≤ (readRuns ((true, 0) :: t')).1
    have hge : 1 ≤ (readRuns t').1 := by
      cases t' with
      | nil => simp at hlast
      | cons b w =>
        have hb : b.1 = true := (hzero ((true, 0), b) (by simp [succPairs]) rfl).symm
        have := (readRuns_spec (b :: w) fun q hq => ?_).2.2 b w rfl
        · simpa [hb] using this
        · obtain ⟨q', hq', e₁, e₂⟩ := hpairs q (by simp [succPairs, hq])
          rw [e₁, e₂]
          exact abs_shiftPair_le hτ (by omega) (hgap q' hq').1 (hgap q' hq').2
    simp [readRuns]
    omega
  -- three syllables at least
  have hlen : 3 ≤ v.length := by
    have hcount : v.length = (l.succPairs a).countP fun q => decide ((shiftPair g₀ q).2 ≠ 0) := by
      rw [hv, length_readRuns, ht, countP_map]
      rfl
    obtain ⟨qt, hqt, hqt₁, hqt₂⟩ := exists_turn (l := l) (r := a) rfl ⟨(true, g₂), by simp [hl]⟩
    have hq₁' : q₁ ∈ l.succPairs a := (cyclicPairs_perm_of_isRotated hrot').mem_iff.2 hq₁
    have hhead : (a, (true, g₂)) ∈ l.succPairs a := by simp [hl, succPairs]
    have h3 : ({(a, (true, g₂)), qt, q₁} : Finset _).card = 3 := by
      refine Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩
      · exact fun hh => Bool.false_ne_true ((congrArg (fun q => q.1.1) hh).trans hqt₁)
      · exact fun hh => Bool.false_ne_true
          ((congrArg (fun q => q.1.1) hh).trans (hq₁s.trans (congrArg (fun q => q.2.1) hh).symm))
      · exact fun hh => Bool.false_ne_true
          (((congrArg (fun q => q.2.1) hh.symm).trans hqt₂).symm.trans
            (hq₁s.symm.trans ((congrArg (fun q => q.1.1) hh.symm).trans hqt₁)))
    have hsub : ({(a, (true, g₂)), qt, q₁} : Finset _) ⊆
        ((l.succPairs a).filter fun q => decide ((shiftPair g₀ q).2 ≠ 0)).toFinset := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      rcases hq with rfl | rfl | rfl
      · refine ⟨hhead, ?_⟩
        simp [shiftPair, lead, a]
        omega
      · refine ⟨hqt, ?_⟩
        have := (hraw _ (hmem _ hqt)).2.1 hqt₁ hqt₂
        omega
      · refine ⟨hq₁', ?_⟩
        obtain ⟨⟨x, w⟩, ⟨y, w'⟩⟩ := q
        simp only at hq₁s
        subst hq₁s
        cases x <;> simp [shiftPair, lead] at hδ ⊢ <;> omega
    have := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
    rw [h3, ← countP_eq_length_filter] at this
    omega
  obtain ⟨L, σ, hσ, hgap'⟩ := exists_signedGap_of_isConj_commutator ψ hn htight hconj hlen
  -- the second run and the last one
  obtain ⟨p₂, u', rfl⟩ : ∃ p₂ u', u = p₂ :: u' := by
    cases u with
    | nil => simp [hread] at hlen
    | cons p₂ u' => exact ⟨p₂, u', rfl⟩
  obtain ⟨pz, hpz⟩ : ∃ pz, pz ∈ (p₂ :: u').getLast? :=
    ⟨_, getLast?_eq_some_getLast (cons_ne_nil p₂ u')⟩
  have hfirst : (p₁, p₂) ∈ v.cyclicPairs := by simp [hread, cyclicPairs, succPairs]
  have hwrap : (pz, p₁) ∈ v.cyclicPairs := by
    obtain ⟨w, hw⟩ := getLast?_eq_some_iff.1 hpz
    rw [hread, hw, cyclicPairs, show p₁ :: (w ++ [pz]) = (p₁ :: w) ++ pz :: [] from rfl,
      succPairs_append, mem_append]
    exact .inr (by simp [succPairs])
  obtain ⟨qz, hqz, hqz0, hqz2, hpz1, hpz2⟩ :=
    (exists_of_getLast_readRuns hzero).2 pz (by rw [← hu]; exact hpz)
  replace hpz2 := hpz2 (by rw [getLast?_cons_of_ne_nil (by rintro rfl; simp at hlast), hlast])
  obtain ⟨qz', hqz', ez₁, ez₂⟩ := hpairs qz hqz
  obtain ⟨g₄, hg₄, hg₄0, hp₂1⟩ := exists_of_head_readRuns (r := (false, 0)) hzero (by simp) p₂
    (by rw [← hu]; simp)
  obtain ⟨q₄, hq₄, e₄⟩ : ∃ q₄ ∈ s.cyclicPairs, (true, g₄) = shiftPair g₀ q₄ := by
    obtain ⟨q₄, hq₄, e⟩ := List.mem_map.1 (show (true, g₄) ∈ t by
      rw [ht']; exact mem_cons_of_mem _ hg₄)
    exact ⟨q₄, hmem q₄ hq₄, e.symm⟩
  have hne₁ : ∀ p : Bool × ℤ, (∀ d, p.1 = decide (0 < d) → d = τ → p.1 ≠ p₁.1) := by
    intro p d hp hd
    rw [hp, hp₁, hd]
    rcases hτ with rfl | rfl <;> decide
  by_cases hd : δ = τ
  · have hg₄τ : g₄ = τ := by
      have hq4 : q₄.1.1 = true := (congrArg Prod.fst e₄).symm
      have hg : g₄ = (shiftPair g₀ q₄).2 := congrArg Prod.snd e₄
      rcases hh : q₄.2.1 with _ | _
      · exact hg.trans ((hraw q₄ hq₄).2.1 hq4 hh)
      · rcases (hraw q₄ hq₄).1 hq4 hh with h0 | h0 <;> omega
    have := (hgap' _ hfirst).2 (hne₁ p₂ g₄ hp₂1 hg₄τ).symm
    rcases hh : p₁.1 <;> simp [hh] at this <;> omega
  · have hqzτ : qz.1.2 = τ := by
      rw [ez₁]
      rw [ez₁] at hqz0
      rw [ez₂] at hqz2
      rcases hh : qz'.1.1 with _ | _
      · rcases (hraw qz' hqz').2.2.1 hh hqz2 with h0 | h0 <;> omega
      · exact (hraw qz' hqz').2.1 hh hqz2
    have := (hgap' _ hwrap).2 (hne₁ pz qz.1.2 hpz1 hqzτ)
    rcases hh : pz.1 <;> simp [hh] at this <;> omega

end FreeGroup
