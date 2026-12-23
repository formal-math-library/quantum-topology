/-
The homomorphism of a function with finitely many jumps.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Int.Interval
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The homomorphism of a function with finitely many jumps

If each right translation changes a function on a group at finitely many elements only, the sum
of its jumps is additive in the translation.  Along a line the sum telescopes to the difference
of the two ends.  A finitely generated group acting on a set so that any two points are told
apart by such a function, whose ends differ over these two points only, therefore has finitely
many orbits of points fixed by elements of infinite order.

## Main results

* `JumpSum.add`: the sum of the jumps is a homomorphism.
* `JumpSum.finite_orbits`: the bound on the orbits.
-/

open Set Function

namespace JumpSum

variable {Q : Type*} [Group Q] {ν : Q → ℚ}

/-- The sum of the jumps of a function under a right translation. -/
noncomputable def jumpSum (ν : Q → ℚ) (s : Q) : ℚ :=
  ∑ᶠ x, (ν (x * s) - ν x)

/-- The jumps have finite support. -/
theorem finite_support (hν : ∀ s, {x | ν (x * s) ≠ ν x}.Finite) (s : Q) :
    (support fun x => ν (x * s) - ν x).Finite :=
  (hν s).subset fun _ hx e => hx (sub_eq_zero.2 e)

/-- The sum of the jumps is additive. -/
theorem add (hν : ∀ s, {x | ν (x * s) ≠ ν x}.Finite) (s t : Q) :
    jumpSum ν (s * t) = jumpSum ν s + jumpSum ν t := by
  have h2 : (support fun x => ν (x * s * t) - ν (x * s)).Finite :=
    (finite_support hν t).preimage (mul_left_injective s).injOn
  have hre : ∑ᶠ x, (ν (x * s * t) - ν (x * s)) = jumpSum ν t :=
    finsum_comp_equiv (Equiv.mulRight s) (f := fun x => ν (x * t) - ν x)
  rw [← hre, jumpSum, jumpSum, ← finsum_add_distrib (finite_support hν s) h2]
  refine finsum_congr fun x => ?_
  rw [mul_assoc]
  ring

/-- A telescoping sum over the integers. -/
theorem sum_line (f : ℤ → ℚ) {c d : ℚ} {N : ℤ} (hc : ∀ n, N ≤ n → f n = c)
    (hd : ∀ n, N ≤ n → f (-n) = d) : ∑ᶠ n, (f (n + 1) - f n) = c - d := by
  wlog hN : 0 ≤ N generalizing N
  · exact this (N := 0) (fun n hn => hc n (by omega)) (fun n hn => hd n (by omega)) le_rfl
  rw [finsum_eq_sum_of_support_subset (s := Finset.Ico (-N - 1) (N + 1)) _ fun n hn => ?_]
  · have key : ∀ m : ℕ, ∑ n ∈ Finset.Ico (-N - 1) (-N - 1 + m), (f (n + 1) - f n) =
        f (-N - 1 + m) - f (-N - 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show Finset.Ico (-N - 1) (-N - 1 + ((m + 1 : ℕ) : ℤ)) =
          insert (-N - 1 + (m : ℤ)) (Finset.Ico (-N - 1) (-N - 1 + m)) by ext; simp; omega,
          Finset.sum_insert (by simp), ih]
        push_cast
        rw [← add_assoc]
        ring
    have := key (2 * N + 2).toNat
    rw [show -N - 1 + ((2 * N + 2).toNat : ℤ) = N + 1 by omega] at this
    rw [this, hc _ (by omega), show -N - 1 = -(N + 1) by ring, hd _ (by omega)]
  · rw [Finset.coe_Ico, Set.mem_Ico]
    by_contra hne
    refine hn (show f (n + 1) - f n = 0 from ?_)
    by_cases h : n < -N - 1
    · have h1 := hd (-(n + 1)) (by omega)
      have h2 := hd (-n) (by omega)
      rw [neg_neg] at h1 h2
      rw [h1, h2, sub_self]
    · rw [hc (n + 1) (by omega), hc n (by omega), sub_self]

/-- A line meets a finite set finitely often. -/
theorem finite_setOf_zpow {a : Q} (ha : ¬ IsOfFinOrder a) {S : Set Q} (hS : S.Finite) :
    {n : ℤ | a ^ n ∈ S}.Finite :=
  hS.preimage (injective_zpow_iff_not_isOfFinOrder.2 ha).injOn

/-- The ends of a line do not depend on its base point. -/
theorem exists_ends_base (hν : ∀ s, {x | ν (x * s) ≠ ν x}.Finite) {a : Q}
    (ha : ¬ IsOfFinOrder a) (y : Q) {c d : ℚ} {N : ℤ}
    (hN : ∀ n : ℤ, N ≤ n → ν (a ^ n) = c ∧ ν (a ^ (-n)) = d) :
    ∃ M : ℤ, ∀ n : ℤ, M ≤ n → ν (a ^ n * y) = c ∧ ν (a ^ (-n) * y) = d := by
  have hf := finite_setOf_zpow ha (hν y)
  obtain ⟨A, hA⟩ := hf.bddAbove
  obtain ⟨B, hB⟩ := hf.bddBelow
  refine ⟨max N (max (A + 1) (-B + 1)), fun n hn => ⟨?_, ?_⟩⟩
  · rw [← (hN n (by omega)).1]
    by_contra hne
    have := hA hne
    omega
  · rw [← (hN n (by omega)).2]
    by_contra hne
    have := hB hne
    omega

/-- The sum of the jumps along an element, split into its lines. -/
theorem jumpSum_eq_finsum_lines (hν : ∀ s, {x | ν (x * s) ≠ ν x}.Finite) {a : Q}
    (ha : ¬ IsOfFinOrder a) :
    (support fun C : Q ⧸ Subgroup.zpowers a =>
        ∑ᶠ n : ℤ, (ν (C.out * a ^ (n + 1)) - ν (C.out * a ^ n))).Finite ∧
      jumpSum ν a = ∑ᶠ C : Q ⧸ Subgroup.zpowers a,
        ∑ᶠ n : ℤ, (ν (C.out * a ^ (n + 1)) - ν (C.out * a ^ n)) := by
  let F : (Q ⧸ Subgroup.zpowers a) × ℤ → ℚ := fun p =>
    ν (p.1.out * a ^ (p.2 + 1)) - ν (p.1.out * a ^ p.2)
  have hinj : Injective fun p : (Q ⧸ Subgroup.zpowers a) × ℤ => p.1.out * a ^ p.2 := by
    rintro ⟨C, n⟩ ⟨C', n'⟩ (h : C.out * a ^ n = C'.out * a ^ n')
    have hC : C = C' := by
      rw [← QuotientGroup.out_eq' C, ← QuotientGroup.out_eq' C']
      exact QuotientGroup.eq.2 (Subgroup.mem_zpowers_iff.2
        ⟨n - n', by rw [zpow_sub, eq_inv_mul_iff_mul_eq, ← mul_assoc, h, mul_inv_cancel_right]⟩)
    subst hC
    rw [(injective_zpow_iff_not_isOfFinOrder.2 ha) (mul_left_cancel h)]
  have hsurj : Surjective fun p : (Q ⧸ Subgroup.zpowers a) × ℤ => p.1.out * a ^ p.2 := by
    intro x
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.zpowers a) x
    exact ⟨(QuotientGroup.mk x, -k), by simp [hk]⟩
  let e := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  have hF : F = fun p => ν (e p * a) - ν (e p) := funext fun p => by
    show F p = ν (p.1.out * a ^ p.2 * a) - ν (p.1.out * a ^ p.2)
    simp [F, zpow_add_one, mul_assoc]
  have hfin : (support F).Finite := by
    rw [hF]
    exact (finite_support hν a).preimage e.injective.injOn
  refine ⟨(hfin.image Prod.fst).subset fun C hC => ?_, ?_⟩
  · obtain ⟨n, hn⟩ : ∃ n, F (C, n) ≠ 0 := by
      by_contra hno
      exact hC (finsum_eq_zero_of_forall_eq_zero fun n => by_contra fun hn => hno ⟨n, hn⟩)
    exact ⟨(C, n), hn, rfl⟩
  · rw [← finsum_curry F hfin, hF, finsum_comp_equiv e (f := fun x => ν (x * a) - ν x)]
    rfl

variable {T : Type*} [MulAction Q T]

/-- A function that tells two points apart: its jumps are finite and along the elements of
infinite order its ends differ exactly for the elements fixing one of the two. -/
structure TellsApart (ν : Q → ℚ) (p q : T) : Prop where
  jump : ∀ s, {x | ν (x * s) ≠ ν x}.Finite
  ends : ∀ (a : Q) (r : T), ¬ IsOfFinOrder a → a • r = r → ∃ c d N,
    (∀ n : ℤ, N ≤ n → ν (a ^ n) = c ∧ ν (a ^ (-n)) = d) ∧ (c ≠ d ↔ r = p ∨ r = q)

/-- The line through a point has the ends of the conjugate element. -/
theorem TellsApart.sum_line_eq {p q : T} (h : TellsApart ν p q) {a : Q} (ha : ¬ IsOfFinOrder a)
    {r : T} (har : a • r = r) (x : Q) :
    ∃ c d N, (∀ n : ℤ, N ≤ n → ν ((x * a * x⁻¹) ^ n) = c ∧ ν ((x * a * x⁻¹) ^ (-n)) = d) ∧
      (c ≠ d ↔ x • r = p ∨ x • r = q) ∧
      ∑ᶠ n : ℤ, (ν (x * a ^ (n + 1)) - ν (x * a ^ n)) = c - d := by
  have hb : ¬ IsOfFinOrder (x * a * x⁻¹) :=
    fun hf => ha (by simpa [mul_assoc] using (MulAut.conj x⁻¹).toMonoidHom.isOfFinOrder hf)
  have hfix : (x * a * x⁻¹) • x • r = x • r := by
    rw [smul_smul, inv_mul_cancel_right, mul_smul, har]
  obtain ⟨c, d, N, hN, hiff⟩ := h.ends _ _ hb hfix
  obtain ⟨M, hM⟩ := exists_ends_base h.jump hb x hN
  refine ⟨c, d, N, hN, hiff, ?_⟩
  have e : ∀ n : ℤ, x * a ^ n = (x * a * x⁻¹) ^ n * x := fun n => by simp [conj_zpow]
  simp only [e]
  exact sum_line (fun n => ν ((x * a * x⁻¹) ^ n * x)) (fun n hn => (hM n hn).1)
    fun n hn => (hM n hn).2

/-- No jump is seen along an element over a third orbit. -/
theorem TellsApart.jumpSum_eq_zero {p q : T} (h : TellsApart ν p q) {a : Q}
    (ha : ¬ IsOfFinOrder a) {r : T} (har : a • r = r) (hr : ∀ x : Q, x • r ≠ p ∧ x • r ≠ q) :
    jumpSum ν a = 0 := by
  rw [(jumpSum_eq_finsum_lines h.jump ha).2]
  refine finsum_eq_zero_of_forall_eq_zero fun C => ?_
  obtain ⟨c, d, N, -, hiff, hsum⟩ := h.sum_line_eq ha har C.out
  rw [hsum, sub_eq_zero]
  by_contra hne
  exact (hiff.1 hne).elim (hr _).1 (hr _).2

/-- The jumps along an element over one of the two points do not cancel. -/
theorem TellsApart.jumpSum_ne_zero {p q : T} (h : TellsApart ν p q)
    (hcomm : ∀ x y : Q, x • q = q → y • q = q → Commute x y) {a : Q} (ha : ¬ IsOfFinOrder a)
    (haq : a • q = q) (hpq : ∀ x : Q, x • q ≠ p) : jumpSum ν a ≠ 0 := by
  classical
  obtain ⟨c, d, N, hN, hiff⟩ := h.ends a q ha haq
  have hcd : c ≠ d := hiff.2 (Or.inr rfl)
  obtain ⟨hfin, heq⟩ := jumpSum_eq_finsum_lines h.jump ha
  have hline : ∀ C : Q ⧸ Subgroup.zpowers a,
      ∑ᶠ n : ℤ, (ν (C.out * a ^ (n + 1)) - ν (C.out * a ^ n)) =
        if C.out • q = q then c - d else 0 := fun C => by
    obtain ⟨c', d', N', hN', hiff', hsum⟩ := h.sum_line_eq ha haq C.out
    rw [hsum]
    split_ifs with hC
    · rw [show C.out * a * C.out⁻¹ = a by
        rw [(hcomm _ _ hC haq).eq, mul_inv_cancel_right]] at hN'
      have h1 := hN' (max N N') (le_max_right _ _)
      have h2 := hN (max N N') (le_max_left _ _)
      rw [← h1.1, ← h1.2, h2.1, h2.2]
    · rw [sub_eq_zero]
      by_contra hne
      exact (hiff'.1 hne).elim (hpq _) hC
  rw [heq]
  simp only [hline] at hfin ⊢
  have hS : {C : Q ⧸ Subgroup.zpowers a | C.out • q = q}.Finite :=
    hfin.subset fun C hC => by simpa [show C.out • q = q from hC, sub_eq_zero] using hcd
  rw [finsum_eq_sum_of_support_subset (s := hS.toFinset) _ fun C hC => ?_,
    Finset.sum_congr (g := fun _ => c - d) rfl fun C hC => by
      rw [if_pos]; exact hS.mem_toFinset.1 hC,
    Finset.sum_const,
    nsmul_eq_mul]
  · refine mul_ne_zero (Nat.cast_ne_zero.2 fun h0 => ?_) (sub_ne_zero.2 hcd)
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.zpowers a) 1
    have : ((1 : Q) : Q ⧸ Subgroup.zpowers a) ∈ hS.toFinset := hS.mem_toFinset.2 (by
      show (QuotientGroup.mk 1 : Q ⧸ Subgroup.zpowers a).out • q = q
      rw [hk, one_mul]
      exact (MulAction.stabilizer Q q).zpow_mem haq k)
    rw [Finset.card_eq_zero.1 h0] at this
    simp at this
  · by_contra hno
    rw [Finset.mem_coe, hS.mem_toFinset] at hno
    exact hC (if_neg hno)

/-- **The bound on the orbits.**  If any two points of different orbits are told apart, and
elements fixing one point commute, then finitely many orbits have points fixed by elements of
infinite order. -/
theorem finite_orbits [Group.FG Q] (hcomm : ∀ (r : T) (x y : Q), x • r = r → y • r = r → Commute x y)
    (htells : ∀ p q : T, p ≠ q → ∃ ν : Q → ℚ, TellsApart ν p q) :
    ∃ s : Set T, s.Finite ∧ ∀ (a : Q) (t : T), ¬ IsOfFinOrder a → a • t = t →
      ∃ y : Q, y • t ∈ s := by
  classical
  obtain ⟨S, hS⟩ := Group.fg_def.1 ‹Group.FG Q›
  let O : Set (MulAction.orbitRel.Quotient Q T) :=
    Quotient.mk _ '' {t : T | ∃ a : Q, ¬ IsOfFinOrder a ∧ a • t = t}
  suffices hO : O.Finite by
    refine ⟨Quotient.out '' O, hO.image _, fun a t ha hat => ?_⟩
    obtain ⟨y, hy⟩ := MulAction.orbitRel_apply.1
      (Quotient.mk_out (s := MulAction.orbitRel Q T) t)
    exact ⟨y, _, ⟨t, ⟨a, ha, hat⟩, rfl⟩, hy.symm⟩
  by_contra hinf
  obtain ⟨F, hF, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (S.card + 2)
  obtain ⟨z, hz⟩ := Finset.card_pos.1 (show 0 < F.card by omega)
  have hrep : ∀ C ∈ F, ∃ t : T, Quotient.mk (MulAction.orbitRel Q T) t = C ∧
      ∃ a : Q, ¬ IsOfFinOrder a ∧ a • t = t := fun C hC => by
    obtain ⟨t, ht, rfl⟩ := hF hC
    exact ⟨t, rfl, ht⟩
  choose r hr a ha har using hrep
  have hne : ∀ C hC C' hC', C ≠ C' → ∀ x : Q, x • r C hC ≠ r C' hC' := fun C hC C' hC' h x e =>
    h <| by
      rw [← hr C hC, ← hr C' hC', ← e]
      exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨x⁻¹, inv_smul_smul x _⟩)
  have hpair : ∀ C : (F.erase z : Finset (MulAction.orbitRel.Quotient Q T)),
      r z hz ≠ r C.1 (Finset.mem_of_mem_erase C.2) := fun C e =>
    hne z hz C.1 _ (Finset.ne_of_mem_erase C.2).symm 1 (by rw [one_smul, e])
  choose ν hν using fun C => htells _ _ (hpair C)
  have hind : LinearIndependent ℚ fun C => fun s : S => jumpSum (ν C) s := by
    rw [Fintype.linearIndependent_iff]
    intro k hk C
    let K : Subgroup Q :=
      { carrier := {x | ∑ D, k D * jumpSum (ν D) x = 0}
        one_mem' := by simp [jumpSum]
        mul_mem' := fun {x y} hx hy => by
          simp only [Set.mem_ofPred_eq] at hx hy ⊢
          simp only [add (hν _).jump, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
        inv_mem' := fun {x} hx => by
          simp only [Set.mem_ofPred_eq] at hx ⊢
          have h0 : ∀ D, jumpSum (ν D) x⁻¹ = -jumpSum (ν D) x := fun D => by
            have := add (hν D).jump x x⁻¹
            rw [mul_inv_cancel] at this
            simp [jumpSum] at this ⊢
            linarith
          simp only [h0, mul_neg, Finset.sum_neg_distrib, hx, neg_zero] }
    have htop : K = ⊤ := top_le_iff.1 (hS ▸ (Subgroup.closure_le K).2 fun s hs => by
      show ∑ D, k D * jumpSum (ν D) s = 0
      simpa [Finset.sum_apply] using congrFun hk ⟨s, hs⟩)
    have hmem := Finset.mem_of_mem_erase C.2
    have hC : ∑ D, k D * jumpSum (ν D) (a C.1 hmem) = 0 := by
      show a C.1 hmem ∈ K
      rw [htop]
      exact Subgroup.mem_top _
    rw [Finset.sum_eq_single C (fun D _ hD => mul_eq_zero_of_right _ ((hν D).jumpSum_eq_zero
      (ha C.1 hmem) (har C.1 hmem) fun x => ⟨hne C.1 hmem z hz (Finset.ne_of_mem_erase C.2) x,
        hne C.1 hmem D.1 _ (fun e => hD (Subtype.ext e.symm)) x⟩)) (by simp)] at hC
    exact (mul_eq_zero.1 hC).resolve_right ((hν C).jumpSum_ne_zero (hcomm _)
      (ha C.1 hmem) (har C.1 hmem) (hne C.1 hmem z hz (Finset.ne_of_mem_erase C.2)))
  have := hind.fintype_card_le_finrank
  simp only [Fintype.card_coe, Module.finrank_fintype_fun_eq_card, Finset.card_erase_of_mem hz,
    hcard] at this
  omega

end JumpSum
