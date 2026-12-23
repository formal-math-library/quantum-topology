/-
The matrices of all crossings of one kind.
-/
import Canon.FoamCategories.Webster.Coevaluation
import Canon.Lemmas.FurtherNotions.WebsterBox.CutRep

/-!
# The matrices of all crossings of one kind

Crossings at all arrangements at once have simple matrices: those of two black strands are diagonal,
and those with a red strand only move this strand.

## Main definitions

* `FurtherNotions.Webster.strandDots`: as many dots on a strand as its label tells.

## Main results

* `FurtherNotions.Webster.cutRep_dotAt`, `FurtherNotions.Webster.cutRep_crossAt_prod`,
  `FurtherNotions.Webster.cutRep_redAt_apply`: the matrices.
-/

namespace FurtherNotions.Webster

open KLR KLRAlgebra
open FoamCat.Webster (Stendhal.dotAt Stendhal.crossAt Stendhal.redAt)

section Dots

variable {I k : Type*} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {ν : Multiset I}

/-- Dots are reflected to themselves. -/
theorem psi_dotAt_pow (a n : ℕ) : psi Q ν (dotAt Q ν a ^ n) = dotAt Q ν a ^ n := by
  have h : psi Q ν (dotAt Q ν a) = dotAt Q ν a := by
    unfold dotAt
    split_ifs
    · exact psi_dotSum Q _
    · exact map_zero _
  induction n with
  | zero => rw [pow_zero, psi_one]
  | succ n ih => rw [pow_succ, psi_mul, ih, h, ← pow_succ', pow_succ]

/-- The dots on the strand in a place, as many as its label tells. -/
noncomputable def strandDots (f : I → ℕ) (a : Fin (Multiset.card ν)) : KLRAlgebra Q ν :=
  ∑ i : Seq ν, dotAt Q ν a ^ f (i a) * idem Q i

/-- Below given labels. -/
theorem idem_mul_strandDots (f : I → ℕ) (a : Fin (Multiset.card ν)) (i : Seq ν) :
    idem Q i * strandDots Q f a = idem Q i * dotAt Q ν a ^ f (i a) := by
  classical
  have h : ∀ j : Seq ν, dotAt Q ν a ^ f (j a) * idem Q j = idem Q j * dotAt Q ν a ^ f (j a) :=
    fun j => (Commute.pow_left (dotAt_mul_idem_comm _ j) _).eq
  rw [strandDots, Finset.mul_sum, Finset.sum_eq_single i (fun j _ hj => by
    rw [h, ← mul_assoc, idem_mul_idem_of_ne Q hj.symm, zero_mul])
      fun h => absurd (Finset.mem_univ i) h, h, ← mul_assoc, idem_mul_idem]

/-- The strand has one label below a box. -/
theorem sum_idem_mul_strandDots {g : Multiset I} {i : Seq ν} {q : ℕ} (f : I → ℕ)
    {a : Fin (Multiset.card (ν + g))} {b : I} (h : ∀ s : Seq g, insertSeq i q s a = b) :
    (∑ s : Seq g, idem Q (insertSeq i q s)) * strandDots Q f a =
      (∑ s : Seq g, idem Q (insertSeq i q s)) * dotAt Q (ν + g) a ^ f b := by
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by rw [idem_mul_strandDots, h]

/-- No dots. -/
theorem strandDots_zero (a : Fin (Multiset.card ν)) : strandDots Q 0 a = 1 := by
  rw [strandDots, ← sum_idem]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.zero_apply, pow_zero, one_mul]

/-- They are reflected to themselves. -/
theorem psi_strandDots (f : I → ℕ) (a : Fin (Multiset.card ν)) :
    psi Q ν (strandDots Q f a) = strandDots Q f a := by
  rw [strandDots, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [psi_mul, psi_idem, psi_dotAt_pow]
  exact (Commute.pow_left (dotAt_mul_idem_comm _ i) _).eq.symm

/-- The crossings of a strand with several others are reflected. -/
theorem psi_prod_tau (b n : ℕ) :
    psi Q ν ((List.range n).map fun a => tau Q ν (b + a)).prod =
        nilCyc (fun a => tau Q ν (b + a)) n ∧
      psi Q ν ((List.range n).reverse.map fun a => tau Q ν (b + a)).prod =
        nilCycUp (fun a => tau Q ν (b + a)) n := by
  induction n with
  | zero => exact ⟨psi_one Q, psi_one Q⟩
  | succ n ih =>
    constructor
    · rw [List.range_succ, List.map_append, List.prod_append, psi_mul, ih.1, List.map_singleton,
        List.prod_singleton, psi_tau, nilCyc_succ]
    · rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons, List.prod_cons, psi_mul, ih.2, psi_tau, nilCycUp_succ]

end Dots

variable {I k : Type*} [Field k] {C : QuantumGroup.CartanDatum I}
  (Q : I → I → MvPolynomial (Fin 2) k) [hQ : Fact (IsParameterPolynomials C Q)] {r : ℕ}
  {lam : Fin r → I → ℕ} (m₀ : Fin r → Prop) [DecidablePred m₀] {ν : Multiset I}

attribute [local instance] cutsFintype

/-- The crossings of a red strand only move this strand. -/
theorem cutRep_redAt_eq_zero {m m' : Fin r} (hm : m' ≠ m) {κ κ' : Cuts r ν} (h : κ m' ≠ κ' m') :
    cutRep C Q lam m₀ (Stendhal.redAt Q lam m) κ κ' = 0 := by
  classical
  rw [Stendhal.redAt, finsum_eq_sum_of_fintype, map_sum, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  have h1 := s.2.kappa_eq_of_ne hm
  rw [map_add, cutRep_up, cutRep_down, Matrix.add_apply, Matrix.single_apply, Matrix.single_apply,
    if_neg, if_neg, add_zero]
  · rintro ⟨rfl, rfl⟩
    exact h h1.symm
  · rintro ⟨rfl, rfl⟩
    exact h h1

/-- A path of two steps of different red strands has one arrangement in its middle. -/
theorem redAt_eq_zero_or {m m' : Fin r} (hm : m ≠ m') {κ κ₁ κ₂ : Cuts r ν}
    (h1 : ∀ i, i ≠ m → κ₁ i = κ i) (h2 : ∀ i, i ≠ m' → κ₂ i = κ i) {κ' : Cuts r ν} (h : κ' ≠ κ) :
    cutRep C Q lam m₀ (Stendhal.redAt Q lam m) κ₁ κ' = 0 ∨
      cutRep C Q lam m₀ (Stendhal.redAt Q lam m') κ' κ₂ = 0 := by
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 h
  rcases eq_or_ne i m with rfl | him
  · exact Or.inr (cutRep_redAt_eq_zero Q m₀ hm (by rwa [h2 i hm]))
  · exact Or.inl (cutRep_redAt_eq_zero Q m₀ him (by rw [h1 i him]; exact hi.symm))

/-- The crossing of a step. -/
theorem cutRep_redAt_apply {m : Fin r} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    cutRep C Q lam m₀ (Stendhal.redAt Q lam m) t.kappa s.kappa =
        strandDots Q (if m₀ m then lam m else 0) h.strand ∧
      cutRep C Q lam m₀ (Stendhal.redAt Q lam m) s.kappa t.kappa =
        strandDots Q (if m₀ m then 0 else lam m) h.strand := by
  classical
  have hne : t.kappa m ≠ s.kappa m := fun e => by
    have := h.kappa_eq
    rw [e] at this
    omega
  let e : Seq ν → {p : StendhalTriple lam ν × StendhalTriple lam ν // p.1.Step m p.2} :=
    fun i => ⟨(⟨i, s.kappa⟩, ⟨i, t.kappa⟩), rfl, h.2⟩
  have he : Function.Injective e := fun i i' h => congrArg (fun p => p.1.1.seq) h
  have he' : ∀ p : {p : StendhalTriple lam ν × StendhalTriple lam ν // p.1.Step m p.2},
      p.1.1.kappa = s.kappa → p.1.2.kappa = t.kappa → p ∈ e '' (Finset.univ : Finset (Seq ν)) := by
    rintro ⟨⟨⟨i, _⟩, ⟨i', _⟩⟩, hp⟩ rfl rfl
    obtain rfl : i' = i := hp.1
    exact ⟨i', Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩
  have hf : ∀ {f f' : I → ℕ} (i : Seq ν), (if m₀ m then f (i h.strand) else f' (i h.strand)) =
      (if m₀ m then f else f') (i h.strand) := fun i => by split_ifs <;> rfl
  constructor
  · rw [Stendhal.redAt, finsum_eq_sum_of_fintype, map_sum, Matrix.sum_apply]
    refine (Finset.sum_of_injOn e he.injOn (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
      (fun p _ hp => ?_) fun i _ => ?_).symm
    · rw [map_add, cutRep_up, cutRep_down, Matrix.add_apply, Matrix.single_apply,
        Matrix.single_apply, if_neg fun h1 => hp (he' p h1.2 h1.1), if_neg, add_zero]
      rintro ⟨h1, h2⟩
      have h3 := p.2.kappa_eq
      have h4 := h.kappa_eq
      rw [h1, h2] at h3
      omega
    · rw [map_add, cutRep_up, cutRep_down, Matrix.add_apply, Matrix.single_apply_same,
        Matrix.single_apply_of_ne _ _ _ _ _ fun h1 => hne (congrArg (· m) h1.1.symm), add_zero]
      exact congrArg (fun n => dotAt Q ν (s.kappa m) ^ n * idem Q i) (hf (f' := 0) i).symm
  · rw [Stendhal.redAt, finsum_eq_sum_of_fintype, map_sum, Matrix.sum_apply]
    refine (Finset.sum_of_injOn e he.injOn (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
      (fun p _ hp => ?_) fun i _ => ?_).symm
    · rw [map_add, cutRep_up, cutRep_down, Matrix.add_apply, Matrix.single_apply,
        Matrix.single_apply, if_neg, if_neg fun h1 => hp (he' p h1.1 h1.2), add_zero]
      rintro ⟨h1, h2⟩
      have h3 := p.2.kappa_eq
      have h4 := h.kappa_eq
      rw [h1, h2] at h3
      omega
    · rw [map_add, cutRep_up, cutRep_down, Matrix.add_apply, Matrix.single_apply_same,
        Matrix.single_apply_of_ne _ _ _ _ _ fun h1 => hne (congrArg (· m) h1.1), zero_add]
      exact congrArg (fun n => dotAt Q ν (s.kappa m) ^ n * idem Q i) (hf (f := 0) i).symm

/-- A sum over all arrangements of matrices with one entry on the diagonal. -/
theorem sum_single (F : Cuts r ν → Seq ν → KLRAlgebra Q ν) :
    ∑ s : StendhalTriple lam ν, Matrix.single s.kappa s.kappa (F s.kappa s.seq) =
      Matrix.diagonal fun κ => ∑ i, F κ i := by
  classical
  ext1 κ κ'
  rw [Matrix.sum_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    refine (Finset.sum_of_injOn (fun i => (⟨i, κ⟩ : StendhalTriple lam ν))
      (fun i _ i' _ h => congrArg StendhalTriple.seq h)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun s _ hs => ?_) fun i _ => ?_).symm
    · refine Matrix.single_apply_of_ne _ _ _ _ _ fun h => hs ⟨s.seq, ?_, ?_⟩
      · exact Finset.mem_coe.2 (Finset.mem_univ _)
      · exact StendhalTriple.ext rfl h.1.symm
    · exact (Matrix.single_apply_same _ _ _).symm
  · exact Finset.sum_eq_zero fun s _ =>
      Matrix.single_apply_of_ne _ _ _ _ _ fun h' => h (h'.1.symm.trans h'.2)

/-- The matrix of the dots on a strand. -/
theorem cutRep_dotAt {b : ℕ} (hb : b < Multiset.card ν) :
    cutRep C Q lam m₀ (Stendhal.dotAt Q lam b) = Matrix.diagonal fun _ => dotAt Q ν b := by
  classical
  rw [Stendhal.dotAt, dif_pos hb, finsum_eq_sum_of_fintype, map_sum, dotAt_of_lt Q hb]
  exact (Finset.sum_congr rfl fun s _ => cutRep_dot C Q lam m₀ _ s).trans
    (sum_single Q fun _ i => dot Q _ i)

/-- The matrix of the crossings of two neighbours. -/
theorem cutRep_crossAt {b : ℕ} (hb : b < Multiset.card ν - 1) :
    cutRep C Q lam m₀ (Stendhal.crossAt Q lam b) =
      Matrix.diagonal fun κ : Cuts r ν => if ∀ m, (κ m : ℕ) ≠ b + 1 then tau Q ν b else 0 := by
  classical
  rw [Stendhal.crossAt, dif_pos hb, finsum_eq_sum_of_fintype, map_sum, tau_of_lt Q hb]
  refine (Finset.sum_congr rfl fun s _ => cutRep_cross C Q lam m₀ _ s.1 s.2).trans ?_
  rw [← Finset.sum_subtype (Finset.univ.filter fun s : StendhalTriple lam ν => s.Adjacent ⟨b, hb⟩)
    (fun s => by simp) fun s => Matrix.single s.kappa s.kappa (cross Q ⟨b, hb⟩ s.seq),
    Finset.sum_filter]
  refine .trans (Finset.sum_congr rfl fun s _ => ?_) ((sum_single (lam := lam) Q fun κ i =>
    if ∀ m, (κ m : ℕ) ≠ b + 1 then cross Q ⟨b, hb⟩ i else 0).trans
      (congrArg _ (funext fun κ => ?_)))
  · by_cases h : s.Adjacent ⟨b, hb⟩
    · rw [if_pos h]
      exact congrArg _ (if_pos h).symm
    · rw [if_neg h]
      exact (Matrix.single_zero _ _).symm.trans (congrArg _ (if_neg h).symm)
  · split_ifs
    · rfl
    · exact Finset.sum_const_zero

/-- The matrix of the crossings of a strand with several others. -/
theorem cutRep_crossAt_prod {p : ℕ} {L : List ℕ} (hL : ∀ i ∈ L, p + i < Multiset.card ν - 1) :
    cutRep C Q lam m₀ (L.map fun i => Stendhal.crossAt Q lam (p + i)).prod =
      Matrix.diagonal fun κ : Cuts r ν =>
        (L.map fun i => if ∀ m, (κ m : ℕ) ≠ p + i + 1 then tau Q ν (p + i) else 0).prod := by
  induction L with
  | nil => exact (map_one _).trans Matrix.diagonal_one.symm
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [map_mul, ih fun i hi => hL i (List.mem_cons_of_mem _ hi),
      cutRep_crossAt Q m₀ (hL i List.mem_cons_self), Matrix.diagonal_mul_diagonal]

end FurtherNotions.Webster
