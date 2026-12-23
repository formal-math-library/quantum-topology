import Canon.Lemmas.GarsideBaxter.Artin.Euler
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.OrderOfElement

/-!
# The order of the positive roots of a finite Coxeter group

For a Coxeter element `c = s₁ ⋯ s_n` without fixed vector of a finite Coxeter group every positive
root is `c^k β_i` for a least exit time `k` and a projective root `β_i`. The lexicographic order
of the pairs `(k, i)` makes the Euler form nonpositive on ordered pairs and nonnegative on the
reversed ones.

* `GarsideBaxter.exists_coxeter_inv_pow_nonpos`: every positive root leaves the positive cone.
* `GarsideBaxter.rootKey`: the pair `(k, i)`.
* `GarsideBaxter.eulerForm_sign_of_rootKey_lt`: the signs of the Euler form.
* `GarsideBaxter.rootKey_injOn`: the order is total on the positive roots.
-/

namespace GarsideBaxter

variable {B : Type*} (M : CoxeterMatrix B) [Fintype B] [DecidableEq B] (l : List B)

/-- The number of steps of the inverse Coxeter element before a root turns negative. -/
noncomputable def exitTime (α : B → ℝ) : ℕ :=
  sInf {k | M.titsRepresentation ((M.toCoxeterSystem.wordProd l)⁻¹ ^ (k + 1)) α ≤ 0}

/-- The pair of the exit time of a root and the position of its last projective root. -/
noncomputable def rootKey (α : B → ℝ) : ℕ ×ₗ ℕ :=
  toLex (exitTime M l α, sInf {i | ∃ s, l.idxOf s = i ∧
    M.titsRepresentation ((M.toCoxeterSystem.wordProd l)⁻¹ ^ exitTime M l α) α =
      projectiveRoot M l s})

variable {M l}

/-- With a finite group and a Coxeter element without fixed vector, every positive root turns
negative under some power of the inverse Coxeter element. -/
theorem exists_coxeter_inv_pow_nonpos [Finite M.Group]
    (hfix : ∀ x, M.titsRepresentation (M.toCoxeterSystem.wordProd l) x = x → x = 0)
    {α : B → ℝ} (h : IsRoot M α) (hp : 0 ≤ α) :
    ∃ k, M.titsRepresentation ((M.toCoxeterSystem.wordProd l)⁻¹ ^ (k + 1)) α ≤ 0 := by
  by_contra hneg
  push Not at hneg
  set c := M.toCoxeterSystem.wordProd l
  set d := c⁻¹ with hd
  set f : ℕ → B → ℝ := fun k ↦ M.titsRepresentation (d ^ k) α
  have hpos : ∀ k, 0 ≤ f k := fun k ↦ by
    cases k with
    | zero => simpa [f] using hp
    | succ k => exact (h.apply _).nonneg_or_nonpos.resolve_right (hneg k)
  set n := orderOf d
  have hn : 0 < n := orderOf_pos _
  have hper : f n = f 0 := by simp only [f, n, pow_orderOf_eq_one, pow_zero]
  have hstep : M.titsRepresentation d (∑ k ∈ Finset.range n, f k) =
      ∑ k ∈ Finset.range n, f k := by
    rw [map_sum]
    have h1 : ∀ k, M.titsRepresentation d (f k) = f (k + 1) := fun k ↦ by
      simp [f, pow_succ']
    simp only [h1]
    have := Finset.sum_range_succ' f n
    rw [Finset.sum_range_succ, hper] at this
    exact (add_right_cancel this).symm
  have h0 := hfix _ <| show M.titsRepresentation c (∑ k ∈ Finset.range n, f k) = _ from
    (congrArg (M.titsRepresentation c) hstep).symm.trans (by
      rw [hd, Representation.self_inv_apply])
  have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hpos k).1 h0 0 (Finset.mem_range.2 hn)
  exact h.ne_zero (by simpa [f] using this)

variable (hl : l.Nodup) (hmem : ∀ b, b ∈ l)
include hl hmem

/-- A projective root vanishes at the later letters. -/
theorem projectiveRoot_apply_of_lt {s t : B} (h : l.idxOf s < l.idxOf t) :
    projectiveRoot M l s t = 0 := by
  have := (eulerForm_wordProd_segment M hl hmem (Pi.single s 1)
    (List.idxOf_lt_length_iff.2 (hmem s)).le (Nat.zero_le _) t).1 (Or.inr h.le)
  rw [List.drop_zero] at this
  rw [projectiveRoot, this, Pi.single_eq_of_ne]
  rintro rfl
  exact lt_irrefl _ h

variable [Finite M.Group]
  (hfix : ∀ x, M.titsRepresentation (M.toCoxeterSystem.wordProd l) x = x → x = 0)
include hfix

omit hmem in
/-- At its exit time a positive root is a projective root, and it is positive until then. -/
theorem rootKey_spec {α : B → ℝ} (h : IsRoot M α) (hp : 0 ≤ α) :
    (∀ j ≤ exitTime M l α,
        0 ≤ M.titsRepresentation ((M.toCoxeterSystem.wordProd l)⁻¹ ^ j) α) ∧
      ∃ s, (ofLex (rootKey M l α)).2 = l.idxOf s ∧
        M.titsRepresentation ((M.toCoxeterSystem.wordProd l)⁻¹ ^ exitTime M l α) α =
          projectiveRoot M l s := by
  set c := M.toCoxeterSystem.wordProd l
  have hpos : ∀ j ≤ exitTime M l α, 0 ≤ M.titsRepresentation (c⁻¹ ^ j) α := by
    intro j hj
    cases j with
    | zero => simpa using hp
    | succ j =>
      refine (h.apply _).nonneg_or_nonpos.resolve_right ?_
      exact Nat.notMem_of_lt_sInf (s := {k | M.titsRepresentation (c⁻¹ ^ (k + 1)) α ≤ 0}) hj
  obtain ⟨s, hs⟩ := exists_eq_projectiveRoot M hl (h.apply _) (hpos _ le_rfl)
    (show M.titsRepresentation c⁻¹ _ ≤ 0 by
      rw [← Module.End.mul_apply, ← map_mul, ← pow_succ']
      exact Nat.sInf_mem (exists_coxeter_inv_pow_nonpos hfix h hp))
  obtain ⟨t, hti, ht⟩ := Nat.sInf_mem (s := {i | ∃ t, l.idxOf t = i ∧
    M.titsRepresentation (c⁻¹ ^ exitTime M l α) α = projectiveRoot M l t}) ⟨_, s, rfl, hs⟩
  exact ⟨hpos, t, hti.symm, ht⟩

/-- The Euler form is nonpositive on a pair of positive roots in this order and nonnegative on
the reversed pair. -/
theorem eulerForm_sign_of_rootKey_lt {α β : B → ℝ} (hα : IsRoot M α) (hαp : 0 ≤ α)
    (hβ : IsRoot M β) (hβp : 0 ≤ β) (h : rootKey M l α < rootKey M l β) :
    eulerForm M l α β ≤ 0 ∧ 0 ≤ eulerForm M l β α := by
  set c := M.toCoxeterSystem.wordProd l
  set k := exitTime M l α with hk
  obtain ⟨-, s, hs, hsα⟩ := rootKey_spec hl hfix hα hαp
  obtain ⟨hβpos, t, ht, htβ⟩ := rootKey_spec hl hfix hβ hβp
  have hinv : ∀ x y, eulerForm M l (M.titsRepresentation (c⁻¹ ^ k) x)
      (M.titsRepresentation (c⁻¹ ^ k) y) = eulerForm M l x y := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro x y
      rw [← eulerForm_coxeter M hl hmem, pow_succ', map_mul, Module.End.mul_apply,
        Module.End.mul_apply, Representation.self_inv_apply, Representation.self_inv_apply]
      exact ih x y
  rw [← hinv α β, ← hinv β α, hk, hsα, eulerForm_projectiveRoot M hl hmem]
  rcases Prod.Lex.lt_iff.1 h with hlt | ⟨heq, hlt⟩
  · have hlt : exitTime M l α < exitTime M l β := hlt
    refine ⟨?_, hβpos _ hlt.le s⟩
    have hy := hβpos _ hlt s
    rw [← M.titsRepresentation.self_inv_apply c (M.titsRepresentation (c⁻¹ ^ exitTime M l α) β),
      eulerForm_coxeter_right M hl hmem, eulerForm_projectiveRoot M hl hmem,
      ← Module.End.mul_apply, ← map_mul, ← pow_succ']
    simpa using hy
  · have heq : exitTime M l α = exitTime M l β := heq
    change (ofLex (rootKey M l α)).2 < (ofLex (rootKey M l β)).2 at hlt
    rw [hs, ht] at hlt
    rw [heq, htβ, eulerForm_projectiveRoot M hl hmem, projectiveRoot_apply_of_lt hl hmem hlt]
    exact ⟨le_rfl, projectiveRoot_nonneg M hl hmem t s⟩

/-- Distinct positive roots have distinct keys. -/
theorem rootKey_injOn : Set.InjOn (rootKey M l) {α | IsRoot M α ∧ 0 ≤ α} := by
  rintro α ⟨hα, hαp⟩ β ⟨hβ, hβp⟩ h
  obtain ⟨-, s, hs, hsα⟩ := rootKey_spec hl hfix hα hαp
  obtain ⟨-, t, ht, htβ⟩ := rootKey_spec hl hfix hβ hβp
  have hk : exitTime M l α = exitTime M l β := congrArg (fun p ↦ (ofLex p).1) h
  rw [h, ht, List.idxOf_inj (hmem t)] at hs
  have := congrArg (M.titsRepresentation
    ((M.toCoxeterSystem.wordProd l)⁻¹ ^ exitTime M l α)⁻¹) (hsα.trans (hs ▸ htβ).symm)
  rwa [← hk, Representation.inv_self_apply, Representation.inv_self_apply] at this

end GarsideBaxter
