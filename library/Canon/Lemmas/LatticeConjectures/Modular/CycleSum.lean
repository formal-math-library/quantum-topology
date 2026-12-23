/-
The sum over states along closed chains of change-of-basis matrices.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators

/-!
# A telescoping product round cycles

Points run in cycles, one for each curve. Each point has states and a change of basis into the
states of its curve, and from one point to the next the states are compared in the latter. Then
the sum over all states of the product of these comparisons is the product over the curves of
their numbers of states: the trace of an identity for each curve.

## Main results

* `LatticeConjectures.Modular.sum_prod_telescope`
-/

namespace LatticeConjectures.Modular

open scoped ComplexConjugate

variable {ι P : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- Families that are constant along the cycles are families on the curves. -/
theorem card_constant_along (π : Equiv.Perm ι) (c : ι → P) (hc : ∀ i, c (π i) = c i)
    (a : P → ι) (ha : ∀ p, c (a p) = p) (horb : ∀ i, ∃ n : ℕ, π^[n] (a (c i)) = i)
    {R : P → Type*} :
    Nat.card {r : ∀ i, R (c i) // ∀ i, (⟨c (π i), r (π i)⟩ : Sigma R) = ⟨c i, r i⟩} =
      Nat.card (∀ p, R p) := by
  refine (Nat.card_congr (Equiv.ofBijective
    (fun f : ∀ p, R p => (⟨fun i => f (c i),
        fun i => congrArg (fun p => (⟨p, f p⟩ : Sigma R)) (hc i)⟩ :
      {r : ∀ i, R (c i) // ∀ i, (⟨c (π i), r (π i)⟩ : Sigma R) = ⟨c i, r i⟩})) ⟨?_, ?_⟩)).symm
  · intro f f' h
    funext p
    have := congrFun (congrArg Subtype.val h) (a p)
    dsimp only at this
    rw [ha p] at this
    exact this
  · rintro ⟨r, hr⟩
    refine ⟨fun p => ha p ▸ r (a p), Subtype.ext (funext fun i => ?_)⟩
    obtain ⟨n, hn⟩ := horb i
    have hit : ∀ n : ℕ, ∀ j, (⟨c (π^[n] j), r (π^[n] j)⟩ : Sigma R) = ⟨c j, r j⟩ := by
      intro n
      induction n with
      | zero => intro j; rfl
      | succ n ih => intro j; rw [Function.iterate_succ_apply']; exact (hr _).trans (ih j)
    have h := hit n (a (c i))
    rw [hn] at h
    have hcast : ∀ {q q' : P} (e : q = q') (x : R q), (⟨q', e ▸ x⟩ : Sigma R) = ⟨q, x⟩ := by
      intro q q' e x
      subst e
      rfl
    exact eq_of_heq (Sigma.mk.inj ((hcast (ha (c i)) _).trans h.symm)).2

variable [Fintype P] {A : ι → Type*} [∀ i, Fintype (A i)] {R : P → Type*} [∀ p, Fintype (R p)]
  [∀ p, DecidableEq (R p)]

/-- **The telescoping sum.** Changes of basis `G i` from the states at the points into the states
of their curves, orthonormal there, compared from each point to the next: summed over all states
the product is the product of the numbers of states of the curves. -/
theorem sum_prod_telescope (π : Equiv.Perm ι) (c : ι → P) (hc : ∀ i, c (π i) = c i)
    (a : P → ι) (ha : ∀ p, c (a p) = p) (horb : ∀ i, ∃ n : ℕ, π^[n] (a (c i)) = i)
    (G : ∀ i p, A i → R p → ℂ)
    (hG : ∀ i (r r' : R (c i)),
      ∑ k, G i (c i) k r * conj (G i (c i) k r') = if r = r' then 1 else 0) :
    ∑ K : ∀ i, A i, ∏ i, ∑ r : R (c i), G i (c i) (K i) r * conj (G (π i) (c i) (K (π i)) r) =
      ∏ p, (Fintype.card (R p) : ℂ) := by
  classical
  let S : (∀ i, R (c i)) → ι → Sigma R := fun r i => ⟨c i, r i⟩
  let H : ∀ i, A i → Sigma R → ℂ := fun i k s => G i s.1 k s.2
  have hH : ∀ i (s s' : Sigma R), s.1 = c i → s'.1 = c i →
      ∑ k, H i k s * conj (H i k s') = if s = s' then 1 else 0 := by
    rintro i ⟨p, r⟩ ⟨p', r'⟩ h h'
    dsimp only at h h'
    subst h h'
    rw [show (∑ k, H i k ⟨c i, r⟩ * conj (H i k ⟨c i, r'⟩)) = _ from hG i r r']
    simp
  calc _ = ∑ r : ∀ i, R (c i), ∏ i, ∑ k, H i k (S r i) * conj (H i k (S r (π.symm i))) := by
        simp only [Fintype.prod_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun K _ => ?_
        simp only [Finset.prod_mul_distrib]
        congr 1
        refine Eq.trans (Finset.prod_congr rfl fun i _ => ?_)
          (Equiv.prod_comp π fun i => conj (H i (K i) (S r (π.symm i))))
        simp [H, S]
    _ = ∑ r : ∀ i, R (c i), if ∀ i, S r (π i) = S r i then (1 : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Equiv.prod_comp π]
        have hterm : ∀ i, ∑ k, H (π i) k (S r (π i)) *
            conj (H (π i) k (S r (π.symm (π i)))) = if S r (π i) = S r i then 1 else 0 :=
                fun i => by
          rw [π.symm_apply_apply]
          exact hH (π i) _ _ rfl (hc i).symm
        simp only [hterm, Fintype.prod_boole]
    _ = _ := by
        rw [Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
          show Nat.card {r // ∀ i, S r (π i) = S r i} = Nat.card (∀ p, R p) from
            card_constant_along π c hc a ha horb, Nat.card_eq_fintype_card, Fintype.card_pi,
          Nat.cast_prod]

end LatticeConjectures.Modular
