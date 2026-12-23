import Canon.Published.ToricCode.HomologicalDecoding
import Canon.ToricCode.RandomBond.Proofs.OptimalDecoding

/-!
# Homological decoding of the toric code, in two forms

The failure of a decoder of the toric code and the probability of a homology class of errors are
written in the library for chains of edges of the combinatorial map `squareTorus L`, and for chains
of edges in other coordinates. The bijection `ToricCode.nestEquiv` between the two kinds of chains
carries one to the other. The second kind of class probability runs over sets of faces in place of
chains, and so counts every chain twice, and it is not divided by the probability of the boundary.

## Main results

* `Published.Links.ToricCode.fails_iff`: the failure of a decoder on a chain.
* `Published.Links.ToricCode.classWeight_eq`: the probability of a homology class.
-/

open Finset CombinatorialMapB TorusChain ToricCode

namespace Published.Links.ToricCode

variable {L : ℕ} [NeZero L]

/-- **Failure of a decoder.** A decoder fails on a chain in the sense of `TorusChain.Fails` exactly
when recovery fails in the sense of `Published.ToricCode.RecoveryFails`, for every decoder and every
chain, the chains being translated by the bijection `ToricCode.nestEquiv`. -/
theorem fails_iff (D : (ZMod L × ZMod L → ZMod 2) → EdgeChain L) (e : EdgeChain L) :
    Fails (fun d => nestEquiv L (D d)) (nestEquiv L e) ↔
      Published.ToricCode.RecoveryFails L D e := by
  have h : EdgeTrail.boundary src tgt (nestEquiv L e) = (squareTorus L).boundary e :=
    funext fun v => (squareTorus_boundary_apply e v).symm
  rw [Published.ToricCode.RecoveryFails, Fails, mem_boundaries_iff, nestEquiv_add, h]

/-- Two sets of faces have the same boundary exactly when they are equal or complementary. -/
theorem faceBoundary_eq_iff (x y : Site L → ZMod 2) :
    faceBoundary x = faceBoundary y ↔ x = y ∨ x = y + 1 := by
  constructor
  · intro h
    have h0 : ∀ e, faceBoundary (x + y) e = 0 := fun e => by
      rw [faceBoundary_add, h, Pi.add_apply, CharTwo.add_self_eq_zero]
    have h1 : ∀ i j, (x + y) (i, j + 1) = (x + y) (i, j) := fun i j => by
      simpa [faceBoundary, CharTwo.add_eq_zero] using h0 ((i, j + 1), 0)
    have h2 : ∀ i j, (x + y) (i + 1, j) = (x + y) (i, j) := fun i j => by
      simpa [faceBoundary, CharTwo.add_eq_zero] using h0 ((i + 1, j), 1)
    have h3 : ∀ v, (x + y) v = (x + y) 0 := fun v =>
      (eq_zero_of_add_one (fun j => (x + y) (v.1, j)) (h1 v.1) v.2).trans
        (eq_zero_of_add_one (fun i => (x + y) (i, 0)) (fun i => h2 i 0) v.1)
    have h4 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    refine (h4 ((x + y) 0)).imp (fun ha => funext fun v => ?_) fun ha => funext fun v => ?_
    · exact CharTwo.add_eq_zero.1 ((h3 v).trans ha)
    · exact (by decide : ∀ a b : ZMod 2, a + b = 1 → a = b + 1) _ _ ((h3 v).trans ha)
  · rintro (rfl | rfl)
    · rfl
    · rw [faceBoundary_add, add_eq_left]
      exact funext fun e => CharTwo.add_self_eq_zero _

/-- The number `TorusChain.classWeight` is twice the weight of the homology class, for every chain
and every real parameter: it is a sum over the sets of faces, and two complementary sets of faces
have the same boundary. -/
theorem classWeight_eq_two_mul (p : ℝ) (c : EdgeChain L) :
    TorusChain.classWeight p (nestEquiv L c) =
      2 * _root_.ToricCode.classWeight L p (squareTorus L).boundaries c := by
  classical
  have hcard : ∀ y : Site L → ZMod 2, #{x | faceBoundary x = faceBoundary y} = 2 := fun y => by
    have h : ({x | faceBoundary x = faceBoundary y} : Finset (Site L → ZMod 2)) = {y, y + 1} := by
      ext x
      simp [faceBoundary_eq_iff]
    rw [h, card_pair]
    intro h0
    simpa using congrFun h0 0
  rw [TorusChain.classWeight, sum_comp (fun z => chainProb p (nestEquiv L c + z)) faceBoundary,
    _root_.ToricCode.classWeight, mul_sum]
  have hadd : ∀ y : EdgeChain L, y + c + c = y := fun y => funext fun e =>
    CharTwo.add_cancel_right (y e) (c e)
  refine (sum_nbij' (fun e => nestEquiv L (e + c)) (fun z => (nestEquiv L).symm z + c)
    (fun e he => ?_) (fun z hz => ?_) (fun e _ => ?_) (fun z _ => ?_) fun e he => ?_).symm
  · simpa [mem_boundaries_iff] using he
  · simpa [mem_boundaries_iff, hadd] using hz
  · rw [Equiv.symm_apply_apply, hadd]
  · rw [hadd, Equiv.apply_symm_apply]
  · obtain ⟨y, hy⟩ := (mem_boundaries_iff _).1 (mem_filter.1 he).2
    rw [← hy, hcard, hy, ← nestEquiv_add, add_comm c, hadd, chainProb_nestEquiv, nsmul_eq_mul,
      Nat.cast_ofNat]

/-- **Probability of a homology class.** The number `TorusChain.classWeight` is twice the
probability `Published.ToricCode.classProbability` of the homology class, given the boundary of the
chain, times the probability of that boundary, for every chain and every error probability, the
chains being translated by the bijection `ToricCode.nestEquiv`. The first number is a sum over sets
of faces, which counts every chain twice, and is not divided by the probability of the boundary. -/
theorem classWeight_eq {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (c : EdgeChain L) :
    TorusChain.classWeight p (nestEquiv L c) =
      2 * (∑ e with (squareTorus L).boundary e = (squareTorus L).boundary c, bernoulliWeight p e) *
        Published.ToricCode.classProbability L p c := by
  rw [classWeight_eq_two_mul, Published.ToricCode.classProbability, mul_assoc]
  by_cases h : ∑ e with (squareTorus L).boundary e = (squareTorus L).boundary c,
      bernoulliWeight p e = 0
  · -- a boundary of probability zero has classes of probability zero
    rw [h, zero_mul, mul_zero, _root_.ToricCode.classWeight, sum_eq_zero, mul_zero]
    intro e he
    have h0 := boundary_eq_zero_of_mem (L := L) (b := e + c) (by simpa using he)
    rw [map_add, ← ZModModule.sub_eq_add, sub_eq_zero] at h0
    exact (sum_eq_zero_iff_of_nonneg fun e _ => bernoulliWeight_nonneg h₀ h₁ e).1 h e
      (mem_filter.2 ⟨mem_univ e, h0⟩)
  · rw [mul_div_cancel₀ _ h]

end Published.Links.ToricCode
