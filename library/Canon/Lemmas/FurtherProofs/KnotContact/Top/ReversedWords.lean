/-
Reversed braid words and Ng's algebra.
-/
import Canon.Lemmas.Burau.Transposed
import Canon.Lemmas.NgDGA.Invariance

/-!
# Reversed braid words

Reading a word backwards, without inverting its letters, is an anti-automorphism of the braid group
that respects Markov moves.  So words that close to one knot have reversed words with stably
equivalent algebras.

## Main results

* `Braid.markovEquiv_reverse`: reversal respects Markov equivalence.
* `KnotContact.stableEquiv_differentialGen_reverse`: the algebras of reversed words.
-/

open scoped Manifold

namespace Braid

namespace BraidGroup

theorem reverse_mk {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    (reverse n (mk n (FreeGroup.mk w))).unop = mk n (FreeGroup.mk w.reverse) := by
  rw [reverse, lift_mk, mk_eq_lift, FreeGroup.lift_mk, FreeGroup.lift_mk,
    MulOpposite.unop_list_prod, List.map_map, List.map_reverse]
  congr 2
  refine List.map_congr_left fun x _ => ?_
  rcases x with ⟨i, _ | _⟩ <;> simp

theorem reverse_inclSucc {n : ℕ} (β : BraidGroup n) :
    reverse (n + 1) (inclSucc n β) = MulOpposite.op (inclSucc n (reverse n β).unop) := by
  have h : (reverse (n + 1)).comp (inclSucc n) =
      ((inclSucc n).op : (BraidGroup n)ᵐᵒᵖ →* (BraidGroup (n + 1))ᵐᵒᵖ).comp (reverse n) := by
    ext i
    simp [inclSucc]
  exact DFunLike.congr_fun h β

theorem toPerm_reverse {n : ℕ} (β : BraidGroup n) :
    toPerm n (reverse n β).unop = (toPerm n β)⁻¹ := by
  have h : ((toPerm n).op : (BraidGroup n)ᵐᵒᵖ →* (Equiv.Perm (Fin n))ᵐᵒᵖ).comp (reverse n) =
      (MulEquiv.inv' (Equiv.Perm (Fin n))).toMonoidHom.comp (toPerm n) := by
    ext i : 1
    simp [toPerm, adjSwap]
  exact congrArg MulOpposite.unop (DFunLike.congr_fun h β)

end BraidGroup

open BraidGroup

/-- Reversal respects Markov equivalence. -/
theorem markovEquiv_reverse {x y : Σ n, BraidGroup n} (h : MarkovEquiv x y) :
    MarkovEquiv ⟨x.1, (reverse x.1 x.2).unop⟩ ⟨y.1, (reverse y.1 y.2).unop⟩ := by
  have stab : ∀ x y : Σ n, BraidGroup n, IsStabilisation x y →
      MarkovEquiv ⟨x.1, (reverse x.1 x.2).unop⟩ ⟨y.1, (reverse y.1 y.2).unop⟩ := by
    rintro ⟨n, γ⟩ y ⟨i, hi, rfl | rfl⟩
    · refine Relation.EqvGen.trans _ ⟨n + 1, inclSucc n (reverse n γ).unop * σ (n := n + 1) i⟩ _
        (.rel _ _ (Or.inr (Or.inl ⟨i, hi, Or.inl rfl⟩)))
        (.rel _ _ (Or.inl ⟨(σ (n := n + 1) i)⁻¹, ?_⟩))
      simp [reverse_inclSucc, mul_assoc]
    · refine Relation.EqvGen.trans _
        ⟨n + 1, inclSucc n (reverse n γ).unop * (σ (n := n + 1) i)⁻¹⟩ _
        (.rel _ _ (Or.inr (Or.inl ⟨i, hi, Or.inr rfl⟩)))
        (.rel _ _ (Or.inl ⟨σ (n := n + 1) i, ?_⟩))
      simp [reverse_inclSucc, mul_assoc]
  induction h with
  | rel x y h =>
    rcases h with ⟨α, rfl⟩ | h | h
    · refine .rel _ _ (Or.inl ⟨(reverse x.1 α).unop⁻¹, ?_⟩)
      simp [mul_assoc]
    · exact stab x y h
    · exact (stab y x h).symm
  | refl x => exact .refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

end Braid

namespace KnotContact

variable {R : Type*} [CommRing R]

/-- Words that close to equivalent knots have reversed words with stably equivalent algebras. -/
theorem stableEquiv_differentialGen_reverse (lam μ U V : Rˣ) {n n' : ℕ}
    (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (n' - 1) × Bool))
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K)
    (hK' : Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) K')
    (h : K.Equivalent K') :
    NgDGA.StableEquiv Generator.degree (differentialGen n lam μ U V w.reverse)
      Generator.degree (differentialGen n' lam μ U V w'.reverse) := by
  have hM := Braid.markovEquiv_reverse (Braid.markovEquiv_of_equivalent_closures
    (one_le_of_isClosure hK) (one_le_of_isClosure hK') hK hK' h)
  have hc := Braid.IsClosure.sameCycle_toPerm hK
  have h1 := (NgDGA.stableEquiv_knotGen_of_markovEquiv (x := (1 : Rˣ)) (y := -(V * μ)) (x' := U)
    (y' := -μ) (C := longitudeUnit lam μ U V) (longitudeUnit_pos lam μ U V)
    (longitudeUnit_neg lam μ U V) hM).2 fun i j => by
      rw [Braid.BraidGroup.toPerm_reverse, Equiv.Perm.sameCycle_inv]
      exact hc i j
  rw [Braid.BraidGroup.reverse_mk, Braid.BraidGroup.reverse_mk] at h1
  exact ((chainEquiv_differentialGen n lam μ U V w.reverse).symm.stableEquiv.trans h1).trans
    (chainEquiv_differentialGen n' lam μ U V w'.reverse).stableEquiv

end KnotContact
