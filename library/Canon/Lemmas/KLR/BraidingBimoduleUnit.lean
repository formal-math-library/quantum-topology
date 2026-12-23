/-
The bimodule of crossed red strands without black strands, after Webster, Knot invariants and
higher representation theory, §6.1.
-/
import Canon.KLR.BraidingFunctor
import Canon.Lemmas.GradedModule.RightTensorFree
import Canon.Lemmas.KLR.WStendhalExamples
import Mathlib.Tactic.FinCases

/-!
# Two red strands without black strands

Without black strands there is one diagram in which two red strands trace a given permutation,
and no relation involves it. So `B_w` is a line, and the tensor product with the line of the
crossing moves the degree of the ground field by the degree of the crossing.

## Main results

* `KLR.BraidingBimodule.bijective_op_smul`: each element of `B_w` is in one way a multiple of the
  class of the diagram.
* `KLR.BraidingBimodule.nonempty_tensor_free_iso`: the crossing takes the free module on a
  generator of degree `z` to the one on a generator of degree `z - ⟨λ, λ'⟩`.
-/

universe u v

open CategoryTheory MulOpposite RightGradedModuleCat

namespace KLR.BraidingBimodule

open WStendhalDiagram WStendhalExamples

variable {I : Type u} {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  (lam : Fin 2 → I → ℕ) (w : Equiv.Perm (Fin 2))

/-- Without black strands a generating diagram is the unit of `T̃` and changes no list of
pieces. -/
theorem rawGen_zero {μ : Fin 2 → I → ℕ} (g : StendhalAlgebra.Gen μ (0 : Multiset I)) :
    StendhalAlgebra.mk Q μ (FreeAlgebra.ι k g) = 1 ∧
      (rawGen g : Module.End k (Raw lam (0 : Multiset I) →₀ k)) = 1 := by
  rcases g with s | ⟨a, _⟩ | ⟨⟨a, _⟩, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · refine ⟨StendhalAlgebra.idem_eq_one_zero Q μ s, raw_ext fun x => ?_⟩
    have := StendhalTriple.subsingleton_zero (lam := lam)
    rw [rawGen, Finsupp.linearCombination_single, one_smul, if_pos (Subsingleton.elim _ _)]
    exact congrArg (Finsupp.single · 1) (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))
  · exact (KLRAlgebra.not_fin_zero a).elim
  · exact (KLRAlgebra.not_fin_zero_pred a).elim
  · exact (StendhalTriple.not_step_zero h).elim
  · exact (StendhalTriple.not_step_zero h).elim

/-- Without black strands the local relations between diagrams of two red strands are empty. -/
theorem localRelationSpan_zero_eq_bot : localRelationSpan Q lam w (0 : Multiset I) = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro y (⟨u, t, x, p, q, h, rfl⟩ | ⟨u, D, p, q, s, t, h, rfl⟩)
  · let μ := lam ∘ ⇑(redPerm u)
    have hw : (rawWord : FreeAlgebra k (StendhalAlgebra.Gen μ (0 : Multiset I)) →ₐ[k]
        Module.End k (Raw lam (0 : Multiset I) →₀ k)) =
        (Algebra.ofId k _).comp ((StendhalAlgebra.toBase Q μ).comp (StendhalAlgebra.mk Q μ)) := by
      refine FreeAlgebra.hom_ext (funext fun g => ?_)
      obtain ⟨h1, h2⟩ := rawGen_zero Q lam g
      simp only [Function.comp_apply, AlgHom.comp_apply, h1, map_one]
      exact (FreeAlgebra.lift_ι_apply _ _).trans h2
    have e : (rawWord p : Module.End k (Raw lam (0 : Multiset I) →₀ k)) = rawWord q := by
      rw [hw]
      exact congrArg (fun a => algebraMap k _ (StendhalAlgebra.toBase Q μ a))
        (RingQuot.mkAlgHom_rel k h)
    rw [LinearMap.sub_apply, e]
    exact (congrArg _ (congrArg _ (sub_self _))).trans (by rw [map_zero, map_zero])
  · rcases h with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
      ⟨m, m', _, hm, _⟩
    iterate 3 exact (StendhalTriple.not_step_zero h).elim
    exact (KLRAlgebra.lo_ne_hi m (hm ▸ Subsingleton.elim (α := Fin 1) m m' ▸ rfl)).elim

/-- Without black strands the class of a diagram of two red strands is not zero in `B_w`. -/
theorem mk_of_ne_zero (x : WStendhalModule.Index lam w (0 : Multiset I)) :
    mk Q lam w 0 (LocalWQuotient.mk (WStendhalModule.of x)) ≠ 0 := by
  intro h
  obtain ⟨v, hv, e⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
  have hv0 : v = 0 := by
    refine (Submodule.mem_bot k).1 ((Submodule.span_eq_bot.2 ?_).le hv)
    rintro _ ⟨s, t, D, hD | ⟨p, _, hp⟩, rfl⟩
    · exact absurd hD (StendhalTriple.not_isViolated_zero s)
    · exact absurd hp (StendhalTriple.not_isViolated_zero _)
  subst hv0
  have h2 := (Submodule.Quotient.mk_eq_zero _).1 (e.symm.trans (map_zero _))
  rw [localRelationSpan_zero_eq_bot, Submodule.mem_bot] at h2
  exact Finsupp.single_ne_zero.2 one_ne_zero h2

/-- Without black strands a stack of two red strands is a power of their crossing. -/
theorem eq_replicate_redCross : ∀ {D : List (Piece lam (0 : Multiset I))} {s t}, IsStack D s t →
    D = List.replicate (D.map Piece.redCount).sum (redCross (0 : Fin 1) (bare lam))
  | [], _, _, _ => rfl
  | p :: D, _, _, h => by
    have hp : p = redCross (0 : Fin 1) (bare lam) := by
      rcases p with (⟨a, _⟩ | ⟨a, _⟩ | ⟨m, r, r'⟩ | ⟨m, r, r'⟩) | ⟨m, r⟩
      · exact (KLRAlgebra.not_fin_zero a).elim
      · exact (KLRAlgebra.not_fin_zero_pred a).elim
      · exact (StendhalTriple.not_step_zero h.1).elim
      · exact (StendhalTriple.not_step_zero h.1).elim
      · have := StendhalTriple.subsingleton_zero (lam := lam)
        exact congrArg Sum.inr
          (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (Subsingleton.elim _ _))
    rw [List.map_cons, List.sum_cons, hp, show (redCross (0 : Fin 1) (bare lam)).redCount = 1 from
      rfl, Nat.add_comm, List.replicate_succ, ← eq_replicate_redCross h.2.2]

/-- Without black strands there is at most one diagram in which two red strands trace `w`. -/
theorem subsingleton_index : Subsingleton (WStendhalModule.Index lam w (0 : Multiset I)) := by
  have := StendhalTriple.subsingleton_zero (lam := lam)
  have := StendhalTriple.subsingleton_zero (lam := lam ∘ ⇑w⁻¹)
  refine ⟨fun ⟨s, t, d⟩ ⟨s', t', d'⟩ => ?_⟩
  obtain rfl := Subsingleton.elim s s'
  obtain rfl := Subsingleton.elim t t'
  induction d using Quot.ind with
  | mk D =>
    induction d' using Quot.ind with
    | mk D' =>
      have : D = D' := Subtype.ext ((eq_replicate_redCross lam D.2.1).trans
        ((congrArg (List.replicate · _) (D.2.2.2.trans D'.2.2.2.symm)).trans
          (eq_replicate_redCross lam D'.2.1).symm))
      rw [this]

/-- Without black strands every element of `B_w` is in one way a multiple, from the right, of the
class of the diagram of the two red strands. -/
theorem bijective_op_smul (x : WStendhalModule.Index lam w (0 : Multiset I)) :
    Function.Bijective fun b : TensorProductAlgebra Q (lam ∘ ⇑w⁻¹) (0 : Multiset I) =>
      op b • mk Q lam w 0 (LocalWQuotient.mk (WStendhalModule.of x)) := by
  have := subsingleton_index lam w
  refine (Function.Bijective.of_comp_iff _
    (TensorProductAlgebra.algebraMap_zero_bijective Q (lam ∘ ⇑w⁻¹))).1 ?_
  have h : ∀ r : k, op (algebraMap k (TensorProductAlgebra Q (lam ∘ ⇑w⁻¹) (0 : Multiset I)) r) •
      mk Q lam w 0 (LocalWQuotient.mk (WStendhalModule.of x)) =
      r • mk Q lam w 0 (LocalWQuotient.mk (WStendhalModule.of x)) := fun r => by
    rw [Algebra.algebraMap_eq_smul_one, smul_bottom_smul]
    exact congrArg (r • ·) (one_smul _ _)
  refine ⟨fun r r' e => ?_, fun y => ?_⟩
  · refine smul_left_injective k (mk_of_ne_zero Q lam w x) ?_
    exact (h r).symm.trans (e.trans (h r'))
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    suffices ∃ r : k, r • mk Q lam w 0 (LocalWQuotient.mk (WStendhalModule.of x)) =
      mk Q lam w 0 (LocalWQuotient.mk v) from this.imp fun r hr => (h r).trans hr
    induction v using WStendhalModule.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb =>
      obtain ⟨r, hr⟩ := ha
      obtain ⟨s, hs⟩ := hb
      exact ⟨r + s, by rw [add_smul, hr, hs, map_add, map_add]⟩
    | smul y c => exact ⟨c, by rw [Subsingleton.elim y x, map_smul, map_smul]⟩

section Crossing

variable {C : QuantumGroup.CartanDatum I} [Fintype I] {E : Type*} [AddCommGroup E] [Module ℂ E]
  {Rz : QuantumGroup.Realization C E} (B : Rz.InvariantForm)
  [Fact (KLRAlgebra.IsHomogeneous C.pairing Q)]

/-- Without black strands the tensor product with the bimodule of the crossing of two red strands
labelled `λ` and `λ'` moves the degree of a free module on one generator by `-⟨λ, λ'⟩`. -/
theorem nonempty_tensor_free_iso (μ : RedWeights Rz lam) (z : ℂ) :
    Nonempty ((gradedBimodule B Q lam μ Fin.revPerm 0).tensor.obj
        (free (X := PUnit) fun _ => z) ≅
      free (X := PUnit) fun _ => z - B.form (μ.1 0) (μ.1 1)) := by
  let x : WStendhalModule.Index lam Fin.revPerm (0 : Multiset I) :=
    ⟨(bare lam).relabel _, bare lam, WStendhalDiagram.mk [redCross (0 : Fin 1) (bare lam)]
      ⟨rfl, rfl, rfl⟩ ⟨Equiv.ext fun x => by fin_cases x <;> rfl, by rfl⟩⟩
  have hx : mk Q lam Fin.revPerm 0 (LocalWQuotient.mk (WStendhalModule.of x)) ∈
      (gradedBimodule B Q lam μ Fin.revPerm 0).deg (-B.form (μ.1 0) (μ.1 1)) :=
    (Submodule.subset_span ⟨x, add_zero _, rfl⟩ :
      _ ∈ degreePiece Q lam _ 0 (fun x => WStendhalDiagram.degree B μ x.2.2) _)
  simpa only [sub_eq_add_neg] using
    GradedBimodule.nonempty_tensor_free_iso _ hx (bijective_op_smul Q lam Fin.revPerm x) z

end Crossing

end KLR.BraidingBimodule
