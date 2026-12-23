/-
Tensor products of subquotients that are direct summands.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientTensor
import Canon.Lemmas.FurtherNotions.Subquotient.Sections

/-!
# Tensor products of subquotients that are direct summands

Let the sections of two subquotients be direct summands of the free modules.  On every open the
products of sections then make the sections of all weights of the product the tensor product, over
the functions, of those of the two.

## Main results

* `FurtherNotions.SplitSubquotient.bijective_lift_tensorPairing`
-/

open TensorProduct

noncomputable section

namespace FurtherNotions.SplitSubquotient

open AlgebraicGeometry AlgebraicGeometry.GradedRingDiagram Subquotient

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} {ι κ : Type} (S : X.Subquotient ι)
  (T : X.Subquotient κ)

/-- **The sections of the tensor product** of two direct summands modulo submodules are the tensor
product of the sections. -/
theorem bijective_lift_tensorPairing [Fintype ι] [Fintype κ] (hS : S.IsQuasicoherent)
    (hT : T.IsQuasicoherent) {U : P} (hle : S.den U ≤ S.num U) (hle' : T.den U ≤ T.num U)
    (hc : IsComplemented (S.num U)) (hc' : IsComplemented (T.num U)) :
    Function.Bijective (TensorProduct.lift ((tensorPairing S T).bilin U)) := by
  obtain ⟨g, hg, hgen⟩ := exists_homogeneous_retraction (le_span_of_generatedAbove hS.num U) hc
  obtain ⟨h, hh, hhen⟩ := exists_homogeneous_retraction (le_span_of_generatedAbove hT.num U) hc'
  have hden : (S.tensorSpan T).den U ≤ (S.tensorSpan T).num U := sup_le
    (Submodule.span_mono fun _ ⟨v, hv, w, hw, e⟩ => ⟨v, hle hv, w, hw, e⟩)
    (Submodule.span_mono fun _ ⟨v, hv, w, hw, e⟩ => ⟨v, hv, w, hle' hw, e⟩)
  let gh (p q : ι × κ) : X.ring U := g p.1 q.1 * h p.2 q.2
  have hgh (p : ι × κ) : gh p ∈ (S.tensorSpan T).num U ∧
      IsHomogeneous (S.tensorSpan T).exp ((S.tensorSpan T).exp p) (gh p) :=
    mul_mem_weightPart S T ⟨g p.1, hg p.1⟩ ⟨h p.2, hh p.2⟩
  have hghen (u : ι × κ → X.ring U) (hu : u ∈ (S.tensorSpan T).num U) : ∑ p, u p • gh p = u := by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨v, hv, w, hw, rfl⟩ := hu
      funext q
      have hv' := congrFun (hgen v hv) q.1
      have hw' := congrFun (hhen w hw) q.2
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hv' hw' ⊢
      rw [← hv', ← hw', Finset.sum_mul_sum, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hx, hy]
    | smul r x _ hx => simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, hx]
  let x (i : ι) : Tot S.toModule U := totOf S.toModule U (S.exp i)
    (Submodule.Quotient.mk (p := S.weightZero ⟨U, S.exp i⟩) ⟨g i, hg i⟩)
  let y (j : κ) : Tot T.toModule U := totOf T.toModule U (T.exp j)
    (Submodule.Quotient.mk (p := T.weightZero ⟨U, T.exp j⟩) ⟨h j, hh j⟩)
  let σ : (ι × κ → X.ring U) →ₗ[X.ring U] Tot S.toModule U ⊗[X.ring U] Tot T.toModule U :=
    Fintype.linearCombination (X.ring U) fun p => x p.1 ⊗ₜ y p.2
  have hσ (v : ι → X.ring U) (w : κ → X.ring U) :
      σ (fun p => v p.1 * w p.2) = toTot S hg v ⊗ₜ toTot T hh w := by
    simp only [σ, toTot, Fintype.linearCombination_apply, sum_tmul, tmul_sum,
      TensorProduct.smul_tmul_smul, Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hlift (u : ι × κ → X.ring U) :
      TensorProduct.lift ((tensorPairing S T).bilin U) (σ u) = toTot (S.tensorSpan T) hgh u := by
    simp only [σ, toTot, Fintype.linearCombination_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun p _ => congrArg (u p • ·) (mulTot_totOf S T U _ _ _ _)
  have hker : productSubmodule (S.den U) (T.num U) ⊔ productSubmodule (S.num U) (T.den U) ≤
      LinearMap.ker σ := by
    refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨v, hv, w, -, rfl⟩
      exact (hσ v w).trans (by rw [(toTot_eq_zero_iff hg hgen hS hle (hle hv)).2 hv, zero_tmul])
    · rintro _ ⟨v, -, w, hw, rfl⟩
      exact (hσ v w).trans (by rw [(toTot_eq_zero_iff hh hhen hT hle' (hle' hw)).2 hw, tmul_zero])
  have himage (z : Tot S.toModule U ⊗[X.ring U] Tot T.toModule U) :
      ∃ u ∈ (S.tensorSpan T).num U, σ u = z := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, zero_mem _, map_zero _⟩
    | add z z' hz hz' =>
      obtain ⟨u, hu, rfl⟩ := hz
      obtain ⟨u', hu', rfl⟩ := hz'
      exact ⟨u + u', add_mem hu hu', map_add _ _ _⟩
    | tmul a b =>
      obtain ⟨v, hv, rfl⟩ := exists_toTot_eq hg hgen a
      obtain ⟨w, hw, rfl⟩ := exists_toTot_eq hh hhen b
      exact ⟨_, Submodule.subset_span ⟨v, hv, w, hw, rfl⟩, hσ v w⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun y => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := himage z
    exact hker ((toTot_eq_zero_iff hgh hghen (hS.tensor hT) hden hu).1 ((hlift u).symm.trans hz))
  · obtain ⟨u, -, rfl⟩ := exists_toTot_eq hgh hghen y
    exact ⟨σ u, hlift u⟩

end FurtherNotions.SplitSubquotient

end
