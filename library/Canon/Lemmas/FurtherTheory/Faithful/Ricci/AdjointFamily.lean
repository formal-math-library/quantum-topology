/-
The adjoint representations of a smooth family of representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.Compound
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Wirtinger
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Basic
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Bracket
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Positivity

/-!
# The adjoint representations of a family

The adjoint representations of a smooth family of unitary representations are smooth, and their
derivatives are commutators.  The law of change of a connection form holds for the whole group when
it holds for generators.

## Main results

* `FurtherTheory.Faithful.IsSmoothFamilyAt.cderiv_repMap`: the derivatives.
* `FurtherTheory.Faithful.conn_law_of_generators`: connection forms.
-/

open Complex Set Filter Topology
open FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff Manifold MatrixGroups InnerProduct Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

section Calculus

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {A : Type*} [NormedRing A]
  [NormedAlgebra ℂ A] {ξ : X × X} {x : X}

/-- The derivative of a product. -/
theorem cderiv_mul {f g : X → A} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    cderiv ξ (fun y => f y * g y) x = cderiv ξ f x * g x + f x * cderiv ξ g x := by
  have h : fderiv ℝ (fun y => f y * g y) x = _ := (hf.hasFDerivAt.mul' hg.hasFDerivAt).fderiv
  simp only [cderiv, h, _root_.add_apply, _root_.smul_apply, smul_eq_mul, op_smul_eq_mul, smul_add,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  abel

variable {n : ℕ}

/-- The derivative of a family of adjoint matrices. -/
theorem cderiv_star {f : X → Matrix (Fin n) (Fin n) ℂ} (hf : DifferentiableAt ℝ f x) :
    cderiv ξ (fun y => star (f y)) x = star (cderiv (conjVector ξ) f x) := by
  have h : fderiv ℝ (fun y => star (f y)) x = _ :=
    ((starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] _).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  simp [cderiv, h, conjVector, star_smul]

end Calculus

section Vector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- The complexified vector of the derivative of type `(1, 0)` along `e`. -/
def holVector (e : E) : E × E :=
  ((2⁻¹ : ℝ) • e, -((2⁻¹ : ℝ) • I • e))

/-- The derivatives of type `(1, 0)` and `(0, 1)` as derivatives along complexified vectors. -/
theorem cderiv_holVector (e : E) (f : E → F) (z : E) :
    cderiv (holVector e) f z = dHol e f z ∧ cderiv (conjVector (holVector e)) f z = dBar e f z := by
  simp only [cderiv, holVector, conjVector, wirtinger, map_neg, map_smul, neg_neg]
  have h : ∀ v : F, (2⁻¹ : ℝ) • v = (2⁻¹ : ℂ) • v := fun v => by
    rw [← Complex.coe_smul]
    norm_num
  simp only [h]
  constructor <;> module

end Vector

variable {g n m : ℕ} {d : ZMod n}

section Rep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → IrreducibleRep g n d} {s : E}

/-- The matrices of a smooth family of representations are smooth. -/
theorem IsSmoothFamilyAt.contDiffAt_matrix (hF : IsSmoothFamilyAt 𝓘(ℝ, E) F s)
    (w : FreeGroup (Fin g × Fin 2)) : ContDiffAt ℝ ∞ (fun r => (F r).holonomy w) s :=
  contDiffAt_matrix_iff.2 fun i j => (hF.contMDiffAt_holonomy w i j).contDiffAt

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The adjoint representation as a product with two matrices. -/
theorem repMap_adjointRep (F : E → IrreducibleRep g n d) (w : FreeGroup (Fin g × Fin 2)) (r : E) :
    repMap (fun r => adjointRep (F r)) (PresentedGroup.mk _ w) r =
      sandwich ((F r).holonomy w) (star ((F r).holonomy w)) := by
  ext1 v
  obtain ⟨Y, rfl⟩ := toVec.surjective v
  rw [sandwich_toVec]
  exact adjointRep_mk _ _ _

/-- The adjoint representations of a smooth family are smooth. -/
theorem IsSmoothFamilyAt.contDiffAt_repMap (hF : IsSmoothFamilyAt 𝓘(ℝ, E) F s)
    (γ : RelatorGroup g) : ContDiffAt ℝ ∞ (repMap (fun r => adjointRep (F r)) γ) s := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
  have h := hF.contDiffAt_matrix w
  rw [funext (repMap_adjointRep F w)]
  exact contDiffAt_clm_comp (((leftCLM n).restrictScalars ℝ).contDiff.contDiffAt.comp s h)
    (((rightCLM n).restrictScalars ℝ).contDiff.contDiffAt.comp s
      ((starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] _).contDiff.contDiffAt.comp s h))

/-- The derivative of the adjoint representations of a smooth family. -/
theorem IsSmoothFamilyAt.cderiv_repMap (hF : IsSmoothFamilyAt 𝓘(ℝ, E) F s) (ξ : E × E)
    (w : FreeGroup (Fin g × Fin 2)) :
    cderiv ξ (repMap (fun r => adjointRep (F r)) (PresentedGroup.mk _ w)) s =
      bracketCLM n (cderiv ξ (fun r => (F r).holonomy w) s * star ((F s).holonomy w)) ∘L
        repMap (fun r => adjointRep (F r)) (PresentedGroup.mk _ w) s := by
  have hd := (hF.contDiffAt_matrix w).differentiableAt (by simp)
  set ρ := fun r => (F r).holonomy w with hρ
  have hds : DifferentiableAt ℝ (fun r => star (ρ r)) s :=
    (starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] _).differentiableAt.comp s hd
  have h1 : ∀ r, ρ r * star (ρ r) = 1 := fun r => (F r).holonomy_mul_star w
  have h2 : star (ρ s) * ρ s = 1 := mul_eq_one_comm.1 (h1 s)
  have e : cderiv ξ ρ s * star (ρ s) + ρ s * cderiv ξ (fun r => star (ρ r)) s = 0 := by
    rw [← cderiv_mul hd hds]
    simp only [h1]
    exact cderiv_const _
  have e2 : cderiv ξ (fun r => star (ρ r)) s = -(star (ρ s) * (cderiv ξ ρ s * star (ρ s))) := by
    rw [eq_neg_of_add_eq_zero_left e, mul_neg, neg_neg, ← mul_assoc, h2, one_mul]
  have e3 := cderiv_comp (ξ := ξ) (f := fun r => leftCLM n (ρ r))
    (g := fun r => rightCLM n (star (ρ r)))
    (((leftCLM n).restrictScalars ℝ).differentiableAt.comp s hd)
    (((rightCLM n).restrictScalars ℝ).differentiableAt.comp s hds)
  rw [funext (repMap_adjointRep F w)]
  refine e3.trans ?_
  rw [cderiv_clm _ hd, cderiv_clm _ hds, e2]
  ext1 v
  obtain ⟨Y, rfl⟩ := toVec.surjective v
  change toVec (cderiv ξ ρ s * (Y * star (ρ s))) +
    toVec (ρ s * (Y * -(star (ρ s) * (cderiv ξ ρ s * star (ρ s))))) =
      bracketCLM n (cderiv ξ ρ s * star (ρ s)) (sandwich (ρ s) (star (ρ s)) (toVec Y))
  rw [sandwich_toVec, bracketCLM_toVec, ← map_add]
  congr 1
  simp only [mul_assoc, mul_neg, ← sub_eq_add_neg]
  rw [← mul_assoc (star (ρ s)) (ρ s), h2, one_mul]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Conjugation of a commutator. -/
theorem bracketCLM_comp_repMap (F : E → IrreducibleRep g n d) (w : FreeGroup (Fin g × Fin 2))
    (s : E) (X : Matrix (Fin n) (Fin n) ℂ) :
    bracketCLM n ((F s).holonomy w * X * star ((F s).holonomy w)) ∘L
        repMap (fun r => adjointRep (F r)) (PresentedGroup.mk _ w) s =
      repMap (fun r => adjointRep (F r)) (PresentedGroup.mk _ w) s ∘L bracketCLM n X := by
  have h : star ((F s).holonomy w) * (F s).holonomy w = 1 :=
    mul_eq_one_comm.1 ((F s).holonomy_mul_star w)
  ext1 v
  obtain ⟨Y, rfl⟩ := toVec.surjective v
  rw [repMap_adjointRep, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    bracketCLM_toVec, sandwich_toVec, sandwich_toVec, bracketCLM_toVec]
  congr 1
  rw [mul_sub, sub_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (star _) _ (Y * _), ← mul_assoc (star _) _ (X * _), h, one_mul, one_mul]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The law of change of a connection form holds for the group when it holds for generators. -/
theorem conn_law_of_generators {ι : RelatorGroup g →* SL(2, ℝ)}
    {R : E → RelatorGroup g →* (V ≃ₗᵢ[ℂ] V)} {A : ℂ → V →L[ℂ] V} {ξ : E × E}
    (hR : ∀ γ, DifferentiableAt ℝ (repMap R γ) s)
    (h : ∀ x, ∀ z ∈ upperHalfPlaneSet, A (moebius (ι (PresentedGroup.of x)) z) ∘L
      repMap R (PresentedGroup.of x) s = cderiv ξ (repMap R (PresentedGroup.of x)) s +
        repMap R (PresentedGroup.of x) s ∘L A z) (γ : RelatorGroup g) :
    ∀ z ∈ upperHalfPlaneSet, A (moebius (ι γ) z) ∘L repMap R γ s =
      cderiv ξ (repMap R γ) s + repMap R γ s ∘L A z := by
  have hmul : ∀ a b, repMap R (a * b) = fun r => repMap R a r ∘L repMap R b r := fun a b => by
    funext r
    ext v
    simp [repMap]
  have h1 : repMap R 1 = fun _ => ContinuousLinearMap.id ℂ V := by
    funext r
    ext v
    simp [repMap]
  let H : Subgroup (RelatorGroup g) :=
    { carrier := {γ | ∀ z ∈ upperHalfPlaneSet, A (moebius (ι γ) z) ∘L repMap R γ s =
        cderiv ξ (repMap R γ) s + repMap R γ s ∘L A z}
      one_mem' := fun z hz => by
        rw [h1, cderiv_const, map_one, moebius_one hz, zero_add]
        rfl
      mul_mem' := fun {a b} ha hb z hz => by
        rw [hmul, cderiv_comp (hR a) (hR b), map_mul, moebius_mul _ _ hz,
          ← ContinuousLinearMap.comp_assoc, ha _ (moebius_mem _ hz), ContinuousLinearMap.add_comp,
          ContinuousLinearMap.comp_assoc, hb z hz, ContinuousLinearMap.comp_add]
        simp only [ContinuousLinearMap.comp_assoc, add_assoc]
      inv_mem' := fun {a} ha z hz => by
        have e := ha _ (moebius_mem (ι a⁻¹) hz)
        rw [map_inv, moebius_moebius_inv _ hz, ← map_inv] at e
        have e1 := cderiv_comp (ξ := ξ) (hR a⁻¹) (hR a)
        rw [← hmul, inv_mul_cancel, h1, cderiv_const] at e1
        have e2 : repMap R a s ∘L repMap R a⁻¹ s = ContinuousLinearMap.id ℂ V := by
          rw [← congrFun (hmul a a⁻¹) s, mul_inv_cancel, h1]
        have e3 : repMap R a⁻¹ s ∘L repMap R a s = ContinuousLinearMap.id ℂ V := by
          rw [← congrFun (hmul a⁻¹ a) s, inv_mul_cancel, h1]
        have e4 := congrArg (fun f => repMap R a⁻¹ s ∘L f ∘L repMap R a⁻¹ s) e
        have e5 := congrArg (fun f => f ∘L repMap R a⁻¹ s) e1
        simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
          ContinuousLinearMap.comp_assoc, e2, ContinuousLinearMap.comp_id,
          ContinuousLinearMap.zero_comp] at e4 e5
        rw [← ContinuousLinearMap.comp_assoc (repMap R a⁻¹ s) (repMap R a s), e3,
          ContinuousLinearMap.id_comp] at e4
        rw [e4, ← add_assoc, ← e5, zero_add] }
  exact PresentedGroup.generated_by _ H (fun x z hz => h x z hz) γ

end Rep

end FurtherTheory.Faithful
