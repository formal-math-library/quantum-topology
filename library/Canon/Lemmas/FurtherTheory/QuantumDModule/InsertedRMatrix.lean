/-
Two linear automorphisms of the endomorphisms of modules given by the R-matrix.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.LOperators
import Canon.Lemmas.QuantumGroup.QuantumDModule.NaturalFamily
import Canon.Lemmas.QuantumGroup.QuantumDModule.ProductForm

/-!
# The R-matrix between two factors

For modules `V`, `W` of a ribbon Hopf algebra with universal R-matrix `R = ∑ a ⊗ b`:

* every linear form on `End (V ⊗ W)` is one at `(f ⊗ 1) R (1 ⊗ g)` (`exists_form_rMatrix`);
* the map `z ↦ ∑ ρ(b) z ρ(a)` on `End V` is injective (`sandwichBy_injective`);
* both preserve the image of `U ⊗ U`, so that a form which vanishes at every `R ∑ ρ(b) z ρ(a)` with
  `z` in the image vanishes there (`form_eq_zero`).
-/

open TensorProduct Hopf Hopf.RibbonCompletion

noncomputable section

namespace FurtherTheory

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  [𝓡.LOperators]
  (V W : Hopf.FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W)

omit [𝓡.LOperators] in
/-- **A linear form at `f ⊗ g` is one at `(f ⊗ 1) R (1 ⊗ g)`.** -/
theorem exists_form_rMatrix (Ω : Module.Dual k (Module.End k (V.V ⊗[k] W.V))) :
    ∃ G : Module.Dual k (Module.End k (V.V ⊗[k] W.V)), ∀ (f : Module.End k V.V)
      (g : Module.End k W.V), G (LinearMap.rTensor W.V f * (𝓡.rMatrix V W hV hW).val *
        LinearMap.lTensor V.V g) = Ω (TensorProduct.map f g) := by
  let γ : Module.End k V.V ⊗[k] (Module.End k W.V)ᵐᵒᵖ ≃ₗ[k] Module.End k (V.V ⊗[k] W.V) :=
    TensorProduct.congr (LinearEquiv.refl k _) (MulOpposite.opLinearEquiv k).symm ≪≫ₗ
      homTensorHomEquiv k V.V W.V V.V W.V
  refine ⟨Ω ∘ₗ γ.toLinearMap ∘ₗ LinearMap.mulRight k (transposeTensor k V.V W.V
    (𝓡.rMatrix V W.dual hV (𝓡.dual_mem W hW)).val) ∘ₗ oppositeTensor k V.V W.V, fun f g => ?_⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [oppositeTensor_rTensor_mul_lTensor, LinearMap.mulRight_apply, mul_assoc,
    oppositeTensor_rMatrix_mul, mul_one]
  exact congrArg Ω (by simp [γ])

/-- The map `z ↦ b z a` of `End V`, for `a ⊗ b` in `End V ⊗ (End V)ᵐᵒᵖ`. -/
def sandwichOp (E : Type*) [AddCommGroup E] [Module k E] :
    Module.End k E ⊗[k] (Module.End k E)ᵐᵒᵖ →ₗ[k] Module.End k E →ₗ[k] Module.End k E :=
  TensorProduct.lift (LinearMap.mk₂ k
    (fun a b => LinearMap.mulLeft k b.unop ∘ₗ LinearMap.mulRight k a)
    (fun a a' b => LinearMap.ext fun z => by simp [mul_add])
    (fun c a b => LinearMap.ext fun z => by simp)
    (fun a b b' => LinearMap.ext fun z => by simp [add_mul])
    (fun c a b => LinearMap.ext fun z => by simp))

theorem sandwichOp_tmul {E : Type*} [AddCommGroup E] [Module k E] (a z : Module.End k E)
    (b : (Module.End k E)ᵐᵒᵖ) : sandwichOp E (a ⊗ₜ[k] b) z = b.unop * (z * a) := rfl

theorem sandwichOp_mul {E : Type*} [AddCommGroup E] [Module k E]
    (s t : Module.End k E ⊗[k] (Module.End k E)ᵐᵒᵖ) (z : Module.End k E) :
    sandwichOp E (s * t) z = sandwichOp E t (sandwichOp E s z) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, add_mul, LinearMap.add_apply, hp, hq]
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, mul_add, LinearMap.add_apply, hp, hq]
    | tmul a' b' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, sandwichOp_tmul, MulOpposite.unop_mul,
        mul_assoc]

omit [𝓡.LOperators] in
/-- The map `z ↦ ∑ b z a` of `End V`, for the operator `∑ a ⊗ b` of `R` on `V ⊗ V`, is
injective. -/
theorem sandwichOp_rMatrix_injective : Function.Injective
    (sandwichOp V.V (oppositeTensor k V.V V.V (𝓡.rMatrix V V hV hV).val)) :=
  Function.LeftInverse.injective (g := sandwichOp V.V (transposeTensor k V.V V.V
    (𝓡.rMatrix V V.dual hV (𝓡.dual_mem V hV)).val)) fun z => by
      refine (sandwichOp_mul _ _ z).symm.trans ?_
      rw [oppositeTensor_rMatrix_mul, Algebra.TensorProduct.one_def, sandwichOp_tmul]
      simp

/-- The map `z ↦ ∑ ρ(b) z a` of `End V`, for `∑ a ⊗ b` in `End V ⊗ U`. -/
def sandwichBy : Module.End k V.V ⊗[k] U →ₗ[k] Module.End k V.V →ₗ[k] Module.End k V.V :=
  sandwichOp V.V ∘ₗ oppositeTensor k V.V V.V ∘ₗ (actOn k V.V U V.ρ).toLinearMap

theorem sandwichBy_tmul (a z : Module.End k V.V) (b : U) :
    sandwichBy V (a ⊗ₜ[k] b) z = V.ρ b * z * a := by
  rw [sandwichBy, LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, actOn_tmul,
    oppositeTensor_map, sandwichOp_tmul, mul_assoc]
  rfl

/-- **The map `z ↦ ∑ ρ(b) z ρ(a)`, `R = ∑ a ⊗ b`, is injective on `End V`.** -/
theorem sandwichBy_injective : Function.Injective (sandwichBy V (𝓡.lPlus V hV).val) := by
  rw [sandwichBy, LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    ← rMatrix_eq 𝓡 V V hV hV]
  exact sandwichOp_rMatrix_injective 𝓡 V hV

/-- The action of `U ⊗ U` on `V ⊗ W`. -/
def pairAction : U ⊗[k] U →ₐ[k] Module.End k (V.V ⊗[k] W.V) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp (Algebra.TensorProduct.map V.ρ W.ρ)

theorem pairAction_tmul (h g : U) :
    pairAction V W (h ⊗ₜ[k] g) = TensorProduct.map (V.ρ h) (W.ρ g) := by
  simp [pairAction, Module.endTensorEndAlgHom_apply]
  rfl

/-- The R-matrix of two modules lies in the image of `U ⊗ U`. -/
theorem rMatrix_mem_range : (𝓡.rMatrix V W hV hW).val ∈ (pairAction V W).range := by
  obtain ⟨τ, hτ⟩ := mem_range_of_natural (fun W hW => (𝓡.lPlus W hW).val) 𝓡.lPlus_natural V hV
  refine ⟨τ, ?_⟩
  rw [rMatrix_eq, ← hτ]
  clear hτ
  induction τ using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add p q hp hq => rw [map_add, map_add, map_add, ← hp, ← hq]

/-- The diagonal action lies in the image of `U ⊗ U`. -/
theorem tensor_mem_range (u : U) : (V.tensor W).ρ u ∈ (pairAction V W).range :=
  ⟨Coalgebra.comul u, rfl⟩

/-- The map `z ↦ ∑ ρ(b) z ρ(a)` preserves the image of `U ⊗ U`. -/
theorem sandwichBy_mem_range (hP : 𝓡.category (V.tensor W)) {z : Module.End k (V.V ⊗[k] W.V)}
    (hz : z ∈ (pairAction V W).range) :
    sandwichBy (V.tensor W) (𝓡.lPlus (V.tensor W) hP).val z ∈ (pairAction V W).range := by
  obtain ⟨τ, hτ⟩ := mem_range_of_natural (fun W hW => (𝓡.lPlus W hW).val) 𝓡.lPlus_natural _ hP
  rw [← hτ]
  clear hτ
  induction τ using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [LinearMap.rTensor_tmul, sandwichBy_tmul]
    exact mul_mem (mul_mem (tensor_mem_range V W b) hz) (tensor_mem_range V W a)
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq

/-- **A linear form that vanishes at every `R ∑ ρ(b) z ρ(a)`, `z` from `U ⊗ U`, vanishes on the
image of `U ⊗ U`.** -/
theorem form_eq_zero (hP : 𝓡.category (V.tensor W))
    (G : Module.Dual k (Module.End k (V.V ⊗[k] W.V)))
    (h : ∀ m : U ⊗[k] U, G ((𝓡.rMatrix V W hV hW).val *
      sandwichBy (V.tensor W) (𝓡.lPlus (V.tensor W) hP).val (pairAction V W m)) = 0)
    {z : Module.End k (V.V ⊗[k] W.V)} (hz : z ∈ (pairAction V W).range) : G z = 0 := by
  let S := Subalgebra.toSubmodule (pairAction V W).range
  let L : Module.End k S := (LinearMap.mulLeft k (𝓡.rMatrix V W hV hW).val ∘ₗ
    sandwichBy (V.tensor W) (𝓡.lPlus (V.tensor W) hP).val).restrict fun z hz =>
      (mul_mem (rMatrix_mem_range 𝓡 V W hV hW) (sandwichBy_mem_range 𝓡 V W hP hz) :
        _ ∈ (pairAction V W).range)
  have hL : Function.Injective L := fun x y hxy => by
    have e := congrArg Subtype.val hxy
    exact Subtype.ext (sandwichBy_injective 𝓡 (V.tensor W) hP
      ((𝓡.rMatrix V W hV hW).isUnit.mul_left_cancel e))
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective (K := k) (V := S) (f := L)).1 hL ⟨z, hz⟩
  obtain ⟨m, hm⟩ := x.2
  have e := congrArg Subtype.val hx
  refine (congrArg G e).symm.trans ((congrArg (fun w => G ((𝓡.rMatrix V W hV hW).val *
    sandwichBy (V.tensor W) (𝓡.lPlus (V.tensor W) hP).val w)) hm).symm.trans (h m))

end FurtherTheory

end
