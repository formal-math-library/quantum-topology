/-
The action of a Hopf algebra on its linear forms for which matrix coefficients are equivariant.
-/
import Canon.Hopf.FDRep.Dual
import Canon.Lemmas.Hopf.FDRepDualCoend
import Canon.QuantumGroup.QuantumDModule.EllipticDouble.Coefficients

/-!
# The action on matrix coefficients

A Hopf algebra `U` acts on its linear forms by `(x ▷ f) u = f (S(x₁) u x₂)`
(`FurtherTheory.coefficientAction`).  For a module `W` the matrix coefficients are a homomorphism
`W* ⊗ W → U*` (`FurtherTheory.isRepHom_coefficient`).  The matrix coefficients of the modules of a
ribbon structure are therefore a module (`FurtherTheory.coefficientRep`) in which every element
lies in the image of a module of the class (`FurtherTheory.exists_image_coefficient`).
-/

open TensorProduct Coalgebra Hopf

noncomputable section

namespace FurtherTheory

universe u v

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]

variable (k U) in
/-- The action of `U` on its linear forms by `(x ▷ f) u = f (S(x₁) u x₂)`. -/
def coefficientAction : U →ₐ[k] Module.End k (Module.Dual k U) :=
  (biTranslationRep k U).comp
    ((Algebra.TensorProduct.comm k U U).toAlgHom.comp (Bialgebra.comulAlgHom k U))

theorem coefficientAction_apply (x : U) (f : Module.Dual k U) (u : U) :
    coefficientAction k U x f u =
      ∑ i ∈ (ℛ k x).index, f (HopfAlgebra.antipode k ((ℛ k x).left i) * u * (ℛ k x).right i) := by
  change biTranslationRep k U (TensorProduct.comm k U U (comul x)) f u = _
  rw [← (ℛ k x).eq]
  simp only [map_sum, LinearMap.sum_apply, TensorProduct.comm_tmul, biTranslationRep_tmul_apply]

/-- The matrix coefficients of a module `W` are a homomorphism on `W* ⊗ W`. -/
theorem isRepHom_coefficient (W : Hopf.FDRep k U) :
    IsRepHom (W.dual.tensor W).ρ (coefficientAction k U)
      (matrixCoeff W.ρ ∘ₗ (TensorProduct.comm k (Module.Dual k W.V) W.V).toLinearMap) := fun x => by
  have e : ∀ t : U ⊗[k] U, (TensorProduct.comm k (Module.Dual k W.V) W.V).toLinearMap ∘ₗ
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map (dualRep W.ρ) W.ρ t) =
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map W.ρ (dualRep W.ρ) (TensorProduct.comm k U U t)) ∘ₗ
        (TensorProduct.comm k (Module.Dual k W.V) W.V).toLinearMap := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => exact TensorProduct.ext' fun φ w => rfl
    | add p q hp hq => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hp, hq]
  have h := congrArg (· ∘ₗ (TensorProduct.comm k (Module.Dual k W.V) W.V).toLinearMap)
    (matrixCoeff_comp_map W.ρ (TensorProduct.comm k U U (comul x)))
  rw [LinearMap.comp_assoc, ← e] at h
  exact h

/-- The linear forms on a Hopf algebra that factor through the endomorphisms of a finite-dimensional
module are its matrix coefficients. -/
theorem exists_coefficient_eq (W : Hopf.FDRep k U) (ω : Module.Dual k (Module.End k W.V)) :
    ∃ t, matrixCoeff W.ρ t = ω ∘ₗ W.ρ.toLinearMap := by
  let b := Module.finBasis k W.V
  refine ⟨∑ j, b j ⊗ₜ (ω ∘ₗ LinearMap.smulRightₗ (b.coord j)), LinearMap.ext fun x => ?_⟩
  have e : ∑ j, (b.coord j).smulRight (W.ρ x (b j)) = W.ρ x := by
    refine LinearMap.ext fun v => ?_
    conv_rhs => rw [← b.sum_repr v, map_sum]
    simp
  conv_rhs => rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← e, map_sum]
  simp [matrixCoeff_tmul_apply]

variable (𝓡 : RibbonCompletion k U)

/-- The action of `U` on the matrix coefficients of a module. -/
theorem coefficientAction_coefficient (W : Hopf.FDRep k U) (hW : 𝓡.category W)
    (ω : Module.Dual k (Module.End k W.V)) (x : U) :
    coefficientAction k U x (𝓡.coefficient W hW ω) = 𝓡.coefficient W hW (∑ i ∈ (ℛ k x).index,
      ω ∘ₗ LinearMap.mulLeft k (W.ρ (HopfAlgebra.antipode k ((ℛ k x).left i))) ∘ₗ
        LinearMap.mulRight k (W.ρ ((ℛ k x).right i))) := by
  refine LinearMap.ext fun u => (coefficientAction_apply x _ u).trans ?_
  refine Eq.trans ?_ (LinearMap.sum_apply _ _ (W.ρ u)).symm
  exact Finset.sum_congr rfl fun i _ => congrArg ω (by simp [mul_assoc])

/-- The space of matrix coefficients is stable under the action of `U`. -/
theorem coefficientAction_mem (x : U) (f : Module.Dual k U) (hf : f ∈ 𝓡.coefficientSpace) :
    coefficientAction k U x f ∈ 𝓡.coefficientSpace := by
  refine Submodule.iSup_induction _ (motive := (coefficientAction k U x · ∈ 𝓡.coefficientSpace)) hf
    ?_ ((map_zero (coefficientAction k U x)).symm ▸ zero_mem _)
    fun f g hf hg => (map_add (coefficientAction k U x) f g).symm ▸ add_mem hf hg
  rintro ⟨W, hW⟩ _ ⟨ω, rfl⟩
  exact (coefficientAction_coefficient 𝓡 W hW ω x).symm ▸ Subtype.coe_prop _

/-- The action of `U` on the space `O` of matrix coefficients, by
`(x ▷ f) u = f (S(x₁) u x₂)`. -/
def coefficientRep : U →ₐ[k] Module.End k 𝓡.coefficientSpace where
  toFun x := (coefficientAction k U x).restrict (coefficientAction_mem 𝓡 x)
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp
  commutes' c := by ext; simp

/-- Every matrix coefficient lies in the image of a module of the class. -/
theorem exists_image_coefficient (f : 𝓡.coefficientSpace) :
    ∃ (W : Hopf.FDRep k U) (g : W.V →ₗ[k] 𝓡.coefficientSpace), 𝓡.category W ∧
      IsRepHom W.ρ (coefficientRep 𝓡) g ∧ f ∈ LinearMap.range g := by
  suffices h : ∃ (W : Hopf.FDRep k U) (g : W.V →ₗ[k] 𝓡.coefficientSpace), 𝓡.category W ∧
      IsRepHom W.ρ (coefficientRep 𝓡) g ∧ ∃ w, (g w : Module.Dual k U) = f by
    obtain ⟨W, g, hW, hg, w, hw⟩ := h
    exact ⟨W, g, hW, hg, w, Subtype.ext hw⟩
  refine Submodule.iSup_induction _ (motive := fun f => ∃ (W : Hopf.FDRep k U)
    (g : W.V →ₗ[k] 𝓡.coefficientSpace), 𝓡.category W ∧ IsRepHom W.ρ (coefficientRep 𝓡) g ∧
      ∃ w, (g w : Module.Dual k U) = f) f.2 ?_ ?_ ?_
  · rintro ⟨W, hW⟩ _ ⟨ω, rfl⟩
    have hO : ∀ t, matrixCoeff W.ρ t ∈ 𝓡.coefficientSpace := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => exact (map_zero (matrixCoeff W.ρ)).symm ▸ zero_mem _
      | tmul w φ => exact (𝓡.coefficient W hW (φ ∘ₗ LinearMap.applyₗ w)).2
      | add s t hs ht => exact (map_add (matrixCoeff W.ρ) s t).symm ▸ add_mem hs ht
    obtain ⟨t, ht⟩ := exists_coefficient_eq W ω
    exact ⟨W.dual.tensor W, LinearMap.codRestrict _ (matrixCoeff W.ρ ∘ₗ
      (TensorProduct.comm k (Module.Dual k W.V) W.V).toLinearMap) fun s => hO _,
      𝓡.tensor_mem _ _ (𝓡.dual_mem W hW) hW, fun x => LinearMap.ext fun s => Subtype.ext
        ((isRepHom_coefficient W).apply x s), (TensorProduct.comm k (Module.Dual k W.V) W.V).symm t,
      (congrArg (matrixCoeff W.ρ) (LinearEquiv.apply_symm_apply _ t)).trans ht⟩
  · exact ⟨_, 0, 𝓡.trivial_mem, fun x => by simp, 0, by simp⟩
  · rintro _ _ ⟨V, f, hV, hf, v, rfl⟩ ⟨W, g, hW, hg, w, rfl⟩
    exact ⟨⟨V.V × W.V, prodRep V.ρ W.ρ⟩, f.coprod g, 𝓡.prod_mem V W hV hW,
      fun x => LinearMap.ext fun p => by simp [hf.apply, hg.apply], (v, w), by simp⟩

end FurtherTheory
