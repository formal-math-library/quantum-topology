import Canon.Lemmas.FurtherNotions.Proofs.ModuliAlgebra.OnePointValue
import Canon.Models.FurtherNotions.ModuliAlgebra.MomentMap

/-!
# Matrices of maps of free modules over an algebra of `Rep_q(G)`

For an algebra `a` of `Rep_q(G)` a map of the free modules on the dual of `V` is the same as a
matrix in `End V ⊗ a`, and the composite of two maps has the product of their matrices.

## Main definitions

* `FurtherNotions.ModuliAlgebra.IsMatrixOf`: the matrix of a map of free modules.

## Main results

* `FurtherNotions.ModuliAlgebra.IsMatrixOf.comp`: the matrix of a composite.
-/

open CategoryTheory MonoidalCategory MonObj TensorProduct QuantumGroup ChainFactorization
open Canon

noncomputable section

namespace FurtherNotions.ModuliAlgebra

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}
variable {a : Mon (LocallyFiniteLusztigRep G ℂ q)} (V : LocallyFiniteLusztigRep G ℂ q)
  [HasRightDual V]

/-- The map `Vᘁ ⊗ V ⟶ a` of a map of free modules on `Vᘁ`: the value on `Vᘁ`, evaluated on `V`. -/
def entryMap (φ : (freeModule a).obj (Vᘁ) ⟶ (freeModule a).obj (Vᘁ)) : (Vᘁ) ⊗ V ⟶ a.X :=
  (tensorRightHomEquiv (Vᘁ) V (Vᘁ) a.X).symm (freeModuleValue a φ)

/-- `M` is the matrix of the map `φ` of free modules on the dual of `V`. -/
def IsMatrixOf (M : Module.End ℂ V.obj.V ⊗[ℂ] Carrier a.X)
    (φ : (freeModule a).obj (Vᘁ) ⟶ (freeModule a).obj (Vᘁ)) : Prop :=
  ∀ (f : (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V) (v : V.obj.V),
    lin (entryMap V φ) (f ⊗ₜ[ℂ] v) = coef M v (toForm V f)

/-- The evaluation of the second factor on a vector. -/
def evalAt (v : V.obj.V) :
    Carrier a.X ⊗[ℂ] (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V →ₗ[ℂ] Carrier a.X :=
  (TensorProduct.rid ℂ (Carrier a.X)).toLinearMap ∘ₗ ((toForm V).flip v).lTensor (Carrier a.X)

variable {V}

/-- The evaluation of `b ⊗ f` on `v` is the multiple of `b` by the value of `f` at `v`. -/
theorem evalAt_tmul (v : V.obj.V) (b : Carrier a.X)
    (f : (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V) :
    evalAt (a := a) V v (b ⊗ₜ[ℂ] f) = toForm V f v • b := by
  simp [evalAt]

/-- The value of a map of free modules, as a linear map. -/
def valueLin (φ : (freeModule a).obj (Vᘁ) ⟶ (freeModule a).obj (Vᘁ)) :
    (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V →ₗ[ℂ]
      Carrier a.X ⊗[ℂ] (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V :=
  lin (freeModuleValue a φ)

/-- The map `Vᘁ ⊗ V ⟶ a` of a map of free modules, on an elementary tensor. -/
theorem lin_entryMap (φ : (freeModule a).obj (Vᘁ) ⟶ (freeModule a).obj (Vᘁ))
    (f : (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V) (v : V.obj.V) :
    lin (entryMap V φ) (f ⊗ₜ[ℂ] v) = evalAt V v (valueLin φ f) := by
  have key : ∀ t : Carrier a.X ⊗[ℂ] (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V,
      lin ((α_ a.X (Vᘁ) V).hom ≫ a.X ◁ ε_ V (Vᘁ) ≫ (ρ_ a.X).hom) (t ⊗ₜ[ℂ] v) =
        evalAt (a := a) V v t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => exact (congrArg _ (TensorProduct.zero_tmul _ _)).trans ((map_zero _).trans
        (map_zero _).symm)
    | tmul b f => rfl
    | add s t hs ht =>
      exact (congrArg _ (TensorProduct.add_tmul s t v)).trans
        ((map_add _ _ _).trans ((congrArg₂ (· + ·) hs ht).trans (map_add _ _ _).symm))
  exact key _

/-- The value of a composite of maps of free modules. -/
theorem freeModuleValue_comp {A : Type*} [Category A] [MonoidalCategory A] (a : Mon A) {x y z : A}
    (φ : (freeModule a).obj x ⟶ (freeModule a).obj y)
    (ψ : (freeModule a).obj y ⟶ (freeModule a).obj z) :
    freeModuleValue a (φ ≫ ψ) =
      freeModuleValue a φ ≫ a.X ◁ freeModuleValue a ψ ≫ (α_ _ _ _).inv ≫ μ[a.X] ▷ z := by
  conv_lhs => rw [← freeModuleExtend_value a φ, ← freeModuleExtend_value a ψ]
  rw [freeModuleExtend_comp, freeModuleValue_extend]

/-- The matrix of a composite is the product of the matrices. -/
theorem IsMatrixOf.comp {M N : Module.End ℂ V.obj.V ⊗[ℂ] Carrier a.X}
    {φ ψ : (freeModule a).obj (Vᘁ) ⟶ (freeModule a).obj (Vᘁ)} (hM : IsMatrixOf V M φ)
    (hN : IsMatrixOf V N ψ) : IsMatrixOf V (M * N) (φ ≫ ψ) := fun f v => by
  have := finite_of_hasRightDual V
  let b := Module.finBasis ℂ V.obj.V
  have hmul : ∀ c : Carrier a.X, evalAt (a := a) V v ∘ₗ lin ((α_ _ _ _).inv ≫ μ[a.X] ▷ (Vᘁ)) ∘ₗ
      TensorProduct.mk ℂ (Carrier a.X)
        (Carrier a.X ⊗[ℂ] (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V) c =
      LinearMap.mulLeft ℂ c ∘ₗ evalAt (a := a) V v := fun c =>
    TensorProduct.ext' fun d f => by
      refine (evalAt_tmul (a := a) v (c * d) f).trans ?_
      rw [LinearMap.comp_apply, evalAt_tmul, LinearMap.mulLeft_apply, mul_smul_comm]
  let m : Carrier a.X ⊗[ℂ] (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V →ₗ[ℂ]
      Carrier a.X ⊗[ℂ] (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V :=
    lin (a.X ◁ freeModuleValue a ψ ≫ (α_ _ _ _).inv ≫ μ[a.X] ▷ (Vᘁ))
  have key : ∀ t, evalAt V v (m t) = ∑ i, evalAt V (b i) t * coef N v (b.coord i) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul c f =>
      refine (LinearMap.congr_fun (hmul c) (valueLin ψ f)).trans ?_
      rw [LinearMap.comp_apply, ← lin_entryMap, hN, LinearMap.mulLeft_apply]
      simp only [evalAt_tmul, smul_mul_assoc, ← mul_smul_comm, ← Finset.mul_sum]
      refine congrArg (c * ·) ((congrArg (coefLin N v)
        (b.sum_dual_apply_smul_coord (toForm V f)).symm).trans ?_)
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
    | add s t hs ht => simp only [map_add, hs, ht, add_mul, Finset.sum_add_distrib]
  rw [lin_entryMap, coef_mul M N v _ b]
  refine Eq.trans ?_ ((key (valueLin φ f)).trans (Finset.sum_congr rfl fun i _ => ?_))
  · exact congrArg (fun h => evalAt V v (lin h f)) (freeModuleValue_comp a φ ψ)
  · rw [← lin_entryMap, hM]

/-- The matrix of the map of free modules that an endomorphism of the dual gives. -/
theorem isMatrixOf_map {h : (Vᘁ : LocallyFiniteLusztigRep G ℂ q) ⟶ (Vᘁ)} {e : Module.End ℂ V.obj.V}
    (he : ∀ f v, toForm V (lin h f) v = toForm V f (e v)) :
    IsMatrixOf V (e ⊗ₜ[ℂ] (1 : Carrier a.X)) ((freeModule a).map h) := fun f v => by
  have e1 : valueLin ((freeModule a).map h) f = (1 : Carrier a.X) ⊗ₜ[ℂ] lin h f :=
    congrArg (fun u => lin u f) (freeModuleValue_map a h)
  rw [lin_entryMap, e1, evalAt_tmul, coef_tmul, he]

/-- The identity of the free module has the unit matrix. -/
theorem isMatrixOf_id : IsMatrixOf V (1 : Module.End ℂ V.obj.V ⊗[ℂ] Carrier a.X)
    (𝟙 ((freeModule a).obj (Vᘁ))) := by
  rw [← (freeModule a).map_id]
  exact isMatrixOf_map fun _ _ => rfl

/-- A map of free modules on a dual is determined by its matrix. -/
theorem IsMatrixOf.ext {M : Module.End ℂ V.obj.V ⊗[ℂ] Carrier a.X}
    {φ ψ : (freeModule a).obj (Vᘁ) ⟶ (freeModule a).obj (Vᘁ)} (hφ : IsMatrixOf V M φ)
    (hψ : IsMatrixOf V M ψ) : φ = ψ :=
  freeModule_hom_ext a ((tensorRightHomEquiv (Vᘁ) V (Vᘁ) a.X).symm.injective
    (lin_ext (TensorProduct.ext' fun f v => (hφ f v).trans (hψ f v).symm)))

/-- The matrix of the inverse of a map. -/
theorem IsMatrixOf.inv {M N : Module.End ℂ V.obj.V ⊗[ℂ] Carrier a.X}
    {φ : (freeModule a).obj (Vᘁ) ≅ (freeModule a).obj (Vᘁ)} (hM : IsMatrixOf V M φ.hom)
    {ψ : (freeModule a).obj (Vᘁ) ⟶ (freeModule a).obj (Vᘁ)} (hN : IsMatrixOf V N ψ)
    (h : M * N = 1) : IsMatrixOf V N φ.inv := by
  rwa [← (Iso.hom_comp_eq_id φ).1 ((hM.comp hN).ext (h ▸ isMatrixOf_id))]

end FurtherNotions.ModuliAlgebra

end
