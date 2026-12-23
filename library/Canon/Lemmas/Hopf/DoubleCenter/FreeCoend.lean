/-
The induced representation of the Drinfeld double is a conjugation coend.
-/
import Canon.Lemmas.Center.ConjCoend
import Canon.Lemmas.Hopf.DoubleCenter.Free
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# `D(H) ⊗_H X` is the coend of `Y ↦ Y ⊗ X ⊗ Y^∨`

For a representation `X` of a finite-dimensional Hopf algebra `H`, let `T X` be the restriction to
`H` of the induced representation of the Drinfeld double. The maps
`u Z : Z ⊗ X → T X ⊗ Z`, `z ⊗ x ↦ ∑ (eⁱ ⊗ x) ⊗ eᵢ z`, are natural and universal, also after
tensoring with an object on the left: `T X` is a conjugation coend of `X` in the category of
representations with the reversed tensor product, `Hopf.DoubleCenter.freeConjCoend X`.
-/

open TensorProduct

noncomputable section

namespace Hopf

namespace DoubleCenter

universe u v

open CategoryTheory MonoidalCategory DrinfeldDouble FDRep
open scoped Coalgebra

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

section Contract

variable (W : FDRep k H)

/-- Contracting the regular leg with a linear form. -/
def contractRight (f : Dual k H) : W.V ⊗[k] (regCoord k H).V →ₗ[k] W.V :=
  (TensorProduct.rid k W.V).toLinearMap ∘ₗ
    (Dual.linearEquiv k H f ∘ₗ (regCoordEquiv k H).symm.toLinearMap).lTensor W.V

/-- Contraction of a vector with coordinates `y` gives `f y` times the vector. -/
@[simp]
theorem contractRight_tmul (f : Dual k H) (w : W.V) (y : H) :
    contractRight W f (w ⊗ₜ[k] regCoordEquiv k H y) = f y • w := by
  simp [contractRight]

/-- An element of a tensor product with the regular representation in coordinates. -/
theorem sum_contractRight (t : W.V ⊗[k] (regCoord k H).V) :
    ∑ i, contractRight W (basisForm k H i) t ⊗ₜ[k] regCoordEquiv k H (basisVec k H i) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, add_tmul, Finset.sum_add_distrib, hs, ht]
  | tmul v y =>
    obtain ⟨y, rfl⟩ := (regCoordEquiv k H).surjective y
    conv_rhs => rw [← sum_basisForm_smul_basisVec (k := k) y]
    rw [map_sum, tmul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [contractRight_tmul W, map_smul, tmul_smul, smul_tmul']

/-- Contracting an element `∑ φ eⁱ ⊗ eᵢ` with `f` gives `φ f`. -/
theorem contractRight_sum (φ : Dual k H →ₗ[k] W.V) (f : Dual k H) :
    contractRight W f (∑ i, φ (basisForm k H i) ⊗ₜ[k] regCoordEquiv k H (basisVec k H i)) =
      φ f := by
  conv_rhs => rw [← sum_apply_smul_basisForm (k := k) f]
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [contractRight_tmul W, map_smul]

/-- Contraction after right multiplication. -/
theorem contractRight_orbitHom (f : Dual k H) (c : H) (t : W.V ⊗[k] (regCoord k H).V) :
    contractRight W f ((orbitHom (regCoord k H) (regCoordEquiv k H c)).1.lTensor W.V t) =
      contractRight W (Hopf.translate k 1 c f) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul w y =>
    obtain ⟨y, rfl⟩ := (regCoordEquiv k H).surjective y
    rw [LinearMap.lTensor_tmul, orbitHom_apply, regCoord_apply, contractRight_tmul,
      contractRight_tmul, Hopf.translate_apply, one_mul]

/-- Contraction after the action of `h`. -/
theorem contractRight_tensorRep (f : Dual k H) (h : H) (t : W.V ⊗[k] (regCoord k H).V) :
    contractRight W f (tensorRep W.ρ (regCoord k H).ρ h t) =
      ∑ i ∈ (ℛ k h).index, W.ρ ((ℛ k h).left i)
        (contractRight W (Hopf.translate k ((ℛ k h).right i) 1 f) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, Finset.sum_add_distrib, hs, ht]
  | tmul w y =>
    obtain ⟨y, rfl⟩ := (regCoordEquiv k H).surjective y
    rw [tensorRep_eq_sum, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [TensorProduct.map_tmul, regCoord_apply, contractRight_tmul W, contractRight_tmul W,
        Hopf.translate_apply, mul_one, map_smul]

end Contract

variable (X : FDRep k H)

/-- The universal family `z ⊗ x ↦ ∑ (eⁱ ⊗ x) ⊗ eᵢ z`. -/
def freeU (Z : FDRep k H) : Z ⊗ X ⟶ restrictObj (freeObj X) ⊗ Z :=
  Z ◁ freeUnit X ≫ (halfIso (freeObj X) Z).hom

/-- The universal family on a pure tensor. -/
theorem freeU_tmul (Z : FDRep k H) (z : Z.V) (x : X.V) :
    (freeU X Z).1 (z ⊗ₜ[k] x) =
      ∑ i, freeTmul X (basisForm k H i) x ⊗ₜ[k] Z.ρ (basisVec k H i) z := by
  change halfMap (formRep (freeObj X)) Z.ρ (z ⊗ₜ[k] freeTmul X 1 x) = _
  rw [halfMap_tmul]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (· ⊗ₜ[k] _) ((freeObj_inl _ 1 x).trans (by rw [mul_one]))

/-- The universal family is natural. -/
theorem freeU_natural {Z Z' : FDRep k H} (f : Z ⟶ Z') :
    f ▷ X ≫ freeU X Z' = freeU X Z ≫ restrictObj (freeObj X) ◁ f := by
  have h : f ▷ restrictObj (freeObj X) ≫ (halfIso (freeObj X) Z').hom =
      (halfIso (freeObj X) Z).hom ≫ restrictObj (freeObj X) ◁ f :=
    FDRep.hom_ext (halfMap_natural (formRep (freeObj X)) Z.ρ f.2)
  rw [freeU, freeU, ← whisker_exchange_assoc, h, Category.assoc]

/-- The family `u Z` tensored with `A` and followed by a morphism. -/
def freeUThen (Z : FDRep k H) {A W : FDRep k H} (g : A ⊗ restrictObj (freeObj X) ⟶ W) :
    A ⊗ (Z ⊗ X) ⟶ W ⊗ Z :=
  A ◁ freeU X Z ≫ (α_ A (restrictObj (freeObj X)) Z).inv ≫ g ▷ Z

/-- The composite on a pure tensor. -/
theorem freeUThen_tmul (Z : FDRep k H) {A W : FDRep k H}
    (g : A ⊗ restrictObj (freeObj X) ⟶ W) (a : A.V) (z : Z.V) (x : X.V) :
    (freeUThen X Z g).1 (a ⊗ₜ[k] (z ⊗ₜ[k] x)) =
      ∑ i, g.1 (a ⊗ₜ[k] freeTmul X (basisForm k H i) x) ⊗ₜ[k] Z.ρ (basisVec k H i) z := by
  change g.1.rTensor Z.V ((TensorProduct.assoc k A.V (freeObj X).V Z.V).symm
    (a ⊗ₜ[k] (freeU X Z).1 (z ⊗ₜ[k] x))) = _
  rw [freeU_tmul, tmul_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => rfl

variable {X}

/-- Morphisms out of `A ⊗ T X` are determined by their composites with the universal family. -/
theorem freeU_hom_ext {A W : FDRep k H} {g g' : A ⊗ restrictObj (freeObj X) ⟶ W}
    (h : ∀ Z, freeUThen X Z g = freeUThen X Z g') : g = g' := by
  refine FDRep.hom_ext (TensorProduct.ext' fun a t => ?_)
  have key : g.1 ∘ₗ TensorProduct.mk k A.V (freeObj X).V a =
      g'.1 ∘ₗ TensorProduct.mk k A.V (freeObj X).V a := by
    refine freeObj_ext fun f x => ?_
    have e : ∀ g₀ : A ⊗ restrictObj (freeObj X) ⟶ W,
        contractRight W f ((freeUThen X (regCoord k H) g₀).1
          (a ⊗ₜ[k] (regCoordEquiv k H 1 ⊗ₜ[k] x))) = g₀.1 (a ⊗ₜ[k] freeTmul X f x) := fun g₀ => by
      rw [freeUThen_tmul]
      refine Eq.trans ?_ (contractRight_sum W
        (g₀.1 ∘ₗ TensorProduct.mk k A.V (freeObj X).V a ∘ₗ (freeTmul X).flip x) f)
      refine congrArg (contractRight W f) (Finset.sum_congr rfl fun i _ => ?_)
      rw [regCoord_apply, mul_one]
      rfl
    have h' := congr(contractRight W f ($(h (regCoord k H)).1
      (a ⊗ₜ[k] (regCoordEquiv k H 1 ⊗ₜ[k] x))))
    rw [e, e] at h'
    exact h'
  exact LinearMap.congr_fun key t

/-- The commutation relation of the double in the induced representation. -/
theorem sum_freeTmul_translate (h : H) (f : Dual k H) (x : X.V) :
    ∑ i ∈ (ℛ k h).index,
        (freeObj X).ρ (inr k H ((ℛ k h).left i))
          (freeTmul X (Hopf.translate k ((ℛ k h).right i) 1 f) x) =
      ∑ i ∈ (ℛ k h).index,
        freeTmul X (Hopf.translate k 1 ((ℛ k h).left i) f) (X.ρ ((ℛ k h).right i) x) := by
  have e := congr($(congrArg (freeObj X).ρ
    (sum_inr_mul_inl_translate k H f _ _ _ (ℛ k h).eq)) (freeTmul X 1 x))
  rw [map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply] at e
  refine Eq.trans ?_ (e.trans ?_)
  · exact Finset.sum_congr rfl fun i _ => by
      rw [map_mul, Module.End.mul_apply, freeObj_inl, mul_one]
  · exact Finset.sum_congr rfl fun i _ => by
      rw [map_mul, Module.End.mul_apply, freeObj_inr_one, freeObj_inl, mul_one]

section Desc

variable {A W : FDRep k H} (ν : ∀ Z : FDRep k H, A ⊗ (Z ⊗ X) ⟶ W ⊗ Z)

/-- The value `g (a ⊗ (f ⊗ x))` of the induced morphism. -/
def descLin : A.V ⊗[k] (freeObj X).V →ₗ[k] W.V :=
  let G : Dual k H →ₗ[k] A.V ⊗[k] X.V →ₗ[k] W.V :=
    { toFun := fun f => contractRight W f ∘ₗ (ν (regCoord k H)).1 ∘ₗ
        (TensorProduct.mk k (regCoord k H).V X.V (regCoordEquiv k H 1)).lTensor A.V
      map_add' := fun f f' => by
        ext
        simp [contractRight, LinearMap.add_comp, LinearMap.lTensor_add]
      map_smul' := fun r f => by
        ext
        simp [contractRight, LinearMap.smul_comp, LinearMap.lTensor_smul] }
  TensorProduct.lift G ∘ₗ
    (dualCoord k H).symm.toLinearMap.rTensor (A.V ⊗[k] X.V) ∘ₗ
    (TensorProduct.leftComm k A.V _ X.V).toLinearMap

/-- The induced map on a pure tensor. -/
theorem descLin_tmul (a : A.V) (f : Dual k H) (x : X.V) :
    descLin ν (a ⊗ₜ[k] freeTmul X f x) = contractRight W f
      ((ν (regCoord k H)).1 (a ⊗ₜ[k] (regCoordEquiv k H 1 ⊗ₜ[k] x))) := by
  simp [descLin, freeTmul]
  rfl

variable (hν : ∀ {Z Z' : FDRep k H} (φ : Z ⟶ Z'), A ◁ φ ▷ X ≫ ν Z' = ν Z ≫ W ◁ φ)
include hν

/-- A natural family is determined by its member at the regular representation. -/
theorem natural_apply (Z : FDRep k H) (a : A.V) (z : Z.V) (x : X.V) :
    (ν Z).1 (a ⊗ₜ[k] (z ⊗ₜ[k] x)) = (orbitHom Z z).1.lTensor W.V
      ((ν (regCoord k H)).1 (a ⊗ₜ[k] (regCoordEquiv k H 1 ⊗ₜ[k] x))) := by
  have h := congr($(hν (orbitHom Z z)).1 (a ⊗ₜ[k] (regCoordEquiv k H 1 ⊗ₜ[k] x)))
  have e : (orbitHom Z z).1 (regCoordEquiv k H 1) = z := by
    rw [orbitHom_apply, map_one]; rfl
  refine Eq.trans ?_ h
  exact congrArg (fun y => (ν Z).1 (a ⊗ₜ[k] (y ⊗ₜ[k] x))) e.symm

/-- The contracted member at the regular representation, at a vector `y`. -/
theorem contractRight_natural (a : A.V) (y : H) (x : X.V) (f : Dual k H) :
    contractRight W f ((ν (regCoord k H)).1 (a ⊗ₜ[k] (regCoordEquiv k H y ⊗ₜ[k] x))) =
      descLin ν (a ⊗ₜ[k] freeTmul X (Hopf.translate k 1 y f) x) := by
  rw [natural_apply ν hν, contractRight_orbitHom, descLin_tmul]

/-- The two sides of the compatibility of the induced map with the actions agree at `f (c * ·)`,
summed over a coproduct. -/
theorem sum_descLin_translate (a : A.V) (x : X.V) (h : H) (f : Dual k H) :
    ∑ i ∈ (ℛ k h).index, descLin ν (tensorRep A.ρ (restrictObj (freeObj X)).ρ ((ℛ k h).left i)
        (a ⊗ₜ[k] freeTmul X (Hopf.translate k ((ℛ k h).right i) 1 f) x)) =
      ∑ i ∈ (ℛ k h).index, W.ρ ((ℛ k h).left i)
        (descLin ν (a ⊗ₜ[k] freeTmul X (Hopf.translate k ((ℛ k h).right i) 1 f) x)) := by
  -- `p ⊗ (q ⊗ r) ↦ g (p a ⊗ q (f (r * ·) ⊗ x))`
  let F : H ⊗[k] (H ⊗[k] H) →ₗ[k] W.V :=
    descLin ν ∘ₗ TensorProduct.map (A.ρ.toLinearMap.flip a)
      (TensorProduct.lift ((((freeObj X).ρ.toLinearMap ∘ₗ inr k H)).compl₂
        ((freeTmul X).flip x ∘ₗ
          ({ toFun := fun c => Hopf.translate k c 1 f
             map_add' := fun c c' => by ext y; simp [add_mul]
             map_smul' := fun r c => by ext y; simp } : H →ₗ[k] Dual k H))))
  have hF : ∀ p q r, F (p ⊗ₜ[k] (q ⊗ₜ[k] r)) = descLin ν (A.ρ p a ⊗ₜ[k]
      (freeObj X).ρ (inr k H q) (freeTmul X (Hopf.translate k r 1 f) x)) := fun _ _ _ => rfl
  calc _ = F ((TensorProduct.assoc k H H H)
        (Coalgebra.comul.rTensor H (Coalgebra.comul h))) := by
        conv_rhs => rw [← (ℛ k h).eq]
        rw [map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [LinearMap.rTensor_tmul, ← (ℛ k ((ℛ k h).left i)).eq, sum_tmul, map_sum, map_sum,
          tensorRep_eq_sum, LinearMap.sum_apply, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [TensorProduct.assoc_tmul, hF]
        rfl
    _ = F (Coalgebra.comul.lTensor H (Coalgebra.comul h)) := by
        rw [Coalgebra.coassoc_apply]
    _ = ∑ i ∈ (ℛ k h).index, ∑ j ∈ (ℛ k ((ℛ k h).right i)).index,
          descLin ν (A.ρ ((ℛ k h).left i) a ⊗ₜ[k]
            freeTmul X (Hopf.translate k 1 ((ℛ k ((ℛ k h).right i)).left j) f)
              (X.ρ ((ℛ k ((ℛ k h).right i)).right j) x)) := by
        conv_lhs => rw [← (ℛ k h).eq]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [LinearMap.lTensor_tmul, ← (ℛ k ((ℛ k h).right i)).eq, tmul_sum, map_sum]
        simp only [hF]
        rw [← map_sum, ← tmul_sum, sum_freeTmul_translate, tmul_sum, map_sum]
    _ = contractRight W f ((ν (regCoord k H)).1 ((A ⊗ (regCoord k H ⊗ X)).ρ h
          (a ⊗ₜ[k] (regCoordEquiv k H 1 ⊗ₜ[k] x)))) := by
        change _ = contractRight W f ((ν (regCoord k H)).1 (tensorRep A.ρ
          (tensorRep (regCoord k H).ρ X.ρ) h (a ⊗ₜ[k] (regCoordEquiv k H 1 ⊗ₜ[k] x))))
        rw [tensorRep_eq_sum, LinearMap.sum_apply, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [TensorProduct.map_tmul, tensorRep_eq_sum, LinearMap.sum_apply, tmul_sum, map_sum,
          map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [TensorProduct.map_tmul, regCoord_apply, mul_one, contractRight_natural ν hν]
    _ = contractRight W f (tensorRep W.ρ (regCoord k H).ρ h
          ((ν (regCoord k H)).1 (a ⊗ₜ[k] (regCoordEquiv k H 1 ⊗ₜ[k] x)))) :=
        congrArg (contractRight W f) (IsRepHom.apply (ν (regCoord k H)).2 h _)
    _ = _ := by
        rw [contractRight_tensorRep]
        exact Finset.sum_congr rfl fun i _ =>
          congrArg (W.ρ ((ℛ k h).left i)) (descLin_tmul ν a _ x).symm

/-- The induced map commutes with the actions of `H`. -/
theorem isRepHom_descLin :
    IsRepHom (tensorRep A.ρ (restrictObj (freeObj X)).ρ) W.ρ (descLin ν) := by
  intro h₀
  refine TensorProduct.ext' fun a t => ?_
  have key : (descLin ν ∘ₗ tensorRep A.ρ (restrictObj (freeObj X)).ρ h₀) ∘ₗ
      TensorProduct.mk k A.V (freeObj X).V a =
      (W.ρ h₀ ∘ₗ descLin ν) ∘ₗ TensorProduct.mk k A.V (freeObj X).V a := by
    refine freeObj_ext fun f x => ?_
    let m : Dual k H →ₗ[k] A.V ⊗[k] (freeObj X).V :=
      TensorProduct.mk k A.V (freeObj X).V a ∘ₗ (freeTmul X).flip x
    exact congr($(ext_of_sum_translate
      (B := ((tensorRep A.ρ (restrictObj (freeObj X)).ρ).toLinearMap.compl₂ m).compr₂ (descLin ν))
      (B' := W.ρ.toLinearMap.compl₂ (descLin ν ∘ₗ m))
      fun h f => sum_descLin_translate ν hν a x h f) h₀ f)
  exact LinearMap.congr_fun key t

/-- The morphism induced by a natural family. -/
def desc : A ⊗ restrictObj (freeObj X) ⟶ W :=
  ⟨descLin ν, FDRep.mem_intertwiners (isRepHom_descLin ν hν)⟩

/-- The induced morphism factors the family. -/
theorem freeUThen_desc (Z : FDRep k H) : freeUThen X Z (desc ν hν) = ν Z := by
  refine FDRep.hom_ext (TensorProduct.ext' fun a t => ?_)
  induction t using TensorProduct.induction_on with
  | zero => simp only [tmul_zero, map_zero]
  | add s t hs ht => simp only [tmul_add, map_add, hs, ht]
  | tmul z x =>
    rw [natural_apply ν hν, freeUThen_tmul]
    conv_rhs => rw [← sum_contractRight W ((ν (regCoord k H)).1
      (a ⊗ₜ[k] (regCoordEquiv k H 1 ⊗ₜ[k] x))), map_sum]
    exact Finset.sum_congr rfl fun i _ => congrArg₂ (· ⊗ₜ[k] ·)
      (descLin_tmul ν a _ x) (orbitHom_apply Z z _).symm

end Desc

variable (X)

/-- `T X = D(H) ⊗_H X` is a conjugation coend of `X` for the reversed tensor product: the coend
of `Y ↦ Y ⊗ X ⊗ Y^∨`. -/
def freeConjCoend : ConjCoend (MonoidalOpposite.mop X) where
  T := MonoidalOpposite.mop (restrictObj (freeObj X))
  u Z := Quiver.Hom.mop (freeU X Z.unmop)
  u_natural f := Quiver.Hom.unmop_inj (freeU_natural X f.unmop)
  hom_ext _ _ h := Quiver.Hom.unmop_inj
    (freeU_hom_ext fun Z => congrArg Quiver.Hom.unmop (h (MonoidalOpposite.mop Z)))
  exists_desc ν hν :=
    ⟨Quiver.Hom.mop (desc (fun Z => (ν (MonoidalOpposite.mop Z)).unmop)
        fun φ => congrArg Quiver.Hom.unmop (hν (Quiver.Hom.mop φ))),
      fun Z => Quiver.Hom.unmop_inj (freeUThen_desc (fun Z => (ν (MonoidalOpposite.mop Z)).unmop)
        (fun φ => congrArg Quiver.Hom.unmop (hν (Quiver.Hom.mop φ))) Z.unmop)⟩

end DoubleCenter

end Hopf
