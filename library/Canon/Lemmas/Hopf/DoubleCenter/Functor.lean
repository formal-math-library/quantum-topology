/-
Representations of the Drinfeld double and objects of the centre of the category of
representations.
-/
import Canon.Lemmas.Center.LaxHalfBraiding
import Canon.Lemmas.Hopf.DoubleCenter.HalfMap
import Canon.Lemmas.Hopf.DoubleCenter.Regular
import Canon.Lemmas.Hopf.FDRepDual

/-!
# The centre of the representations of `H` and the representations of `D(H)`

Let `H` be a finite-dimensional Hopf algebra over a field `k`. A representation `M` of the
Drinfeld double restricts to a representation of `H`, and the maps
`x ⊗ v ↦ ∑ eⁱ v ⊗ eᵢ x` are the inverses of a half-braiding on the restriction. Conversely the
inverse half-braiding at the regular representation of `H` determines an action of the linear
forms, and with it an action of the double.

## Main definitions

* `Hopf.DoubleCenter.toCenterObj M`, `Hopf.DoubleCenter.ofCenterObj Z`: the two constructions.
* `Hopf.DoubleCenter.toCenter`, `Hopf.DoubleCenter.ofCenter`: the two functors, the identity on
  linear maps.

## Main results

* `Hopf.DoubleCenter.toCenterObj_ofCenterObj`, `Hopf.DoubleCenter.ofCenterObj_toCenterObj`: the
  two constructions are inverse to each other on the nose.
-/

noncomputable section

namespace Hopf

namespace DoubleCenter

universe u v

open CategoryTheory MonoidalCategory TensorProduct FDRep DrinfeldDouble

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The restriction of a representation of the double to `H`. -/
abbrev restrictObj (M : FDRep k (DrinfeldDouble k H)) : FDRep k H where
  V := M.V
  ρ := M.ρ.comp (inrAlgHom k H)

/-- The action of the linear forms in a representation of the double. -/
def formRep (M : FDRep k (DrinfeldDouble k H)) : Dual k H →ₐ[k] Module.End k M.V :=
  M.ρ.comp (inlAlgHom k H)

/-- The inverse half-braiding of a representation of the double at `X`, as an isomorphism
`X ⊗ M ≅ M ⊗ X`. -/
def halfIso (M : FDRep k (DrinfeldDouble k H)) (X : FDRep k H) :
    X ⊗ restrictObj M ≅ restrictObj M ⊗ X :=
  FDRep.isoOfLinearEquiv (halfEquiv (formRep M) X.ρ) (isRepHom_halfMap X.ρ (crossed_comp M.ρ))

/-- The inverse half-braiding at a tensor product is the composite at the factors. -/
theorem halfIso_tensor (M : FDRep k (DrinfeldDouble k H)) (X Y : FDRep k H) :
    (halfIso M (X ⊗ Y)).hom = (α_ X Y (restrictObj M)).hom ≫ X ◁ (halfIso M Y).hom ≫
      (α_ X (restrictObj M) Y).inv ≫ (halfIso M X).hom ▷ Y ≫
        (α_ (restrictObj M) X Y).hom := by
  refine FDRep.hom_ext (TensorProduct.ext_threefold fun x y v => ?_)
  exact halfMap_tensorRep_tmul (formRep M) X.ρ Y.ρ x y v

/-- The half-braiding on the restriction of a representation of the double. -/
def halfBraiding (M : FDRep k (DrinfeldDouble k H)) : HalfBraiding (restrictObj M) where
  β X := (halfIso M X).symm
  monoidal X Y := by
    rw [Iso.symm_hom, ← cancel_epi (halfIso M (X ⊗ Y)).hom, Iso.hom_inv_id, halfIso_tensor]
    simp
  naturality {X Y} f := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    refine FDRep.hom_ext ?_
    exact (halfMap_natural (formRep M) X.ρ f.2).symm

/-- The object of the centre given by a representation of the double. -/
def toCenterObj (M : FDRep k (DrinfeldDouble k H)) : Center (FDRep k H) :=
  ⟨restrictObj M, halfBraiding M⟩

section OfCenter

variable (Z : Center (FDRep k H))

/-- The inverse half-braiding of an object of the centre at `X`, as a linear map. -/
def invMap (X : FDRep k H) : X.V ⊗[k] Z.1.V →ₗ[k] Z.1.V ⊗[k] X.V :=
  (Z.2.β X).inv.1

/-- The linear map that contracts the regular leg with a linear form. -/
def contract (f : Dual k H) : Z.1.V ⊗[k] (regCoord k H).V →ₗ[k] Z.1.V :=
  (TensorProduct.rid k Z.1.V).toLinearMap ∘ₗ
    (Dual.linearEquiv k H f ∘ₗ (regCoordEquiv k H).symm.toLinearMap).lTensor Z.1.V

/-- The action of a linear form determined by a half-braiding: contract the inverse
half-braiding at the regular representation, evaluated at `1`. -/
def formLin : Dual k H →ₗ[k] Module.End k Z.1.V where
  toFun f := contract Z f ∘ₗ invMap Z (regCoord k H) ∘ₗ
    TensorProduct.mk k _ _ (regCoordEquiv k H 1)
  map_add' f g := by
    ext v
    simp [contract, LinearMap.add_comp, LinearMap.lTensor_add]
  map_smul' r f := by
    ext v
    simp [contract, LinearMap.smul_comp, LinearMap.lTensor_smul]

/-- An element of a tensor product with the regular representation in coordinates. -/
theorem sum_contract (t : Z.1.V ⊗[k] (regCoord k H).V) :
    ∑ i, contract Z (basisForm k H i) t ⊗ₜ[k] regCoordEquiv k H (basisVec k H i) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, add_tmul, Finset.sum_add_distrib, hs, ht]
  | tmul v y =>
    obtain ⟨y, rfl⟩ := (regCoordEquiv k H).surjective y
    conv_rhs => rw [← sum_basisForm_smul_basisVec (k := k) y]
    simp only [contract, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, TensorProduct.rid_tmul, map_sum, map_smul, tmul_sum,
      tmul_smul, smul_tmul']
    rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- The inverse half-braiding at any representation in terms of the action of the linear
forms. -/
theorem invMap_tmul (X : FDRep k H) (x : X.V) (v : Z.1.V) :
    invMap Z X (x ⊗ₜ[k] v) =
      ∑ i, formLin Z (basisForm k H i) v ⊗ₜ[k] X.ρ (basisVec k H i) x := by
  have hn : orbitHom X x ▷ Z.1 ≫ (Z.2.β X).inv =
      (Z.2.β (regCoord k H)).inv ≫ Z.1 ◁ orbitHom X x := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (Z.2.naturality (orbitHom X x)).symm
  have h2 := LinearMap.congr_fun (congrArg Subtype.val hn) (regCoordEquiv k H 1 ⊗ₜ[k] v)
  rw [FDRep.comp_val, FDRep.comp_val, FDRep.whiskerRight_val, FDRep.whiskerLeft_val,
    LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply] at h2
  rw [orbitHom_apply, map_one] at h2
  refine h2.trans ?_
  conv_lhs => rw [← sum_contract Z ((Z.2.β (regCoord k H)).inv.1 (regCoordEquiv k H 1 ⊗ₜ[k] v))]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (_ ⊗ₜ[k] ·) (orbitHom_apply X x (basisVec k H i))

/-- The action determined by a half-braiding is unital. -/
theorem formLin_one : formLin Z 1 = 1 := by
  refine LinearMap.ext fun v => ?_
  have h : (Z.2.β (𝟙_ (FDRep k H))).inv = (λ_ Z.1).hom ≫ (ρ_ Z.1).inv := by
    have hh := HalfBraiding.β_unit_hom Z.2
    rw [← cancel_epi (Z.2.β (𝟙_ (FDRep k H))).hom, Iso.hom_inv_id, hh]
    simp
  have h1 : invMap Z (𝟙_ (FDRep k H)) ((1 : k) ⊗ₜ[k] v) = v ⊗ₜ[k] (1 : k) := by
    rw [invMap, h, FDRep.comp_val, FDRep.leftUnitor_hom_val, FDRep.rightUnitor_inv_val]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact (TensorProduct.rid k Z.1.V).symm_apply_eq.mpr (by simp)
  rw [invMap_tmul] at h1
  have h2 := congr(TensorProduct.rid k Z.1.V $h1)
  have hone : ∑ i, Coalgebra.counit (R := k) (basisVec k H i) • basisForm k H i =
      (1 : Dual k H) :=
    (Finset.sum_congr rfl fun i _ => by rw [Dual.one_apply]).trans
      (sum_apply_smul_basisForm (k := k) (1 : Dual k H))
  rw [← hone]
  simp only [map_sum, TensorProduct.rid_tmul, one_smul] at h2
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.one_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h2
  congr 1
  exact ((trivialRep_apply (R := k) (basisVec k H i) (1 : k)).trans (mul_one _)).symm

set_option backward.isDefEq.respectTransparency.types false in
/-- The action determined by a half-braiding is multiplicative. -/
theorem formLin_mul (f g : Dual k H) : formLin Z (f * g) = formLin Z f * formLin Z g := by
  refine LinearMap.ext fun v => ?_
  have hm : (Z.2.β (regCoord k H ⊗ regCoord k H)).inv =
      (α_ (regCoord k H) (regCoord k H) Z.1).hom ≫ regCoord k H ◁ (Z.2.β (regCoord k H)).inv ≫
        (α_ (regCoord k H) Z.1 (regCoord k H)).inv ≫
          (Z.2.β (regCoord k H)).inv ▷ regCoord k H ≫
            (α_ Z.1 (regCoord k H) (regCoord k H)).hom := by
    have hh := Z.2.monoidal (regCoord k H) (regCoord k H)
    rw [← cancel_epi (Z.2.β (regCoord k H ⊗ regCoord k H)).hom, Iso.hom_inv_id, hh]
    simp
  have h1 := invMap_tmul Z (regCoord k H ⊗ regCoord k H)
    (regCoordEquiv k H 1 ⊗ₜ[k] regCoordEquiv k H 1) v
  have h2 : invMap Z (regCoord k H ⊗ regCoord k H)
      ((regCoordEquiv k H 1 ⊗ₜ[k] regCoordEquiv k H 1) ⊗ₜ[k] v) =
      ∑ i, ∑ j, formLin Z (basisForm k H i) (formLin Z (basisForm k H j) v) ⊗ₜ[k]
        (regCoordEquiv k H (basisVec k H i) ⊗ₜ[k] regCoordEquiv k H (basisVec k H j)) := by
    refine (LinearMap.congr_fun (congrArg Subtype.val hm) _).trans ?_
    change TensorProduct.assoc k Z.1.V (regCoord k H).V (regCoord k H).V
      ((invMap Z (regCoord k H)).rTensor (regCoord k H).V
        ((TensorProduct.assoc k (regCoord k H).V Z.1.V (regCoord k H).V).symm
          ((invMap Z (regCoord k H)).lTensor (regCoord k H).V
            (regCoordEquiv k H 1 ⊗ₜ[k] (regCoordEquiv k H 1 ⊗ₜ[k] v))))) = _
    rw [LinearMap.lTensor_tmul]
    rw [invMap_tmul Z (regCoord k H) (regCoordEquiv k H 1) v, TensorProduct.tmul_sum, map_sum,
      map_sum, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) Finset.sum_comm
    rw [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
      invMap_tmul Z (regCoord k H) (regCoordEquiv k H 1), TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.assoc_tmul, regCoord_apply, regCoord_apply, mul_one, mul_one]
  rw [h2] at h1
  have hM := sum_sum_tmul_mul (k := k) (H := H) (LinearMap.applyₗ v ∘ₗ formLin Z)
    (TensorProduct.map (regCoordEquiv k H).toLinearMap (regCoordEquiv k H).toLinearMap)
  have h3 : ∀ i, (regCoord k H ⊗ regCoord k H).ρ (basisVec k H i)
      (regCoordEquiv k H 1 ⊗ₜ[k] regCoordEquiv k H 1) =
      TensorProduct.map (regCoordEquiv k H).toLinearMap (regCoordEquiv k H).toLinearMap
        (Coalgebra.comul (basisVec k H i)) := fun i =>
    (orbitHom_apply (regCoord k H ⊗ regCoord k H)
      (regCoordEquiv k H 1 ⊗ₜ[k] regCoordEquiv k H 1) (basisVec k H i)).symm.trans
      (regCoordComul_apply k (basisVec k H i))
  simp only [h3] at h1
  have h4 := h1.trans hM.symm
  -- contract the two regular legs with `f` and `g`
  have h5 := congr(TensorProduct.rid k Z.1.V ((LinearMap.mul' k k ∘ₗ TensorProduct.map
    (Dual.linearEquiv k H f ∘ₗ (regCoordEquiv k H).symm.toLinearMap)
    (Dual.linearEquiv k H g ∘ₗ (regCoordEquiv k H).symm.toLinearMap)).lTensor Z.1.V $h4))
  simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.mul'_apply,
    TensorProduct.rid_tmul, LinearMap.applyₗ_apply_apply] at h5
  have hf : ∑ i, f (basisVec k H i) • basisForm k H i = f := sum_apply_smul_basisForm f
  have hg : ∑ i, g (basisVec k H i) • basisForm k H i = g := sum_apply_smul_basisForm g
  conv_lhs => rw [← hf, ← hg]
  conv_rhs => rw [← hf, ← hg]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, Finset.smul_sum, smul_smul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Eq.trans ?_ (h5.symm.trans ?_)
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (· • _) (mul_comm _ _)
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (· • _) (mul_comm _ _)

/-- The action of the linear forms determined by a half-braiding. -/
def formHom : Dual k H →ₐ[k] Module.End k Z.1.V :=
  AlgHom.ofLinearMap (formLin Z) (formLin_one Z) (formLin_mul Z)

/-- The inverse half-braiding is the map of the action of the linear forms. -/
theorem invMap_eq_halfMap (X : FDRep k H) : invMap Z X = halfMap (formHom Z) X.ρ :=
  TensorProduct.ext' fun x v => by
    rw [halfMap_tmul]
    exact invMap_tmul Z X x v

/-- The two actions determined by an object of the centre are crossed. -/
theorem crossed_formHom : Crossed Z.1.ρ (formHom Z) :=
  crossed_of_isRepHom (regCoord k H).ρ (regCoordEquiv k H) (isRepHom_regCoordEquiv k H)
    (invMap_eq_halfMap Z (regCoord k H) ▸ (Z.2.β (regCoord k H)).inv.2)

/-- The representation of the double given by an object of the centre. -/
def ofCenterObj : FDRep k (DrinfeldDouble k H) where
  V := Z.1.V
  ρ := liftAlgHom Z.1.ρ (formHom Z) (crossed_formHom Z)

/-- The linear forms act in the representation of the double through the half-braiding. -/
theorem formRep_ofCenterObj : formRep (ofCenterObj Z) = formHom Z :=
  AlgHom.ext fun f => liftAlgHom_inl Z.1.ρ (formHom Z) (crossed_formHom Z) f

/-- `H` acts in the representation of the double as before. -/
theorem restrictObj_ofCenterObj : restrictObj (ofCenterObj Z) = Z.1 := by
  have h : (ofCenterObj Z).ρ.comp (inrAlgHom k H) = Z.1.ρ :=
    AlgHom.ext fun a => liftAlgHom_inr Z.1.ρ (formHom Z) (crossed_formHom Z) a
  unfold restrictObj
  rw [h]
  rfl

end OfCenter

/-- An action of the double is recovered from its object of the centre. -/
theorem formHom_toCenterObj (M : FDRep k (DrinfeldDouble k H)) :
    formHom (toCenterObj M) = formRep M := by
  refine AlgHom.ext fun f => LinearMap.ext fun v => ?_
  exact lid_halfMap_eq (φ := formRep M) (regCoord k H).ρ (regCoordEquiv k H)
    (isRepHom_regCoordEquiv k H) f v

/-- A representation of the double is recovered from its object of the centre. -/
theorem ofCenterObj_toCenterObj (M : FDRep k (DrinfeldDouble k H)) :
    ofCenterObj (toCenterObj M) = M := by
  have h : (ofCenterObj (toCenterObj M)).ρ = M.ρ := by
    refine algHom_ext' (fun a => ?_) (fun f => ?_)
    · exact liftAlgHom_inr _ _ (crossed_formHom (toCenterObj M)) a
    · exact (liftAlgHom_inl _ _ (crossed_formHom (toCenterObj M)) f).trans
        (congr($(formHom_toCenterObj M) f))
  unfold ofCenterObj at h ⊢
  obtain ⟨V, ρ⟩ := M
  congr

/-- A morphism of representations of the double as a morphism of representations of `H`. -/
def restrictMap {M N : FDRep k (DrinfeldDouble k H)} (f : M ⟶ N) :
    restrictObj M ⟶ restrictObj N :=
  ⟨f.1, FDRep.mem_intertwiners fun a => f.2 (inrAlgHom k H a)⟩

/-- Morphisms of representations of the double commute with the half-braidings. -/
def toCenterMap {M N : FDRep k (DrinfeldDouble k H)} (f : M ⟶ N) :
    toCenterObj M ⟶ toCenterObj N where
  f := restrictMap f
  comm X := by
    have h : X ◁ restrictMap f ≫ (halfIso N X).hom = (halfIso M X).hom ≫ restrictMap f ▷ X :=
      FDRep.hom_ext (halfMap_natural_left (formRep M) X.ρ (φ' := formRep N) (g := f.1)
        fun a => f.2 (inlAlgHom k H a))
    have h' : restrictMap f ▷ X ≫ (halfIso N X).inv = (halfIso M X).inv ≫ X ◁ restrictMap f := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact h.symm
    exact h'

/-- The functor from representations of the double to the centre. -/
@[simps]
def toCenter : FDRep k (DrinfeldDouble k H) ⥤ Center (FDRep k H) where
  obj := toCenterObj
  map := toCenterMap

/-- Morphisms of the centre commute with the actions of the linear forms. -/
theorem isRepHom_formHom {Z W : Center (FDRep k H)} (f : Z ⟶ W) :
    IsRepHom (formHom Z) (formHom W) f.f.1 := by
  have hc : (regCoord k H) ◁ f.f ≫ (W.2.β (regCoord k H)).inv =
      (Z.2.β (regCoord k H)).inv ≫ f.f ▷ regCoord k H := by
    rw [Iso.comp_inv_eq, Category.assoc, f.comm, Iso.inv_hom_id_assoc]
  intro g
  refine LinearMap.ext fun v => ?_
  have h := LinearMap.congr_fun (congrArg Subtype.val hc) (regCoordEquiv k H 1 ⊗ₜ[k] v)
  have hnat : ∀ t, contract W g (f.f.1.rTensor _ t) = f.f.1 (contract Z g t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul z y => simp [contract]
  exact (hnat _).symm.trans (congrArg (contract W g) h.symm)

/-- The morphism of representations of the double under a morphism of the centre. -/
def ofCenterMap {Z W : Center (FDRep k H)} (f : Z ⟶ W) : ofCenterObj Z ⟶ ofCenterObj W :=
  ⟨f.f.1, FDRep.mem_intertwiners fun z => LinearMap.ext fun v => by
    revert v
    refine induction_inl_mul_inr k H (p := fun z => ∀ v,
      f.f.1 ((ofCenterObj Z).ρ z v) = (ofCenterObj W).ρ z (f.f.1 v)) ?_ ?_ ?_ z
    · intro v
      rw [map_zero, map_zero]
      exact map_zero f.f.1
    · intro x y hx hy v
      rw [map_add, map_add]
      exact (map_add f.f.1 _ _).trans (congrArg₂ (· + ·) (hx v) (hy v))
    · intro g h v
      rw [map_mul, map_mul]
      change f.f.1 (liftAlgHom Z.1.ρ (formHom Z) (crossed_formHom Z) (inl k H g)
          (liftAlgHom Z.1.ρ (formHom Z) (crossed_formHom Z) (inr k H h) v)) =
        liftAlgHom W.1.ρ (formHom W) (crossed_formHom W) (inl k H g)
          (liftAlgHom W.1.ρ (formHom W) (crossed_formHom W) (inr k H h) (f.f.1 v))
      rw [liftAlgHom_inl, liftAlgHom_inr, liftAlgHom_inl, liftAlgHom_inr]
      exact ((isRepHom_formHom f).apply g _).trans
        (congrArg (formHom W g) (IsRepHom.apply f.f.2 h v))⟩

/-- The functor from the centre to representations of the double. -/
@[simps]
def ofCenter : Center (FDRep k H) ⥤ FDRep k (DrinfeldDouble k H) where
  obj := ofCenterObj
  map := ofCenterMap

/-- An object of the centre is recovered from its representation of the double. -/
theorem toCenterObj_ofCenterObj (Z : Center (FDRep k H)) :
    toCenterObj (ofCenterObj Z) = Z := by
  have hρ : (ofCenterObj Z).ρ.comp (inrAlgHom k H) = Z.1.ρ :=
    AlgHom.ext fun a => liftAlgHom_inr Z.1.ρ (formHom Z) (crossed_formHom Z) a
  have key : ∀ (X₀ : FDRep k H) (h : X₀ = Z.1) (b : HalfBraiding X₀),
      (∀ X, HEq (b.β X).inv.1 (invMap Z X)) → (⟨X₀, b⟩ : Center (FDRep k H)) = Z := by
    rintro X₀ rfl b hb
    have hβ : b.β = Z.2.β := funext fun X => by
      apply Iso.ext
      rw [← cancel_mono (Z.2.β X).inv, Iso.hom_inv_id,
        show (Z.2.β X).inv = (b.β X).inv from (FDRep.hom_ext (eq_of_heq (hb X))).symm,
        Iso.hom_inv_id]
    obtain ⟨β, _, _⟩ := b
    obtain ⟨X₀, β', _, _⟩ := Z
    cases hβ
    rfl
  refine key _ (restrictObj_ofCenterObj Z) _ fun X => heq_of_eq ?_
  change halfMap (formRep (ofCenterObj Z)) X.ρ = _
  rw [formRep_ofCenterObj]
  exact (invMap_eq_halfMap Z X).symm

end DoubleCenter

end Hopf
