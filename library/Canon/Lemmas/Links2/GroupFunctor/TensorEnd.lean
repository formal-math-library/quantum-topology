/-
The tensor product of endomorphisms after a base change.
-/
import Canon.Lemmas.Links2.GroupFunctor.PointAction

/-!
# Tensor products after a base change

Let `V` and `W` be modules over a commutative ring `k` and `R` a commutative `k`-algebra.  The
`R`-module `R ⊗ (V ⊗ W)` is the tensor product of `R ⊗ V` and `R ⊗ W` over `R`.

* `Published2.GroupFunctor.baseMul x y`: the tensor product of `x` in `R ⊗ V` and `y` in `R ⊗ W`,
  as an element of `R ⊗ (V ⊗ W)`.
* `Published2.GroupFunctor.tensorEnd a b`: actions of a monoid on `R ⊗ V` and on `R ⊗ W` give one
  on `R ⊗ (V ⊗ W)`.
-/

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace Published2.GroupFunctor

variable {k : Type u} [CommRing k] {V W U : Type u} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
  {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- The tensor product over `R` of an element of `R ⊗ V` and an element of `R ⊗ W`, as an element
of `R ⊗ (V ⊗ W)`. -/
def baseMul : R ⊗[k] V →ₗ[R] R ⊗[k] W →ₗ[R] R ⊗[k] (V ⊗[k] W) :=
  (TensorProduct.mk R (R ⊗[k] V) (R ⊗[k] W)).compr₂
    (AlgebraTensorModule.distribBaseChange k R V W).symm.toLinearMap

theorem baseMul_tmul (r s : R) (v : V) (w : W) :
    baseMul (r ⊗ₜ[k] v) (s ⊗ₜ[k] w) = (r * s) ⊗ₜ (v ⊗ₜ w) :=
  AlgebraTensorModule.distribBaseChange_symm_tmul ..

/-- Linear maps out of `R ⊗ (V ⊗ W)` are equal when they agree on the products of elements. -/
theorem hom_ext_baseMul {M : Type*} [AddCommGroup M] [Module R M]
    {f g : R ⊗[k] (V ⊗[k] W) →ₗ[R] M} (h : ∀ (x : R ⊗[k] V) (y : R ⊗[k] W),
      f (baseMul x y) = g (baseMul x y)) : f = g := by
  refine hom_ext_one_tmul fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => rw [tmul_zero, map_zero, map_zero]
  | tmul v w =>
    have h' := h (1 ⊗ₜ v) (1 ⊗ₜ w)
    rwa [baseMul_tmul, one_mul] at h'
  | add x y hx hy => rw [tmul_add, map_add, map_add, hx, hy]

/-- A map of algebras commutes with the products of elements. -/
theorem rTensor_baseMul (φ : R →ₐ[k] S) (x : R ⊗[k] V) (y : R ⊗[k] W) :
    φ.toLinearMap.rTensor (V ⊗[k] W) (baseMul x y) =
      baseMul (φ.toLinearMap.rTensor V x) (φ.toLinearMap.rTensor W y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul r v =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul s w =>
      rw [baseMul_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        baseMul_tmul]
      exact congrArg (· ⊗ₜ (v ⊗ₜ w)) (map_mul φ r s)

/-- The base change of a tensor product of linear maps, on a product of elements. -/
theorem baseChange_map_baseMul {V' W' : Type u} [AddCommGroup V'] [Module k V'] [AddCommGroup W']
    [Module k W'] (f : V →ₗ[k] V') (g : W →ₗ[k] W') (x : R ⊗[k] V) (y : R ⊗[k] W) :
    (TensorProduct.map f g).baseChange R (baseMul x y) =
      baseMul (f.baseChange R x) (g.baseChange R y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul r v =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul s w => simp only [baseMul_tmul, LinearMap.baseChange_tmul, map_tmul]

theorem baseChange_comm_baseMul (x : R ⊗[k] V) (y : R ⊗[k] W) :
    (TensorProduct.comm k V W).toLinearMap.baseChange R (baseMul x y) = baseMul y x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul r v =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
    | tmul s w => simp only [baseMul_tmul, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
        comm_tmul, mul_comm]

theorem baseChange_assoc_baseMul (x : R ⊗[k] V) (y : R ⊗[k] W) (z : R ⊗[k] U) :
    (TensorProduct.assoc k V W U).toLinearMap.baseChange R (baseMul (baseMul x y) z) =
      baseMul x (baseMul y z) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul r v =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
    | tmul s w =>
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add z z' hz hz' => simp only [map_add, hz, hz']
      | tmul t u => simp only [baseMul_tmul, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
          assoc_tmul, mul_assoc]

theorem baseChange_lid_baseMul (x : R ⊗[k] k) (y : R ⊗[k] W) :
    (TensorProduct.lid k W).toLinearMap.baseChange R (baseMul x y) =
      AlgebraTensorModule.rid k R R x • y := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, zero_smul]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, add_smul, hx, hx']
  | tmul r c =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]
    | add y y' hy hy' => simp only [map_add, smul_add, hy, hy']
    | tmul s w =>
      rw [baseMul_tmul, LinearMap.baseChange_tmul, LinearEquiv.coe_coe, lid_tmul,
        AlgebraTensorModule.rid_tmul, smul_assoc, smul_tmul', smul_eq_mul, tmul_smul]

theorem baseChange_rid_baseMul (x : R ⊗[k] V) (y : R ⊗[k] k) :
    (TensorProduct.rid k V).toLinearMap.baseChange R (baseMul x y) =
      AlgebraTensorModule.rid k R R y • x := by
  have h : (TensorProduct.rid k V).toLinearMap =
      (TensorProduct.lid k V).toLinearMap ∘ₗ (TensorProduct.comm k V k).toLinearMap :=
    TensorProduct.ext' fun _ _ => rfl
  rw [h, LinearMap.baseChange_comp, LinearMap.comp_apply, baseChange_comm_baseMul,
    baseChange_lid_baseMul]

/-- The tensor product of an endomorphism of `R ⊗ V` and an endomorphism of `R ⊗ W`, as an
endomorphism of `R ⊗ (V ⊗ W)`. -/
def endMul (f : Module.End R (R ⊗[k] V)) (g : Module.End R (R ⊗[k] W)) :
    Module.End R (R ⊗[k] (V ⊗[k] W)) :=
  (AlgebraTensorModule.distribBaseChange k R V W).symm.toLinearMap ∘ₗ
    TensorProduct.map f g ∘ₗ (AlgebraTensorModule.distribBaseChange k R V W).toLinearMap

theorem endMul_baseMul (f : Module.End R (R ⊗[k] V)) (g : Module.End R (R ⊗[k] W))
    (x : R ⊗[k] V) (y : R ⊗[k] W) : endMul f g (baseMul x y) = baseMul (f x) (g y) :=
  congrArg (fun t => (AlgebraTensorModule.distribBaseChange k R V W).symm (TensorProduct.map f g t))
    ((AlgebraTensorModule.distribBaseChange k R V W).apply_symm_apply (x ⊗ₜ[R] y))

/-- The tensor product of two maps that commute with endomorphisms commutes with their tensor
products. -/
theorem endMul_comp_map {V' W' : Type u} [AddCommGroup V'] [Module k V'] [AddCommGroup W']
    [Module k W'] {f : V →ₗ[k] V'} {g : W →ₗ[k] W'} {a : Module.End R (R ⊗[k] V)}
    {a' : Module.End R (R ⊗[k] V')} {b : Module.End R (R ⊗[k] W)} {b' : Module.End R (R ⊗[k] W')}
    (hf : a' ∘ₗ f.baseChange R = f.baseChange R ∘ₗ a)
    (hg : b' ∘ₗ g.baseChange R = g.baseChange R ∘ₗ b) :
    endMul a' b' ∘ₗ (TensorProduct.map f g).baseChange R =
      (TensorProduct.map f g).baseChange R ∘ₗ endMul a b := hom_ext_baseMul fun x y => by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, baseChange_map_baseMul, endMul_baseMul,
    endMul_baseMul, baseChange_map_baseMul]
  exact congrArg₂ (fun x y => baseMul x y) (LinearMap.congr_fun hf x) (LinearMap.congr_fun hg y)

theorem endMul_comp_comm (a : Module.End R (R ⊗[k] V)) (b : Module.End R (R ⊗[k] W)) :
    endMul b a ∘ₗ (TensorProduct.comm k V W).toLinearMap.baseChange R =
      (TensorProduct.comm k V W).toLinearMap.baseChange R ∘ₗ endMul a b :=
  hom_ext_baseMul fun x y => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, baseChange_comm_baseMul, endMul_baseMul,
      endMul_baseMul, baseChange_comm_baseMul]

theorem endMul_comp_assoc (a : Module.End R (R ⊗[k] V)) (b : Module.End R (R ⊗[k] W))
    (c : Module.End R (R ⊗[k] U)) :
    endMul a (endMul b c) ∘ₗ (TensorProduct.assoc k V W U).toLinearMap.baseChange R =
      (TensorProduct.assoc k V W U).toLinearMap.baseChange R ∘ₗ endMul (endMul a b) c :=
  hom_ext_baseMul fun t z => by
    suffices h : (endMul a (endMul b c) ∘ₗ (TensorProduct.assoc k V W U).toLinearMap.baseChange R) ∘ₗ
        baseMul.flip z = ((TensorProduct.assoc k V W U).toLinearMap.baseChange R ∘ₗ
          endMul (endMul a b) c) ∘ₗ baseMul.flip z from LinearMap.congr_fun h t
    refine hom_ext_baseMul fun x y => ?_
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, baseChange_assoc_baseMul, endMul_baseMul]

theorem comp_lid (b : Module.End R (R ⊗[k] W)) :
    b ∘ₗ (TensorProduct.lid k W).toLinearMap.baseChange R =
      (TensorProduct.lid k W).toLinearMap.baseChange R ∘ₗ endMul 1 b :=
  hom_ext_baseMul fun x y => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, endMul_baseMul, baseChange_lid_baseMul,
      baseChange_lid_baseMul, map_smul, Module.End.one_apply]

theorem comp_rid (a : Module.End R (R ⊗[k] V)) :
    a ∘ₗ (TensorProduct.rid k V).toLinearMap.baseChange R =
      (TensorProduct.rid k V).toLinearMap.baseChange R ∘ₗ endMul a 1 :=
  hom_ext_baseMul fun x y => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, endMul_baseMul, baseChange_rid_baseMul,
      baseChange_rid_baseMul, map_smul, Module.End.one_apply]

/-- Actions of a monoid on `R ⊗ V` and on `R ⊗ W` give an action on `R ⊗ (V ⊗ W)`. -/
def tensorEnd {M : Type*} [Monoid M] (a : M →* Module.End R (R ⊗[k] V))
    (b : M →* Module.End R (R ⊗[k] W)) : M →* Module.End R (R ⊗[k] (V ⊗[k] W)) where
  toFun m := endMul (a m) (b m)
  map_one' := hom_ext_baseMul fun x y => by rw [endMul_baseMul, map_one, map_one]; rfl
  map_mul' m m' := hom_ext_baseMul fun x y => by
    rw [endMul_baseMul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      Module.End.mul_apply, endMul_baseMul, endMul_baseMul]

theorem tensorEnd_baseMul {M : Type*} [Monoid M] (a : M →* Module.End R (R ⊗[k] V))
    (b : M →* Module.End R (R ⊗[k] W)) (m : M) (x : R ⊗[k] V) (y : R ⊗[k] W) :
    tensorEnd a b m (baseMul x y) = baseMul (a m x) (b m y) :=
  endMul_baseMul ..

end Published2.GroupFunctor
