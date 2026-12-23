/-
The action of the points of an affine group scheme on a comodule.
-/
import Canon.CharacterStack.Points
import Canon.Comodule.Category
import Canon.Lemmas.Links2.GroupFunctor.TensorEnd

/-!
# Points acting on a comodule

Let `H` be a commutative Hopf algebra over a field `k` and `M` a right comodule over `H`.  A linear
map `a : H → R` to a commutative `k`-algebra acts on `R ⊗ M`: it sends `1 ⊗ m` to `∑ a hᵢ ⊗ mᵢ` if
the coaction sends `m` to `∑ mᵢ ⊗ hᵢ`.

* `Published2.GroupFunctor.comodEnd M a`: this endomorphism.
* `Published2.GroupFunctor.comodHom M R`: the action of the points with values in `R`.
-/

universe u

open CategoryTheory TensorProduct AlgebraicGeometry

noncomputable section

namespace Published2.GroupFunctor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- The endomorphism of `R ⊗ M` by which a linear map `a : H → R` acts through the coaction. -/
def comodEnd (M : Comod.{u, u, u} k H) (a : H →ₗ[k] R) : Module.End R (R ⊗[k] M) :=
  LinearMap.liftBaseChange R ((TensorProduct.comm k M R).toLinearMap ∘ₗ a.lTensor M ∘ₗ M.coact)

theorem comodEnd_one_tmul (M : Comod.{u, u, u} k H) (a : H →ₗ[k] R) (m : M) :
    comodEnd M a (1 ⊗ₜ m) = TensorProduct.comm k M R (a.lTensor M (M.coact m)) :=
  (LinearMap.liftBaseChange_tmul ..).trans (one_smul _ _)

/-- Acting twice is acting with the product of the two maps. -/
theorem comodEnd_comm_lTensor (M : Comod.{u, u, u} k H) (a b : H →ₗ[k] R) (t : M ⊗[k] H) :
    comodEnd M a (TensorProduct.comm k M R (b.lTensor M t)) = TensorProduct.comm k M R
      ((LinearMap.mul' k R ∘ₗ TensorProduct.map a b).lTensor M
        (TensorProduct.assoc k M H H (M.coact.rTensor H t))) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m h =>
    have e : (b h ⊗ₜ[k] m : R ⊗[k] M) = b h • (1 ⊗ₜ m) := by
      rw [smul_tmul', smul_eq_mul, mul_one]
    rw [LinearMap.lTensor_tmul, comm_tmul, e, map_smul, comodEnd_one_tmul, LinearMap.rTensor_tmul]
    induction M.coact m using TensorProduct.induction_on with
    | zero => simp only [map_zero, zero_tmul, smul_zero]
    | add x y hx hy => simp only [map_add, add_tmul, smul_add, hx, hy]
    | tmul n h' =>
      simp only [LinearMap.lTensor_tmul, comm_tmul, assoc_tmul, LinearMap.comp_apply, map_tmul,
        LinearMap.mul'_apply, smul_tmul', smul_eq_mul, mul_comm]

/-- The action of the points of `Spec H` with values in `R` on a comodule. -/
def comodHom (M : Comod.{u, u, u} k H) (R : Type u) [CommRing R] [Algebra k R] :
    AffineGroup.Points k H R →* Module.End R (R ⊗[k] M) where
  toFun g := comodEnd M g.hom.toLinearMap
  map_one' := hom_ext_one_tmul fun m => by
    have h : (1 : AffineGroup.Points k H R).hom.toLinearMap =
        Algebra.linearMap k R ∘ₗ Coalgebra.counit := rfl
    rw [comodEnd_one_tmul, h, LinearMap.lTensor_comp, LinearMap.comp_apply, M.counit_apply,
      LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one, comm_tmul, Module.End.one_apply]
  map_mul' g h := hom_ext_one_tmul fun m => by
    have e : (g * h).hom.toLinearMap = (LinearMap.mul' k R ∘ₗ
        TensorProduct.map g.hom.toLinearMap h.hom.toLinearMap) ∘ₗ Coalgebra.comul := rfl
    rw [comodEnd_one_tmul, e, LinearMap.lTensor_comp, LinearMap.comp_apply, ← M.coassoc_apply,
      Module.End.mul_apply, comodEnd_one_tmul, comodEnd_comm_lTensor]

theorem comodHom_apply (M : Comod.{u, u, u} k H) (g : AffineGroup.Points k H R) (m : M) :
    comodHom M R g (1 ⊗ₜ m) = TensorProduct.comm k M R (g.hom.toLinearMap.lTensor M (M.coact m)) :=
  comodEnd_one_tmul ..

/-- The action of the points on a comodule is natural in the algebra. -/
theorem comodHom_map (M : Comod.{u, u, u} k H) (φ : R →ₐ[k] S) (g : AffineGroup.Points k H R)
    (m : M) : comodHom M S (AffineGroup.Points.map φ g) (1 ⊗ₜ m) =
      φ.toLinearMap.rTensor M (comodHom M R g (1 ⊗ₜ m)) := by
  have h : ∀ t : M ⊗[k] R, TensorProduct.comm k M S (φ.toLinearMap.lTensor M t) =
      φ.toLinearMap.rTensor M (TensorProduct.comm k M R t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m r => rfl
  have e : (AffineGroup.Points.map φ g).hom.toLinearMap = φ.toLinearMap ∘ₗ g.hom.toLinearMap := rfl
  rw [comodHom_apply, comodHom_apply, ← h, e, LinearMap.lTensor_comp, LinearMap.comp_apply]

/-- A morphism of comodules commutes with the actions of the points. -/
theorem comodHom_comp_baseChange {M N : Comod.{u, u, u} k H} (f : M ⟶ N)
    (g : AffineGroup.Points k H R) :
    comodHom N R g ∘ₗ f.1.baseChange R = f.1.baseChange R ∘ₗ comodHom M R g := by
  have h : ∀ t : M ⊗[k] H, TensorProduct.comm k N R
      (g.hom.toLinearMap.lTensor N (f.1.rTensor H t)) =
        f.1.baseChange R (TensorProduct.comm k M R (g.hom.toLinearMap.lTensor M t)) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m r => rfl
  refine hom_ext_one_tmul fun m => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul, comodHom_apply,
    comodHom_apply, ← h]
  exact congrArg _ (congrArg _ (LinearMap.congr_fun f.2 m))

/-- The points act on the unit comodule as the identity. -/
theorem comodHom_unitObj (g : AffineGroup.Points k H R) :
    comodHom (Comod.unitObj k H) R g = 1 := hom_ext_one_tmul fun (c : k) => by
  have h : (Comod.unitObj k H).coact c = c ⊗ₜ[k] (1 : H) := rfl
  rw [comodHom_apply, h, LinearMap.lTensor_tmul, comm_tmul, Module.End.one_apply]
  exact congrArg (· ⊗ₜ[k] c) (map_one g.hom)

/-- The points act on the tensor product of two comodules through both factors. -/
theorem comodHom_tensorObj (M N : Comod.{u, u, u} k H) (g : AffineGroup.Points k H R) :
    comodHom (Comod.tensorObj M N) R g = endMul (comodHom M R g) (comodHom N R g) := by
  refine hom_ext_one_tmul fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => rw [tmul_zero, map_zero, map_zero]
  | add x y hx hy => rw [tmul_add, map_add, map_add, hx, hy]
  | tmul m n =>
    have e : (1 : R) ⊗ₜ[k] (m ⊗ₜ[k] n) = baseMul (1 ⊗ₜ m) (1 ⊗ₜ n) := by
      rw [baseMul_tmul, one_mul]
    have h : ∀ (x : M ⊗[k] H) (y : N ⊗[k] H), TensorProduct.comm k (M ⊗[k] N) R
        (g.hom.toLinearMap.lTensor (M ⊗[k] N) (Comod.mulTensor k M N H (x ⊗ₜ[k] y))) =
          baseMul (TensorProduct.comm k M R (g.hom.toLinearMap.lTensor M x))
            (TensorProduct.comm k N R (g.hom.toLinearMap.lTensor N y)) := fun x y => by
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero, zero_tmul, LinearMap.zero_apply]
      | add x x' hx hx' => simp only [map_add, add_tmul, LinearMap.add_apply, hx, hx']
      | tmul m a =>
        induction y using TensorProduct.induction_on with
        | zero => simp only [map_zero, tmul_zero]
        | add y y' hy hy' => simp only [map_add, tmul_add, hy, hy']
        | tmul n b =>
          rw [Comod.mulTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
            LinearMap.lTensor_tmul, comm_tmul, comm_tmul, comm_tmul, baseMul_tmul]
          exact congrArg (· ⊗ₜ (m ⊗ₜ n)) (map_mul g.hom a b)
    have e' := comodHom_apply (Comod.tensorObj M N) g (m ⊗ₜ[k] n)
    refine e'.trans ((h (M.coact m) (N.coact n)).trans ?_)
    rw [e, endMul_baseMul, comodHom_apply, comodHom_apply]

end Published2.GroupFunctor
