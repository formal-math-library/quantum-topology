/-
The legs of the entries of a holonomy as lax monoidal functors.
-/
import Canon.Lemmas.FockRosly.ListTensor
import Canon.QuantumGroup.HadicWeightRepBraiding
import Canon.QuantumGroup.HadicWeightRepDual
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.Pi.Monoidal
import Mathlib.LinearAlgebra.Contraction

/-!
# The legs of the entries of a holonomy

An entry of a holonomy in `W` has a leg in `W` at the source of its edge and one in the dual of
`W` at the target. On families `W` indexed by the edges both legs are lax monoidal functors: the
source leg with the identity, the target leg with the transpose of the tensor product, after the
inverse of the braiding has put the two factors in the opposite order.

* `dualHom`, `dualTensor`, `dualUnit`: the dual as a contravariant monoidal functor.
* `srcLeg`, `tgtLeg`: the two legs.
-/

noncomputable section

open PowerSeries CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.HadicWeightRep Opposite
  Functor.LaxMonoidal TensorProduct

namespace FockRoslyModel

variable {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- The transpose of a morphism is a morphism of the duals. -/
def dualHom {W W' : HadicWeightRep Λ B α} (f : W ⟶ W') : dual W' ⟶ dual W where
  hom := f.hom.dualMap
  comm_H x := LinearMap.ext fun (φ : Module.Dual ℂ⟦X⟧ W'.M) => LinearMap.ext fun (v : W.M) =>
    congrArg (fun u => -φ u) (LinearMap.congr_fun (f.comm_H x) v).symm
  comm_E i := LinearMap.ext fun (φ : Module.Dual ℂ⟦X⟧ W'.M) => LinearMap.ext fun (v : W.M) =>
    congrArg (fun u => -φ u) (((LinearMap.congr_fun (f.comm_E i) _).trans
      (congrArg (W'.E i) (LinearMap.congr_fun (f.comm_K (-α i)) v))).symm)
  comm_F i := LinearMap.ext fun (φ : Module.Dual ℂ⟦X⟧ W'.M) => LinearMap.ext fun (v : W.M) =>
    congrArg (fun u => -φ u) (((LinearMap.congr_fun (f.comm_K (α i)) _).trans
      (congrArg (W'.K (α i)) (LinearMap.congr_fun (f.comm_F i) v))).symm)

/-- The linear map `ψ ⊗ φ ↦ (v ⊗ w ↦ φ v * ψ w)`. -/
def dualTensorMap (W W' : HadicWeightRep Λ B α) :
    Module.Dual ℂ⟦X⟧ W'.M ⊗[ℂ⟦X⟧] Module.Dual ℂ⟦X⟧ W.M →ₗ[ℂ⟦X⟧] Module.Dual ℂ⟦X⟧
        (W.M ⊗[ℂ⟦X⟧] W'.M) :=
  TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M ∘ₗ
    (TensorProduct.comm ℂ⟦X⟧ (Module.Dual ℂ⟦X⟧ W'.M) (Module.Dual ℂ⟦X⟧ W.M)).toLinearMap

theorem dualTensorMap_tmul (W W' : HadicWeightRep Λ B α) (ψ : Module.Dual ℂ⟦X⟧ W'.M)
    (φ : Module.Dual ℂ⟦X⟧ W.M)
    (v : W.M) (w : W'.M) :
    dualTensorMap W W' (ψ ⊗ₜ[ℂ⟦X⟧] φ) (v ⊗ₜ[ℂ⟦X⟧] w) = φ v * ψ w :=
  rfl

theorem dualTensorMap_H (W W' : HadicWeightRep Λ B α) (x : 𝔥) (ψ : Module.Dual ℂ⟦X⟧ W'.M)
    (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) (w : W'.M) :
    dualTensorMap W W' (dualH W' x ψ ⊗ₜ φ + ψ ⊗ₜ dualH W x φ) (v ⊗ₜ w) =
      -dualTensorMap W W' (ψ ⊗ₜ φ) (W.H x v ⊗ₜ w + v ⊗ₜ W'.H x w) := by
  simp only [map_add, LinearMap.add_apply, dualTensorMap_tmul, dualH_apply]
  ring

theorem dualTensorMap_E (W W' : HadicWeightRep Λ B α) (i : ι) (ψ : Module.Dual ℂ⟦X⟧ W'.M)
    (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) (w : W'.M) :
    dualTensorMap W W' (dualE W' i ψ ⊗ₜ dualK W (α i) φ + ψ ⊗ₜ dualE W i φ) (v ⊗ₜ w) =
      -dualTensorMap W W' (ψ ⊗ₜ φ) (W.E i (W.K (-α i) v) ⊗ₜ W'.K (α i) (W'.K (-α i) w) +
        W.K (-α i) v ⊗ₜ W'.E i (W'.K (-α i) w)) := by
  have h : W'.K (α i) (W'.K (-α i) w) = w := by
    rw [← Module.End.mul_apply, ← K_add, add_neg_cancel, K_zero, Module.End.one_apply]
  simp only [map_add, LinearMap.add_apply, dualTensorMap_tmul, h, dualE, dualK,
    LinearMap.neg_apply, LinearMap.dualMap_apply, Module.End.mul_apply]
  ring

theorem dualTensorMap_F (W W' : HadicWeightRep Λ B α) (i : ι) (ψ : Module.Dual ℂ⟦X⟧ W'.M)
    (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) (w : W'.M) :
    dualTensorMap W W' (dualF W' i ψ ⊗ₜ φ + dualK W' (-α i) ψ ⊗ₜ dualF W i φ) (v ⊗ₜ w) =
      -dualTensorMap W W' (ψ ⊗ₜ φ) (W.K (α i) (W.F i v) ⊗ₜ W'.K (α i) w +
        W.K (α i) (W.K (-α i) v) ⊗ₜ W'.K (α i) (W'.F i w)) := by
  have h : W.K (α i) (W.K (-α i) v) = v := by
    rw [← Module.End.mul_apply, ← K_add, add_neg_cancel, K_zero, Module.End.one_apply]
  simp only [map_add, LinearMap.add_apply, dualTensorMap_tmul, h, dualF, dualK, neg_neg,
    LinearMap.neg_apply, LinearMap.dualMap_apply, Module.End.mul_apply]
  ring

/-- The dual of a tensor product is the tensor product of the duals in the opposite order. -/
def dualTensor (W W' : HadicWeightRep Λ B α) :
    HadicWeightRep.tensorObj (dual W') (dual W) ⟶ dual (HadicWeightRep.tensorObj W W') where
  hom := dualTensorMap W W'
  comm_H x := TensorProduct.ext' fun ψ φ => TensorProduct.ext' fun v w =>
    dualTensorMap_H W W' x ψ φ v w
  comm_E i := TensorProduct.ext' fun ψ φ => TensorProduct.ext' fun v w =>
    dualTensorMap_E W W' i ψ φ v w
  comm_F i := TensorProduct.ext' fun ψ φ => TensorProduct.ext' fun v w =>
    dualTensorMap_F W W' i ψ φ v w

/-- The scalars as forms on the trivial representation. -/
def dualUnit : 𝟙_ (HadicWeightRep Λ B α) ⟶ dual (𝟙_ (HadicWeightRep Λ B α)) where
  hom := LinearMap.mul ℂ⟦X⟧ ℂ⟦X⟧
  comm_H x := LinearMap.ext fun (r : ℂ⟦X⟧) => LinearMap.ext fun (s : ℂ⟦X⟧) => by
    change (0 : ℂ⟦X⟧) * s = -(r * 0)
    simp
  comm_E i := LinearMap.ext fun (r : ℂ⟦X⟧) => LinearMap.ext fun (s : ℂ⟦X⟧) => by
    change (0 : ℂ⟦X⟧) * s = -(r * 0)
    simp
  comm_F i := LinearMap.ext fun (r : ℂ⟦X⟧) => LinearMap.ext fun (s : ℂ⟦X⟧) => by
    change (0 : ℂ⟦X⟧) * s = -(r * 0)
    simp

variable {S : Type}

/-- The pairs of families of representations indexed by the edges. -/
abbrev Pairs (S : Type) {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
    (Λ : AddSubgroup (Module.Dual ℂ 𝔥)) (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥))
    (α : ι → Module.Dual ℂ 𝔥) [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)] : Type 1 :=
  (S → HadicWeightRep Λ B α)ᵒᵖ × (S → HadicWeightRep Λ B α)

/-- The source leg of the edge `e`, as a functor. -/
def srcFunctor (e : S) : Pairs S Λ B α ⥤ HadicWeightRep Λ B α where
  obj p := p.2 e
  map f := f.2 e

instance srcFunctorLax (e : S) :
    (srcFunctor (Λ := Λ) (B := B) (α := α) e).LaxMonoidal where
  ε := 𝟙 _
  μ x y := 𝟙 (x.2 e ⊗ y.2 e)
  μ_natural_left _ _ := Hom.ext rfl
  μ_natural_right _ _ := Hom.ext rfl
  associativity _ _ _ := Hom.ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  left_unitality _ := Hom.ext (TensorProduct.ext' fun _ _ => rfl)
  right_unitality _ := Hom.ext (TensorProduct.ext' fun _ _ => rfl)

/-- The target leg of the edge `e`, into the monoidal opposite. -/
def tgtFunctor (e : S) : Pairs S Λ B α ⥤ (HadicWeightRep Λ B α)ᴹᵒᵖ where
  obj p := MonoidalOpposite.mop (dual (p.1.unop e))
  map f := Quiver.Hom.mop (dualHom (f.1.unop e))
  map_id _ := Quiver.Hom.unmop_inj (Hom.ext (LinearMap.ext fun _ => rfl))
  map_comp _ _ := Quiver.Hom.unmop_inj (Hom.ext (LinearMap.ext fun _ => rfl))

instance tgtFunctorLax (e : S) :
    (tgtFunctor (Λ := Λ) (B := B) (α := α) e).LaxMonoidal where
  ε := Quiver.Hom.mop dualUnit
  μ x y := Quiver.Hom.mop (dualTensor (x.1.unop e) (y.1.unop e))
  μ_natural_left f z := Quiver.Hom.unmop_inj <| Hom.ext <|
    TensorProduct.ext' fun ψ φ => TensorProduct.ext' fun v w => rfl
  μ_natural_right z f := Quiver.Hom.unmop_inj <| Hom.ext <|
    TensorProduct.ext' fun ψ φ => TensorProduct.ext' fun v w => rfl
  associativity x y z := Quiver.Hom.unmop_inj <| Hom.ext <|
    TensorProduct.ext' fun χ ρ => by
      induction ρ using TensorProduct.induction_on with
      | zero => erw [TensorProduct.tmul_zero, map_zero]
      | add a b ha hb => erw [TensorProduct.tmul_add, map_add, map_add, ha, hb]
      | tmul ψ φ =>
        refine TensorProduct.ext' fun u a => ?_
        induction a using TensorProduct.induction_on with
        | zero => erw [TensorProduct.tmul_zero, map_zero]
        | add a b ha hb => erw [TensorProduct.tmul_add, map_add, map_add, ha, hb]
        | tmul v w => exact (mul_assoc _ _ _)
  left_unitality x := Quiver.Hom.unmop_inj <| Hom.ext <|
    TensorProduct.ext' fun (φ : Module.Dual ℂ⟦X⟧ (x.1.unop e).M) (r : ℂ⟦X⟧) =>
      LinearMap.ext fun (v : (x.1.unop e).M) => by
      change r * φ v = (r * 1) * φ v
      rw [mul_one]
  right_unitality x := Quiver.Hom.unmop_inj <| Hom.ext <|
    TensorProduct.ext' fun (r : ℂ⟦X⟧) (φ : Module.Dual ℂ⟦X⟧ (x.1.unop e).M) =>
      LinearMap.ext fun (v : (x.1.unop e).M) => by
      change r * φ v = φ v * (r * 1)
      rw [mul_one, mul_comm]

variable [BraidedCategory (HadicWeightRep Λ B α)]

/-- The functor from the monoidal opposite, lax monoidal through the inverse of the braiding. -/
def unmopLax : LaxMonoidalFunctor (HadicWeightRep Λ B α)ᴹᵒᵖ (HadicWeightRep Λ B α) :=
  let _ := reverseBraiding (HadicWeightRep Λ B α)
  LaxMonoidalFunctor.of (unmopFunctor (HadicWeightRep Λ B α))

/-- The source leg of the edge `e`. -/
def srcLeg (e : S) : LaxMonoidalFunctor (Pairs S Λ B α) (HadicWeightRep Λ B α) :=
  LaxMonoidalFunctor.of (srcFunctor e)

/-- The target leg of the edge `e`: the dual, with the inverse braiding in its structure map. -/
def tgtLeg (e : S) : LaxMonoidalFunctor (Pairs S Λ B α) (HadicWeightRep Λ B α) :=
  LaxMonoidalFunctor.of (tgtFunctor e ⋙ unmopLax.toFunctor)

/-- The structure map of the target leg. -/
theorem tgtLeg_μ (e : S) (x y : Pairs S Λ B α) :
    μ (tgtLeg e).toFunctor x y =
      (β_ (dual (y.1.unop e)) (dual (x.1.unop e))).inv ≫
        dualTensor (x.1.unop e) (y.1.unop e) :=
  rfl

end FockRoslyModel
