import Canon.Lemmas.LanglandsSpectral.LS.Chart.SplitCospanBaseChange
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Modules extended to tensor products with varying algebras

For a `T`-module `N` and an algebra `A` the extension of `N` to `A ⊗ T` is spanned by the
elements `a ⊗ x`, so linear maps of the algebras act on the extensions, semilinearly over the
maps they are semilinear over.

## Main definitions

* `LanglandsSpectral.TensorModule`: the extended module, with `LanglandsSpectral.TensorModule.gen`.
* `LanglandsSpectral.TensorModule.map`: the map of a linear map.

## Main results

* `LanglandsSpectral.TensorModule.map_smul`: semilinearity.
-/

universe u

open scoped TensorProduct
open DerivedGeometry

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {A B : Type u} [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B] {T : Type u} [CommRing T] [Algebra k T] {N : Type u} [AddCommGroup N] [Module T N]

variable (k A T) in
/-- The map `T → A ⊗ T`, with both sides given. -/
abbrev rightHom : T →ₐ[k] A ⊗[k] T :=
  Algebra.TensorProduct.includeRight

variable (k A T N) in
/-- The extension of `N` to `A ⊗ T`. -/
abbrev TensorModule : Type u :=
  ExtendedModule (rightHom k A T) N

/-- Maps of algebras under `T`. -/
theorem map_id_comp_rightHom (g : A →ₐ[k] B) :
    (Algebra.TensorProduct.map g (AlgHom.id k T)).comp (rightHom k A T) = rightHom k B T :=
  AlgHom.ext fun _ => by simp

namespace TensorModule

variable (k A T N) in
/-- The elements `a ⊗ x`, additively in both factors. -/
def gen : A →+ N →+ TensorModule k A T N :=
  (ExtendedModule.tmulHom (rightHom k A T) N).comp
    (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] T).toRingHom.toAddMonoidHom

/-- Pairs are sums of the elements `a ⊗ x`. -/
theorem tmul_tmul (a : A) (t : T) (x : N) :
    ExtendedModule.tmul (rightHom k A T) (a ⊗ₜ[k] t) x =
      gen k A T N a (t • x) := by
  refine Eq.trans ?_ (ExtendedModule.tmul_mul_eq_smul t (a ⊗ₜ[k] (1 : T)) x)
  congr 1
  simp

/-- Induction on the elements `a ⊗ x`. -/
theorem induction_on {P : TensorModule k A T N → Prop} (y : TensorModule k A T N) (h₀ : P 0)
    (ht : ∀ a x, P (gen k A T N a x)) (ha : ∀ y y', P y → P y' → P (y + y')) : P y := by
  induction y using ExtendedModule.induction_on with
  | h₀ => exact h₀
  | ht c x =>
    induction c using TensorProduct.induction_on with
    | zero =>
      rw [show ExtendedModule.tmul (rightHom k A T) 0 x = 0 from
        DFunLike.congr_fun (map_zero (ExtendedModule.tmulHom (rightHom k A T) N)) x]
      exact h₀
    | tmul a t => rw [tmul_tmul]; exact ht a _
    | add c c' hc hc' =>
      rw [show ExtendedModule.tmul (rightHom k A T) (c + c') x =
          ExtendedModule.tmul _ c x + ExtendedModule.tmul _ c' x from
        DFunLike.congr_fun (map_add (ExtendedModule.tmulHom (rightHom k A T) N) c c') x]
      exact ha _ _ hc hc'
  | ha y y' hy hy' => exact ha y y' hy hy'

/-- Scalars on the elements `a ⊗ x`. -/
theorem smul_gen (c a : A) (t : T) (x : N) :
    (c ⊗ₜ[k] t : A ⊗[k] T) • gen k A T N a x = gen k A T N (c * a) (t • x) :=
  (ExtendedModule.smul_tmul (c ⊗ₜ[k] t) (a ⊗ₜ[k] (1 : T)) x).trans
    ((congrArg (ExtendedModule.tmul (rightHom k A T) · x)
      ((Algebra.TensorProduct.tmul_mul_tmul c a t 1).trans (by rw [mul_one]))).trans
        (tmul_tmul (c * a) t x))

/-- The map along a map of algebras on the elements `a ⊗ x`. -/
theorem extendedModule_map_gen (g : A →ₐ[k] B) (a : A) (x : N) :
    ExtendedModule.map (Algebra.TensorProduct.map g (AlgHom.id k T)) (map_id_comp_rightHom g)
      (gen k A T N a x) = gen k B T N (g a) x := by
  refine (ExtendedModule.map_tmul _ _ (a ⊗ₜ[k] (1 : T)) x).trans ?_
  congr 1

/-- The map of a linear map of algebras. -/
def map (L : A →ₗ[k] B) : TensorModule k A T N →+ TensorModule k B T N :=
  ExtendedModule.liftAdd ((ExtendedModule.tmulHom (rightHom k B T) N).comp
    (L.rTensor T).toAddMonoidHom) fun t y x => by
    show ExtendedModule.tmul (rightHom k B T) (L.rTensor T (rightHom k A T t * y)) x =
      ExtendedModule.tmul (rightHom k B T) (L.rTensor T y) (t • x)
    rw [← ExtendedModule.tmul_mul_eq_smul t (L.rTensor T y) x]
    congr 1
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a s => simp
    | add y y' hy hy' => rw [mul_add, map_add, map_add, hy, hy', mul_add]

/-- The map of a linear map on the elements `a ⊗ x`. -/
theorem map_gen (L : A →ₗ[k] B) (a : A) (x : N) :
    map L (gen k A T N a x) = gen k B T N (L a) x := by
  refine (ExtendedModule.liftAdd_tmul _ _ (a ⊗ₜ[k] (1 : T)) x).trans ?_
  show ExtendedModule.tmul (rightHom k B T) (L.rTensor T (a ⊗ₜ[k] (1 : T))) x = _
  rw [LinearMap.rTensor_tmul]
  rfl

/-- **The map of a linear map is semilinear over the maps the linear map is semilinear over.** -/
theorem map_smul {C : Type u} [CommRing C] [Algebra k C] (α : C →ₐ[k] A) (β : C →ₐ[k] B)
    (L : A →ₗ[k] B) (hL : ∀ c a, L (α c * a) = β c * L a) (r : C ⊗[k] T)
    (y : TensorModule k A T N) :
    map L (Algebra.TensorProduct.map α (AlgHom.id k T) r • y) =
      Algebra.TensorProduct.map β (AlgHom.id k T) r • map L y := by
  induction y using induction_on with
  | h₀ => simp only [smul_zero, map_zero]
  | ha y y' hy hy' => simp only [smul_add, map_add, hy, hy']
  | ht a x =>
    induction r using TensorProduct.induction_on with
    | zero => simp only [map_zero, zero_smul]
    | add r r' hr hr' => simp only [map_add, add_smul, hr, hr']
    | tmul c t =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        smul_gen, map_gen, map_gen, smul_gen, hL]

end TensorModule

end LanglandsSpectral

end
