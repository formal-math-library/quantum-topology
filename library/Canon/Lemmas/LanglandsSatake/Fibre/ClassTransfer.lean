import Canon.Lemmas.Homology.ExtExternalTotal
import Canon.LanglandsSatake.CodimensionClasses

/-!
# Classes moved along an exact functor and a family of classes

An exact functor `F` with a map `u : O' ⟶ F O` and classes `ψ n ∈ Ext^n(F M, N)` carry a class `x`
out of `O` with values in `M` to the sum over `n` of `u` followed by `F x` and `ψ n`. On the total
groups of classes this is linear, and natural in the maps of `M` and of `N`.

## Main definitions

* `LanglandsSatake.totalTransfer`

## Main results

* `LanglandsSatake.totalTransfer_lof`
* `LanglandsSatake.totalTransfer_map`, `LanglandsSatake.totalTransfer_gradedPost`: naturality.
-/

universe t w w' v v' u u'

open CategoryTheory Limits Abelian
open scoped DirectSum

noncomputable section

namespace LanglandsSatake

variable {k : Type t} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C] {D : Type u'} [Category.{v'} D] [Abelian D] [Linear k D] [HasExt.{w'} D]
  (F : C ⥤ D) [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {O : C} {O' : D} (u : O' ⟶ F.obj O) {M M' : C} {N N' : D}
  (ψ : ∀ n, Ext.{w'} (F.obj M) N n) (d : ℕ)

variable (k) in
/-- The image by `F` of a class out of `O`, preceded by `u` and followed by the classes of
degree at most `d`. -/
def totalTransfer : (⨁ p, Ext.{w} O M p) →ₗ[k] ⨁ p, Ext.{w'} O' N p :=
  DirectSum.toModule k ℕ _ fun p => ∑ n ∈ Finset.range (d + 1),
    DirectSum.lof k ℕ (fun p => Ext.{w'} O' N p) (p + n) ∘ₗ
      (ψ n).postcompOfLinear k O' rfl ∘ₗ
        (Ext.mk₀ u).precompOfLinear k (F.obj M) (zero_add p) ∘ₗ F.mapExtLinearMap k O M p

/-- The transfer of a class of one degree. -/
theorem totalTransfer_lof (p : ℕ) (x : Ext.{w} O M p) :
    totalTransfer k F u ψ d (DirectSum.lof k ℕ (fun p => Ext.{w} O M p) p x) =
      ∑ n ∈ Finset.range (d + 1), DirectSum.lof k ℕ (fun p => Ext.{w'} O' N p) (p + n)
        (((Ext.mk₀ u).comp (x.mapExactFunctor F) (zero_add p)).comp (ψ n) rfl) := by
  rw [totalTransfer, DirectSum.toModule_lof, LinearMap.sum_apply]
  rfl

/-- The transfer of the image of a class under a map is the transfer for the preceded classes. -/
theorem totalTransfer_map (g : M' ⟶ M) (x : ⨁ p, Ext.{w} O M' p) :
    totalTransfer k F u ψ d
        (DirectSum.lmap (fun p => (Ext.mk₀ g).postcompOfLinear k O (add_zero p)) x) =
      totalTransfer k F u (gradedPre (F.map g) ψ) d x := by
  refine LinearMap.congr_fun (f := totalTransfer k F u ψ d ∘ₗ
    DirectSum.lmap (fun p => (Ext.mk₀ g).postcompOfLinear k O (add_zero p))) ?_ x
  refine DirectSum.linearMap_ext k fun p => LinearMap.ext fun y => ?_
  simp only [LinearMap.comp_apply, DirectSum.lmap_lof, totalTransfer_lof]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  change ((Ext.mk₀ u).comp ((y.comp (Ext.mk₀ g) (add_zero p)).mapExactFunctor F)
      (zero_add p)).comp (ψ n) rfl =
    ((Ext.mk₀ u).comp (y.mapExactFunctor F) (zero_add p)).comp
      ((Ext.mk₀ (F.map g)).comp (ψ n) (zero_add n)) rfl
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc_of_second_deg_zero]

/-- The transfer for classes followed by a map is the transfer followed by it. -/
theorem totalTransfer_gradedPost (h : N ⟶ N') (x : ⨁ p, Ext.{w} O M p) :
    totalTransfer k F u (gradedPost ψ h) d x =
      DirectSum.lmap (fun p => (Ext.mk₀ h).postcompOfLinear k O' (add_zero p))
        (totalTransfer k F u ψ d x) := by
  refine LinearMap.congr_fun (g := DirectSum.lmap (fun p => (Ext.mk₀ h).postcompOfLinear k O'
    (add_zero p)) ∘ₗ totalTransfer k F u ψ d) ?_ x
  refine DirectSum.linearMap_ext k fun p => LinearMap.ext fun y => ?_
  simp only [LinearMap.comp_apply, totalTransfer_lof, map_sum, DirectSum.lmap_lof]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  exact (Ext.comp_assoc_of_third_deg_zero _ _ _ rfl).symm

end LanglandsSatake

end
