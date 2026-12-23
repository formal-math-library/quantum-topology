/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.ExtAction

/-!
# A map of families on the classes of a fibre

Let `j` and `j'` be the direct images from two fibres into a family, `τ` an exact functor on the
family, such as the direct image along an automorphism, over `ψ` on the fibres, with comparisons at
the fibres that carry classes to classes. A map of the fibres that carries the class of the fibre
along a map of families `M ⟶ τ M'` acts on the classes of the fibres as the map of families does on
the classes of the families, up to the comparison of the classes of the fibres themselves. For the
exchange of the two factors of fusion this is applied at the central fibre and at a fibre where the
two points differ.

## Main results

* `LanglandsSatake.fibre_map_classes`: its action on classes.
-/

noncomputable section

universe w w₀ w₁ v v₀ v₁ u u₀ u₁

open CategoryTheory Limits Abelian

namespace LanglandsSatake

variable {D : Type u} [Category.{v} D] [Abelian D] [HasExt.{w} D]
  {D₀ : Type u₀} [Category.{v₀} D₀] [Abelian D₀] [HasExt.{w₀} D₀]
  {D₁ : Type u₁} [Category.{v₁} D₁] [Abelian D₁] [HasExt.{w₁} D₁]
  (j : D₀ ⥤ D) [j.Additive] [PreservesFiniteLimits j] [PreservesFiniteColimits j]
  (j' : D₁ ⥤ D) [j'.Additive] [PreservesFiniteLimits j'] [PreservesFiniteColimits j']
  (τ : D ⥤ D) [τ.Additive] [PreservesFiniteLimits τ] [PreservesFiniteColimits τ]
  (ψ : D₁ ⥤ D₀) [ψ.Additive] [PreservesFiniteLimits ψ] [PreservesFiniteColimits ψ]
  {M M' : D} (f : M ⟶ τ.obj M') {N : D₀} {N' : D₁} (γN : τ.obj (j'.obj N') ⟶ j.obj (ψ.obj N'))
  {c : ℕ}
  (e : Ext M (j.obj N) c) (e' : Ext M' (j'.obj N') c)

/-- **The map of fibres on classes.** -/
theorem fibre_map_classes {φ : N ⟶ ψ.obj N'}
    (hφ : e.comp (Ext.mk₀ (j.map φ)) (add_zero c) =
      ((Ext.mk₀ f).comp (e'.mapExactFunctor τ) (zero_add c)).comp (Ext.mk₀ γN)
        (add_zero c))
    {O O' : D} {O₀ : D₀} {O₁ : D₁} (θ : O ⟶ τ.obj O') (v : O₀ ⟶ ψ.obj O₁)
    (γO : τ.obj (j'.obj O₁) ⟶ j.obj (ψ.obj O₁))
    (g : Ext O (j.obj O₀) c) (g' : Ext O' (j'.obj O₁) c)
    (hv : ((Ext.mk₀ θ).comp (g'.mapExactFunctor τ) (zero_add c)).comp (Ext.mk₀ γO)
        (add_zero c) = g.comp (Ext.mk₀ (j.map v)) (add_zero c))
    {n l : ℕ} (hsq : ∀ y' : Ext O₁ N' n,
      ((y'.mapExactFunctor j').mapExactFunctor τ).comp (Ext.mk₀ γN) (add_zero n) =
        (Ext.mk₀ γO).comp ((y'.mapExactFunctor ψ).mapExactFunctor j) (zero_add n))
    (hnc : n + c = l) (hcn : c + n = l)
    (hinj : Function.Injective
      fun z : Ext O₀ (ψ.obj N') n => g.comp (z.mapExactFunctor j) hcn)
    {x : Ext O M n} {x' : Ext O' M' n}
    (hx : x.comp (Ext.mk₀ f) (add_zero n) =
      (Ext.mk₀ θ).comp (x'.mapExactFunctor τ) (zero_add n))
    {y : Ext O₀ N n} {y' : Ext O₁ N' n}
    (hy : x.comp e hnc = g.comp (y.mapExactFunctor j) hcn)
    (hy' : x'.comp e' hnc = g'.comp (y'.mapExactFunctor j') hcn) :
    y.comp (Ext.mk₀ φ) (add_zero n) = (Ext.mk₀ v).comp (y'.mapExactFunctor ψ) (zero_add n) := by
  refine hinj ?_
  calc g.comp ((y.comp (Ext.mk₀ φ) (add_zero n)).mapExactFunctor j) hcn
      = (x.comp e hnc).comp (Ext.mk₀ (j.map φ)) (add_zero l) := by
        rw [hy, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
          ← Ext.comp_assoc_of_third_deg_zero]
    _ = ((x.comp (Ext.mk₀ f) (add_zero n)).comp (e'.mapExactFunctor τ) hnc).comp
          (Ext.mk₀ γN) (add_zero l) := by
        rw [Ext.comp_assoc_of_third_deg_zero, hφ, Ext.comp_assoc_of_second_deg_zero,
          ← Ext.comp_assoc_of_third_deg_zero]
    _ = ((Ext.mk₀ θ).comp ((x'.comp e' hnc).mapExactFunctor τ) (zero_add l)).comp
          (Ext.mk₀ γN) (add_zero l) := by
        rw [hx, Ext.mapExactFunctor_comp, Ext.comp_assoc (Ext.mk₀ θ) _ _ _ _ (by omega)]
    _ = (((Ext.mk₀ θ).comp (g'.mapExactFunctor τ) (zero_add c)).comp
          ((y'.mapExactFunctor j').mapExactFunctor τ) hcn).comp
            (Ext.mk₀ γN) (add_zero l) := by
        rw [hy', Ext.mapExactFunctor_comp,
          Ext.comp_assoc (Ext.mk₀ θ) _ _ (zero_add c) hcn (by omega)]
    _ = (g.comp (Ext.mk₀ (j.map v)) (add_zero c)).comp
          ((y'.mapExactFunctor ψ).mapExactFunctor j) hcn := by
        rw [Ext.comp_assoc_of_third_deg_zero, hsq y', ← Ext.comp_assoc_of_second_deg_zero, hv]
    _ = g.comp (((Ext.mk₀ v).comp (y'.mapExactFunctor ψ) (zero_add n)).mapExactFunctor j) hcn := by
        rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_second_deg_zero]

end LanglandsSatake

end
