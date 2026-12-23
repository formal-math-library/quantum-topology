/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.SwapClasses

/-!
# The exchange of two families on the classes of their fibres

Let `τ` move the parameters, fix the central fibre and move a point to a second one, and let the
fibres of two families `L`, `L'` be read through cut classes. When every map between the cuts at the
point is that of a map `L ⟶ τ L'`, every map `w` of the fibres at the point and at the moved point
is, on classes, that of a map of the families, which gives a map `φ₀` of the central fibres: each
class of `L` has a partner in `L'` whose readings correspond by `φ₀` and by `w`.

## Main results

* `LanglandsSatake.fibre_class_of_cut`: the map of the fibres of a map of families.
* `LanglandsSatake.exists_exchange_on_fibres`
-/

noncomputable section

universe w w₀ w₀' w₁ w₁' v v₀ v₀' v₁ v₁' u u₀ u₀' u₁ u₁'

open CategoryTheory Limits Abelian

namespace LanglandsSatake

variable {T : Type u} [Category.{v} T] [Abelian T] [HasExt.{w} T]
  (τ : T ⥤ T) [τ.Additive] [PreservesFiniteLimits τ] [PreservesFiniteColimits τ]
  {d : ℕ} {L L' : T} (f : L ⟶ τ.obj L')

/-- **The map of the fibres.** If `φ` is the map of the targets of the cuts of a map of families,
it carries the class of the fibre to that of the moved fibre. -/
theorem fibre_class_of_cut {D : Type u₀} [Category.{v₀} D] (j : D ⥤ T) (C : T ⥤ T)
    (ε : ∀ K, Ext.{w} K (C.obj K) d)
    (hε : ∀ {K K' : T} (g : K ⟶ K'), (Ext.mk₀ g).comp (ε K') (zero_add d) =
      (ε K).comp (Ext.mk₀ (C.map g)) (add_zero d))
    {CL' : T} (ε' : Ext.{w} L' CL' d) (t : C.obj (τ.obj L') ⟶ τ.obj CL')
    (ht : (ε (τ.obj L')).comp (Ext.mk₀ t) (add_zero d) = ε'.mapExactFunctor τ)
    {N N'' : D} {M : T} (a : C.obj L ⟶ j.obj N) (a' : CL' ⟶ M) (γ : τ.obj M ⟶ j.obj N'')
    (φ : N ⟶ N'') (hφ : a ≫ j.map φ = C.map f ≫ t ≫ τ.map a' ≫ γ) :
    ((ε L).comp (Ext.mk₀ a) (add_zero d)).comp (Ext.mk₀ (j.map φ)) (add_zero d) =
      ((Ext.mk₀ f).comp ((ε'.comp (Ext.mk₀ a') (add_zero d)).mapExactFunctor τ)
        (zero_add d)).comp (Ext.mk₀ γ) (add_zero d) := by
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hφ, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, ← ht]
  simp only [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, ← hε]

-- the central fibre
variable {D₀ : Type u₀} [Category.{v₀} D₀] [Abelian D₀] [HasExt.{w₀} D₀]
  {D₀' : Type u₀'} [Category.{v₀'} D₀'] [Abelian D₀'] [HasExt.{w₀'} D₀']
  (j₀ : D₀ ⥤ T) [j₀.Additive] [PreservesFiniteLimits j₀] [PreservesFiniteColimits j₀]
  (j₀' : D₀' ⥤ T) [j₀'.Additive] [PreservesFiniteLimits j₀'] [PreservesFiniteColimits j₀']
  (ψ : D₀' ⥤ D₀) [ψ.Additive] [PreservesFiniteLimits ψ] [PreservesFiniteColimits ψ]
  (C₀ C₀' : T ⥤ T) (ε₀ : ∀ K, Ext.{w} K (C₀.obj K) d) (ε₀' : ∀ K, Ext.{w} K (C₀'.obj K) d)
  (hε₀ : ∀ {K K' : T} (g : K ⟶ K'), (Ext.mk₀ g).comp (ε₀ K') (zero_add d) =
    (ε₀ K).comp (Ext.mk₀ (C₀.map g)) (add_zero d))
  (t₀ : C₀.obj (τ.obj L') ⟶ τ.obj (C₀'.obj L'))
  (ht₀ : (ε₀ (τ.obj L')).comp (Ext.mk₀ t₀) (add_zero d) = (ε₀' L').mapExactFunctor τ)
  {N : D₀} {N' : D₀'} (γ₀ : τ.obj (j₀'.obj N') ⟶ j₀.obj (ψ.obj N'))
  (a : C₀.obj L ≅ j₀.obj N) (a' : C₀'.obj L' ⟶ j₀'.obj N')
  (hfull : Function.Surjective (j₀.map : (N ⟶ ψ.obj N') → _))

-- a point and the moved point
variable {D₁ : Type u₁} [Category.{v₁} D₁] [Abelian D₁] [HasExt.{w₁} D₁]
  {D₁' : Type u₁'} [Category.{v₁'} D₁'] [Abelian D₁'] [HasExt.{w₁'} D₁']
  (j₁ : D₁ ⥤ T) [j₁.Additive] [PreservesFiniteLimits j₁] [PreservesFiniteColimits j₁]
  (j₁' : D₁' ⥤ T) [j₁'.Additive] [PreservesFiniteLimits j₁'] [PreservesFiniteColimits j₁']
  (S : D₁' ⥤ D₁) [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
  (C₁ C₁' : T ⥤ T) (ε₁ : ∀ K, Ext.{w} K (C₁.obj K) d) (ε₁' : ∀ K, Ext.{w} K (C₁'.obj K) d)
  (hε₁ : ∀ {K K' : T} (g : K ⟶ K'), (Ext.mk₀ g).comp (ε₁ K') (zero_add d) =
    (ε₁ K).comp (Ext.mk₀ (C₁.map g)) (add_zero d))
  (t₁ : C₁.obj (τ.obj L') ≅ τ.obj (C₁'.obj L'))
  (ht₁ : (ε₁ (τ.obj L')).comp (Ext.mk₀ t₁.hom) (add_zero d) = (ε₁' L').mapExactFunctor τ)
  {X : D₁} {X' : D₁'} (γ₁ : τ.obj (j₁'.obj X') ≅ j₁.obj (S.obj X'))
  (b : C₁.obj L ≅ j₁.obj X) (b' : C₁'.obj L' ≅ j₁'.obj X')
  (hlift : Function.Surjective (C₁.map : (L ⟶ τ.obj L') → _))

-- the sources
variable {O : T} (θ : O ⟶ τ.obj O)
  (hτ : ∀ n, Function.Surjective fun x' : Ext.{w} O L' n =>
    (Ext.mk₀ θ).comp (x'.mapExactFunctor τ) (zero_add n))
  {O₀ : D₀} {O₀' : D₀'} (v₀ : O₀ ⟶ ψ.obj O₀') (δ₀ : τ.obj (j₀'.obj O₀') ⟶ j₀.obj (ψ.obj O₀'))
  (hsq₀ : ∀ n (y' : Ext.{w₀'} O₀' N' n),
    ((y'.mapExactFunctor j₀').mapExactFunctor τ).comp (Ext.mk₀ γ₀) (add_zero n) =
      (Ext.mk₀ δ₀).comp ((y'.mapExactFunctor ψ).mapExactFunctor j₀) (zero_add n))
  (g₀ : Ext.{w} O (j₀.obj O₀) d)
  (g₀' : Ext.{w} O (j₀'.obj O₀') d)
  (hv₀ : ((Ext.mk₀ θ).comp (g₀'.mapExactFunctor τ) (zero_add d)).comp (Ext.mk₀ δ₀)
    (add_zero d) = g₀.comp (Ext.mk₀ (j₀.map v₀)) (add_zero d))
  (hinj₀ : ∀ n, Function.Injective fun z : Ext.{w₀} O₀ (ψ.obj N') n =>
    g₀.comp (z.mapExactFunctor j₀) (add_comm d n))
  {O₁ : D₁} {O₁' : D₁'} (v₁ : O₁ ⟶ S.obj O₁') (δ₁ : τ.obj (j₁'.obj O₁') ⟶ j₁.obj (S.obj O₁'))
  (hsq₁ : ∀ n (y' : Ext.{w₁'} O₁' X' n),
    ((y'.mapExactFunctor j₁').mapExactFunctor τ).comp (Ext.mk₀ γ₁.hom) (add_zero n) =
      (Ext.mk₀ δ₁).comp ((y'.mapExactFunctor S).mapExactFunctor j₁) (zero_add n))
  (g₁ : Ext.{w} O (j₁.obj O₁) d)
  (g₁' : Ext.{w} O (j₁'.obj O₁') d)
  (hv₁ : ((Ext.mk₀ θ).comp (g₁'.mapExactFunctor τ) (zero_add d)).comp (Ext.mk₀ δ₁)
    (add_zero d) = g₁.comp (Ext.mk₀ (j₁.map v₁)) (add_zero d))
  (hinj₁ : ∀ n, Function.Injective fun z : Ext.{w₁} O₁ (S.obj X') n =>
    g₁.comp (z.mapExactFunctor j₁) (add_comm d n))

include hε₀ ht₀ hfull hε₁ ht₁ hlift hτ hsq₀ hsq₁ hv₀ hinj₀ hv₁ hinj₁ in
/-- **The exchange on the classes of the fibres.** -/
theorem exists_exchange_on_fibres (w : X ⟶ S.obj X') :
    ∃ φ₀ : N ⟶ ψ.obj N', ∀ (n : ℕ) (x : Ext.{w} O L n), ∃ x' : Ext.{w} O L' n,
      (∀ (y : Ext.{w₀} O₀ N n) (y' : Ext.{w₀'} O₀' N' n),
        x.comp ((ε₀ L).comp (Ext.mk₀ a.hom) (add_zero d)) rfl =
            g₀.comp (y.mapExactFunctor j₀) (add_comm d n) →
          x'.comp ((ε₀' L').comp (Ext.mk₀ a') (add_zero d)) rfl =
              g₀'.comp (y'.mapExactFunctor j₀') (add_comm d n) →
            y.comp (Ext.mk₀ φ₀) (add_zero n) =
              (Ext.mk₀ v₀).comp (y'.mapExactFunctor ψ) (zero_add n)) ∧
      ∀ (y : Ext.{w₁} O₁ X n) (y' : Ext.{w₁'} O₁' X' n),
        x.comp ((ε₁ L).comp (Ext.mk₀ b.hom) (add_zero d)) rfl =
            g₁.comp (y.mapExactFunctor j₁) (add_comm d n) →
          x'.comp ((ε₁' L').comp (Ext.mk₀ b'.hom) (add_zero d)) rfl =
              g₁'.comp (y'.mapExactFunctor j₁') (add_comm d n) →
            y.comp (Ext.mk₀ w) (add_zero n) =
              (Ext.mk₀ v₁).comp (y'.mapExactFunctor S) (zero_add n) := by
  obtain ⟨f, hf⟩ := hlift (b.hom ≫ j₁.map w ≫ γ₁.inv ≫ τ.map b'.inv ≫ t₁.inv)
  obtain ⟨φ₀, hφ₀⟩ := hfull (a.inv ≫ C₀.map f ≫ t₀ ≫ τ.map a' ≫ γ₀)
  refine ⟨φ₀, fun n x => ?_⟩
  obtain ⟨x', hx'⟩ := hτ n (x.comp (Ext.mk₀ f) (add_zero n))
  exact ⟨x', fun y y' hy hy' => fibre_map_classes j₀ j₀' τ ψ f γ₀ _ _
      (fibre_class_of_cut τ f j₀ C₀ ε₀ hε₀ (ε₀' L') t₀ ht₀ a.hom a' γ₀ φ₀
        (by rw [hφ₀, a.hom_inv_id_assoc]))
      θ v₀ δ₀ g₀ g₀' hv₀ (hsq₀ n) rfl (add_comm d n) (hinj₀ n) hx'.symm hy hy',
    fun y y' hy hy' => fibre_map_classes j₁ j₁' τ S f γ₁.hom _ _
      (fibre_class_of_cut τ f j₁ C₁ ε₁ hε₁ (ε₁' L') t₁.hom ht₁ b.hom b'.hom γ₁.hom w
        (by rw [hf]; simp [← Functor.map_comp_assoc]))
      θ v₁ δ₁ g₁ g₁' hv₁ (hsq₁ n) rfl (add_comm d n) (hinj₁ n) hx'.symm hy hy'⟩

end LanglandsSatake

end
