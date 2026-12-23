import Canon.Lemmas.LanglandsSatake.Convolution.ExtAction

/-!
# Classes of a fibre and their Gysin maps

Let `j : 𝒞₀ ⥤ 𝒞` be exact, as the direct image from a closed fibre, with a class
`γ ∈ Ext^c(O, j O₀)`. It sends a class `y` out of `O₀` to `γ` followed by `j y`. A family `M`
restricts to a member `N` of the fibre by a class `e ∈ Ext(M, j N)`: a class `x` out of `O` has
restriction `y` when `x` followed by `e` is the image of `y`. As only the composition of classes
and exact functors enter, restrictions compose strictly, and two classes through which all maps
of members factor differ by one isomorphism of the members.

## Main definitions

* `LanglandsSatake.gysinClass`

## Main results

* `LanglandsSatake.gysinClass_postcomp`, `LanglandsSatake.gysinClass_natTrans`: naturality.
* `LanglandsSatake.restrict_restrict`: restriction to a fibre of a fibre.
* `LanglandsSatake.exists_iso_comp_eq_of_universal`: comparison of universal classes.
-/

universe w w₀ w₁ v v₀ v₁ u u₀ u₁

open CategoryTheory Limits Abelian

noncomputable section

namespace LanglandsSatake

variable {𝒞₀ : Type u₀} [Category.{v₀} 𝒞₀] [Abelian 𝒞₀] [HasExt.{w₀} 𝒞₀]
  {𝒞 : Type u} [Category.{v} 𝒞] [Abelian 𝒞] [HasExt.{w} 𝒞]
  (j : 𝒞₀ ⥤ 𝒞) [j.Additive] [PreservesFiniteLimits j] [PreservesFiniteColimits j]
  {O : 𝒞} {O₀ : 𝒞₀} {c : ℕ} (γ : Ext.{w} O (j.obj O₀) c)

/-- The image of a class out of `O₀` by an exact functor, preceded by the given class. -/
def gysinClass {N : 𝒞₀} {m n : ℕ} (h : c + m = n) (y : Ext.{w₀} O₀ N m) :
    Ext.{w} O (j.obj N) n :=
  γ.comp (y.mapExactFunctor j) h

/-- The Gysin map of a class commutes with composition on the right. -/
theorem gysinClass_postcomp {N N' : 𝒞₀} {m n p m' n' : ℕ} (h : c + m = n) (y : Ext.{w₀} O₀ N m)
    (z : Ext.{w₀} N N' p) (hm : m + p = m') (hn : n + p = n') :
    (gysinClass j γ h y).comp (z.mapExactFunctor j) hn =
      gysinClass j γ (show c + m' = n' by omega) (y.comp z hm) := by
  rw [gysinClass, gysinClass, Ext.mapExactFunctor_comp j _ _ hm,
    Ext.comp_assoc _ _ _ h hm (by omega)]

/-- A map of members carries restrictions to restrictions. -/
theorem comp_eq_gysinClass_of_comp {M : 𝒞} {N N' : 𝒞₀} {a p m n : ℕ} {x : Ext.{w} O M a}
    {e : Ext.{w} M (j.obj N) p} {hn : a + p = n} {hm : c + m = n} {y : Ext.{w₀} O₀ N m}
    (hxy : x.comp e hn = gysinClass j γ hm y) (f : N ⟶ N') :
    x.comp (e.comp (Ext.mk₀ (j.map f)) (add_zero p)) hn =
      gysinClass j γ hm (y.comp (Ext.mk₀ f) (add_zero m)) := by
  rw [← Ext.comp_assoc_of_third_deg_zero, hxy, ← gysinClass_postcomp j γ hm y (Ext.mk₀ f)
    (add_zero m) (add_zero n), Ext.mapExactFunctor_mk₀]

omit [Abelian 𝒞₀] [HasExt.{w₀} 𝒞₀] [j.Additive] [PreservesFiniteLimits j]
  [PreservesFiniteColimits j] in
/-- Two classes `e` and `e'` through each of which the maps of members factor uniquely differ by
one isomorphism of the members. -/
theorem exists_iso_comp_eq_of_universal {M : 𝒞} {N N' : 𝒞₀} {p : ℕ} (e : Ext.{w} M (j.obj N) p)
    (e' : Ext.{w} M (j.obj N') p)
    (he : ∀ W, Function.Bijective fun f : N ⟶ W =>
      e.comp (Ext.mk₀ (j.map f)) (add_zero p))
    (he' : ∀ W, Function.Bijective fun f : N' ⟶ W =>
      e'.comp (Ext.mk₀ (j.map f)) (add_zero p)) :
    ∃ g : N ≅ N', e.comp (Ext.mk₀ (j.map g.hom)) (add_zero p) = e' := by
  obtain ⟨g, hg⟩ := (he N').2 e'
  obtain ⟨g', hg'⟩ := (he' N).2 e
  simp only at hg hg'
  have h₁ : g ≫ g' = 𝟙 N := (he N).1 (by
    simp only [j.map_comp, ← Ext.mk₀_comp_mk₀, j.map_id, Ext.comp_mk₀_id]
    rw [← Ext.comp_assoc_of_second_deg_zero, hg, hg'])
  have h₂ : g' ≫ g = 𝟙 N' := (he' N').1 (by
    simp only [j.map_comp, ← Ext.mk₀_comp_mk₀, j.map_id, Ext.comp_mk₀_id]
    rw [← Ext.comp_assoc_of_second_deg_zero, hg', hg])
  exact ⟨⟨g, g', h₁, h₂⟩, hg⟩

section

variable [EnoughInjectives 𝒞₀]

/-- The Gysin map of a class along a natural map of exact functors. -/
theorem gysinClass_natTrans (j' : 𝒞₀ ⥤ 𝒞) [j'.Additive] [PreservesFiniteLimits j']
    [PreservesFiniteColimits j'] (τ : j ⟶ j') {N : 𝒞₀} {m n : ℕ} (h : c + m = n)
    (y : Ext.{w₀} O₀ N m) :
    (gysinClass j γ h y).comp (Ext.mk₀ (τ.app N)) (add_zero n) =
      gysinClass j' (γ.comp (Ext.mk₀ (τ.app O₀)) (add_zero c)) h y := by
  rw [gysinClass, gysinClass, Ext.comp_assoc_of_third_deg_zero,
    ExtExternal.mapExactFunctor_naturality, Ext.comp_assoc_of_second_deg_zero]

end

section Composite

variable {𝒞₁ : Type u₁} [Category.{v₁} 𝒞₁] [Abelian 𝒞₁] [HasExt.{w₁} 𝒞₁] [EnoughInjectives 𝒞₁]
  (j₁ : 𝒞₁ ⥤ 𝒞₀) [j₁.Additive] [PreservesFiniteLimits j₁] [PreservesFiniteColimits j₁]
  [(j₁ ⋙ j).Additive] [PreservesFiniteLimits (j₁ ⋙ j)] [PreservesFiniteColimits (j₁ ⋙ j)]
  {O₁ : 𝒞₁} {c₁ : ℕ} (γ₁ : Ext.{w₀} O₀ (j₁.obj O₁) c₁)

/-- Gysin maps compose. -/
theorem gysinClass_gysinClass {N : 𝒞₁} {l m n : ℕ} (hl : c₁ + l = m) (hn : c + m = n)
    (z : Ext.{w₁} O₁ N l) :
    gysinClass j γ hn (gysinClass j₁ γ₁ hl z) =
      gysinClass (j₁ ⋙ j) (γ.comp (γ₁.mapExactFunctor j) rfl)
        (show c + c₁ + l = n by omega) z := by
  rw [gysinClass, gysinClass, gysinClass, ExtAction.mapExactFunctor_comp_functor j₁ j z,
    Ext.mapExactFunctor_comp j _ _ hl]
  exact (Ext.comp_assoc _ _ _ rfl hl (by omega)).symm

/-- **Restriction to a fibre of a fibre.** If `x` restricts to `y` and `y` to `z`, then `x`
restricts to `z` along the composite of the two classes. -/
theorem restrict_restrict {M : 𝒞} {N₀ : 𝒞₀} {N : 𝒞₁} {a p q m l n n' m' : ℕ}
    {x : Ext.{w} O M a} {e : Ext.{w} M (j.obj N₀) p} {y : Ext.{w₀} O₀ N₀ m}
    {e' : Ext.{w₀} N₀ (j₁.obj N) q} {z : Ext.{w₁} O₁ N l} {hn : a + p = n} {hm : c + m = n}
    {hm' : m + q = m'} {hl : c₁ + l = m'} (hn' : n + q = n')
    (hx : x.comp e hn = gysinClass j γ hm y) (hy : y.comp e' hm' = gysinClass j₁ γ₁ hl z) :
    x.comp (e.comp (e'.mapExactFunctor j) rfl) (show a + (p + q) = n' by omega) =
      gysinClass (j₁ ⋙ j) (γ.comp (γ₁.mapExactFunctor j) rfl)
        (show c + c₁ + l = n' by omega) z := by
  rw [← Ext.comp_assoc x e _ hn rfl (by omega), hx,
    gysinClass_postcomp j γ hm y e' hm' hn', hy, gysinClass_gysinClass]

end Composite

end LanglandsSatake

end
