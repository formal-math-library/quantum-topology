import Canon.Lemmas.LanglandsSatake.Convolution.GradedClassesUniversal
import Canon.Lemmas.LanglandsSatake.Convolution.PartHypotheses

/-!
# Composites of universal maps of graded classes

A map of graded classes whose family of classes has the degrees of some parts and an adjunct
invertible on cohomology in degree zero is universal on each part of its source as soon as it has
no component between parts over different indices, which holds when the projections of the parts
commute with it. So following it is a bijection, given the bound on the higher cohomology part by
part.

## Main results

* `LanglandsSatake.comp_part_eq_zero_of_commutes`
* `LanglandsSatake.PullbackSystem.Classes.bijOn_comp_partsHoms_of_total`
-/

noncomputable section

open CategoryTheory Limits DerivedCategory

universe w t v v' u u'

namespace LanglandsSatake

/-- A family commuting with an idempotent that kills a part has no component there. -/
theorem comp_part_eq_zero_of_commutes {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {V' P N N' : C} (s : V' ⟶ P) (e : P ⟶ P) (hs : s ≫ e = s) (e' : N ⟶ N) (π : N ⟶ N')
    (hπ : e' ≫ π = 0) {n : ℕ} (x : Abelian.Ext P N n)
    (hx : (Abelian.Ext.mk₀ e).comp x (zero_add n) = x.comp (Abelian.Ext.mk₀ e') (add_zero n)) :
    ((Abelian.Ext.mk₀ s).comp x (zero_add n)).comp (Abelian.Ext.mk₀ π) (add_zero n) = 0 := by
  rw [← hs, ← Abelian.Ext.mk₀_comp_mk₀_assoc, hx, Abelian.Ext.comp_assoc_of_third_deg_zero,
    Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀, hπ, Abelian.Ext.mk₀_zero,
    Abelian.Ext.comp_zero, Abelian.Ext.comp_zero]

namespace PullbackSystem.Classes

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  [∀ P, HasDerivedCategory.{t} (M P)] {Φ : PullbackSystem M}
  {W Y P : V} (f : Y ⟶ W) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {Vi : ι → M Y}
  {bV : Bicone Vi} (d : ι → ℤ) {N : κ → M P} {bN : Bicone N} (j : κ → ℤ)
  (h : (⟨Y, bV.pt⟩ : Φ.Classes) ⟶ ⟨P, bN.pt⟩) (over : κ → ι)
  {R₁ : DerivedCategory (M Y) ⥤ DerivedCategory (M W)}
  (adj₁ : (Φ.pull f).mapDerivedCategory ⊣ R₁) [R₁.CommShift ℤ] [R₁.IsTriangulated]
  {R : DerivedCategory (M P) ⥤ DerivedCategory (M Y)}
  (adj : (Φ.pull (Hom.base h)).mapDerivedCategory ⊣ R) [R.CommShift ℤ] [adj.CommShift ℤ]

include adj₁ in
/-- **Following a universal map is a bijection on maps with the degrees of the parts.** -/
theorem bijOn_comp_partsHoms_of_total (hbV : bV.IsBilimit) (hbN : bN.IsBilimit)
    (hd : ∀ i, Even (d i))
    (hz : Hom.cls h ∈ partsClasses bN j ((Φ.pull (Hom.base h)).obj bV.pt))
    (hoff : ∀ i k, over k ≠ i → ∀ n,
      ((Abelian.Ext.mk₀ ((Φ.pull (Hom.base h)).map (bV.ι i))).comp (Hom.cls h n) (zero_add n)).comp
        (Abelian.Ext.mk₀ (bN.π k)) (add_zero n) = 0)
    [(R.obj (⨁ fun k => ((singleFunctor (M P) 0).obj (N k))⟦j k⟧)).IsGE 0] {bd : ℤ}
    [(R.obj (⨁ fun k => ((singleFunctor (M P) 0).obj (N k))⟦j k⟧)).IsLE bd]
    (hiso : IsIso ((homologyFunctor (M Y) 0).map (adj.homEquiv _ _
      (((Φ.pull (Hom.base h)).mapDerivedCategorySingleFunctor 0).hom.app bV.pt ≫
        biproduct.lift (familyPart bN j (Hom.cls h))))))
    (hX : ∀ i q, 1 ≤ q → (R₁.obj ((singleFunctor (M Y) 0).obj ((homologyFunctor (M Y) q).obj
      (R.obj (partTarget j over N i))))).IsGE (d i))
    (Z : M W) [IsIso ((Φ.compMap (Hom.base h) f _ rfl).app Z)] :
    Set.BijOn (fun p : (⟨W, Z⟩ : Φ.Classes) ⟶ ⟨Y, bV.pt⟩ => p ≫ h) (partsHoms f bV d Z)
      (partsHoms (Hom.base h ≫ f) bN (fun k => j k + d (over k)) Z) :=
  bijOn_comp_partsHoms f d j h over adj₁ adj hbV hbN hd hz hoff
    (fun i => isGE_obj_partTarget N j over i R 0) bd (fun i => isLE_obj_partTarget N j over i R bd)
    hX (fun i => isIso_homology_partTarget _ adj hbV j over _ hoff hiso i) Z

end PullbackSystem.Classes

end LanglandsSatake

end
