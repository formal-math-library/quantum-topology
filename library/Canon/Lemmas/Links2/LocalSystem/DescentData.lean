import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Sites.Descent.DescentData

/-!
# Descent data of local systems

Mathlib has descent data for any pseudofunctor.  For the pseudofunctor of local systems, which are
functors on the fundamental groupoids, and for the inclusions of the members of a family of
subspaces, a descent datum is determined by its maps over the intersections of two members.
-/

universe u v w t

open CategoryTheory Opposite Bicategory Set

noncomputable section

namespace Published2.LocalSystem

/-- The two unit laws for one morphism. -/
private theorem comp_id_eq_id_comp {C : Type*} [Category* C] {x y : C} (f : x ⟶ y) :
    f ≫ 𝟙 y = 𝟙 x ≫ f :=
  (Category.comp_id f).trans (Category.id_comp f).symm

/-- The pseudofunctor that sends a space to the category of its local systems. -/
def systems (C : Type (max u v w)) [Category.{max u v} C] :
    LocallyDiscrete TopCat.{u}ᵒᵖ ⥤ᵖ Cat.{max u v, max u v w} :=
  LocallyDiscrete.mkPseudofunctor
    (fun X => Cat.of (FundamentalGroupoid X.unop ⥤ C))
    (fun f => ((Functor.whiskeringLeft _ _ C).obj (FundamentalGroupoid.map f.unop.hom)).toCatHom)
    (fun X => Cat.Hom.isoMk (NatIso.ofComponents (fun L => NatIso.ofComponents (fun x => Iso.refl _)
      (by rintro _ _ ⟨p⟩; exact comp_id_eq_id_comp _))
      (fun α => NatTrans.ext (funext fun x => comp_id_eq_id_comp _))))
    (fun f g => Cat.Hom.isoMk (NatIso.ofComponents (fun L => NatIso.ofComponents
      (fun x => Iso.refl _) (by rintro _ _ ⟨p⟩; exact comp_id_eq_id_comp _))
      (fun α => NatTrans.ext (funext fun x => comp_id_eq_id_comp _))))
    (fun f g h => by
      ext L
      refine NatTrans.ext (funext fun x => ?_)
      have (c : C) : 𝟙 c ≫ 𝟙 c ≫ 𝟙 c ≫ 𝟙 c ≫ 𝟙 c = 𝟙 c := by simp only [Category.comp_id]
      exact this _)
    (fun f => by
      ext L
      refine NatTrans.ext (funext fun x => ?_)
      have (c : C) : 𝟙 c ≫ 𝟙 c ≫ 𝟙 c = 𝟙 c := by simp only [Category.comp_id]
      exact this _)
    (fun f => by
      ext L
      refine NatTrans.ext (funext fun x => ?_)
      have (c : C) : 𝟙 c ≫ 𝟙 c ≫ 𝟙 c = 𝟙 c := by simp only [Category.comp_id]
      exact this _)

variable {X : Type u} [TopologicalSpace X] {ι : Type t} (V : ι → Set X)
  {C : Type (max u v w)} [Category.{max u v} C]

/-- The inclusion of a member of the family. -/
def incl (i : ι) : TopCat.of (V i) ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion of the intersection of two members in the first one. -/
abbrev inclLeft (i j : ι) : TopCat.of ↥(V i ∩ V j) ⟶ TopCat.of (V i) :=
  TopCat.ofHom (.inclusion inter_subset_left)

/-- The inclusion of the intersection of two members in the second one. -/
abbrev inclRight (i j : ι) : TopCat.of ↥(V i ∩ V j) ⟶ TopCat.of (V j) :=
  TopCat.ofHom (.inclusion inter_subset_right)

variable {V}

/-- Maps to two members which agree in `X` come from a map to the intersection. -/
theorem exists_lift {Y : Type*} [TopologicalSpace Y] {i j : ι} (f : C(Y, V i)) (g : C(Y, V j))
    (h : ∀ y, (f y : X) = g y) : ∃ p : C(Y, ↥(V i ∩ V j)),
      (ContinuousMap.inclusion inter_subset_left).comp p = f ∧
        (ContinuousMap.inclusion inter_subset_right).comp p = g :=
  ⟨⟨fun y => ⟨f y, (f y).2, h y ▸ (g y).2⟩, by fun_prop⟩, rfl,
    ContinuousMap.ext fun y => Subtype.ext (h y)⟩

open Pseudofunctor.LocallyDiscreteOpToCat in
/-- The pullback of a map of local systems along `g` has at `y` the value of the map at `g y`. -/
theorem pullHom_app {X₁ X₂ Y Y' : TopCat.{u}} {M₁ : (systems.{u, v, w} C).obj (.mk (op X₁))}
    {M₂ : (systems.{u, v, w} C).obj (.mk (op X₂))} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (φ : ((systems C).map f₁.op.toLoc).toFunctor.obj M₁ ⟶
      ((systems C).map f₂.op.toLoc).toFunctor.obj M₂) (g : Y' ⟶ Y) (y : FundamentalGroupoid Y') :
    NatTrans.app (pullHom φ g (g ≫ f₁) (g ≫ f₂) rfl rfl) y =
      NatTrans.app φ ((FundamentalGroupoid.map g.hom).obj y) := by
  have {a b : C} (h : a ⟶ b) : (𝟙 a ≫ 𝟙 a) ≫ h ≫ (𝟙 b ≫ 𝟙 b) = h := by
    simp only [Category.comp_id, Category.id_comp]
  exact this (NatTrans.app φ _)

/-- The maps of a descent datum are determined by those over the intersections. -/
theorem hom_app (D : (systems.{u, v, w} C).DescentData (incl V)) {Y : TopCat.{u}}
    (q : Y ⟶ TopCat.of X) {i j : ι} (p : Y ⟶ TopCat.of ↥(V i ∩ V j))
    (hq : p ≫ inclLeft V i j ≫ incl V i = q) (y : FundamentalGroupoid Y) :
    NatTrans.app (D.hom q (p ≫ inclLeft V i j) (p ≫ inclRight V i j) hq hq) y =
      NatTrans.app (D.hom (inclLeft V i j ≫ incl V i) (inclLeft V i j) (inclRight V i j) rfl rfl)
        ((FundamentalGroupoid.map p.hom).obj y) :=
  (congrArg (NatTrans.app · y) (D.pullHom_hom p _ q hq (inclLeft V i j) (inclRight V i j) rfl rfl
    _ _ rfl rfl)).symm.trans (pullHom_app _ p y)

end Published2.LocalSystem
