import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Elements

/-!
# Chains of elements of a composite

A chain in `C` and a chain of elements of a presheaf of sets `F` on `D` with the same image under
`T : C ⥤ D` are the same as a chain of elements of `T ⋙ F`.  We give the resulting map of
simplicial sets out of a simplicial set with two compatible maps.

## Main definitions

* `InfinityCat.nerveElementsOfPair`
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace InfinityCat

variable {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D] (T : C ⥤ D)
  {F : D ⥤ Type u}

/-- A chain in `C` and a chain of elements over its image give a chain of elements of the
composite. -/
def chainOfPair {n : ℕ} (a : ComposableArrows C n) (b : ComposableArrows F.Elements n)
    (h : a ⋙ T = b ⋙ CategoryOfElements.π F) : ComposableArrows (T ⋙ F).Elements n where
  obj i := ⟨a.obj i, F.map (eqToHom (Functor.congr_obj h i).symm) (b.obj i).2⟩
  map {i j} g := ⟨a.map g, by
    have hg : (b.map g).1 = eqToHom (Functor.congr_obj h i).symm ≫ T.map (a.map g) ≫
        eqToHom (Functor.congr_obj h j) := Functor.congr_hom h.symm g
    have hb : F.map (b.map g).1 (b.obj i).2 = (b.obj j).2 := (b.map g).2
    refine ((Functor.map_comp_apply F _ _ _).symm.trans ?_).trans
      (congrArg (fun t ↦ F.map (eqToHom (Functor.congr_obj h j).symm) t) hb)
    refine Eq.trans (congrArg (fun t ↦ F.map t (b.obj i).2) ?_) (Functor.map_comp_apply F _ _ _)
    rw [hg]
    erw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rfl⟩
  map_id i := Subtype.ext (a.map_id i)
  map_comp f g := Subtype.ext (a.map_comp f g)

/-- The chain only depends on the two chains. -/
theorem chainOfPair_congr {n : ℕ} {a a' : ComposableArrows C n}
    {b b' : ComposableArrows F.Elements n} (ha : a = a') (hb : b = b')
    (h : a ⋙ T = b ⋙ CategoryOfElements.π F) (h' : a' ⋙ T = b' ⋙ CategoryOfElements.π F) :
    chainOfPair T a b h = chainOfPair T a' b' h' := by
  subst ha hb
  rfl

variable {K : SSet.{u + 1}} (x : K ⟶ nerve C) (c : K ⟶ nerve F.Elements)

/-- The map to chains of elements of the composite of two maps with the same image. -/
def nerveElementsOfPair (h : x ≫ nerveMap T = c ≫ nerveMap (CategoryOfElements.π F)) :
    K ⟶ nerve (T ⋙ F).Elements where
  app n := TypeCat.ofHom fun s ↦
    chainOfPair T (x.app n s) (c.app n s)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h n) s)
  naturality m n φ := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    let W := (SimplexCategory.toCat.map φ.unop).toFunctor
    refine (chainOfPair_congr T (a' := W ⋙ x.app m s) (b' := W ⋙ c.app m s)
      (NatTrans.naturality_apply x φ s) (NatTrans.naturality_apply c φ s)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h n) (K.map φ s)) ?_).trans rfl
    exact congrArg (fun t : ComposableArrows D m.unop.len ↦ W ⋙ t)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h m) s : x.app m s ⋙ T = c.app m s ⋙ _)

/-- The chain under a chain of elements of the composite. -/
theorem nerveElementsOfPair_π (h : x ≫ nerveMap T = c ≫ nerveMap (CategoryOfElements.π F)) :
    nerveElementsOfPair T x c h ≫ nerveMap (CategoryOfElements.π (T ⋙ F)) = x := by
  ext n s
  exact CategoryTheory.Functor.hext (fun i ↦ rfl) fun i j g ↦ HEq.rfl

end InfinityCat
