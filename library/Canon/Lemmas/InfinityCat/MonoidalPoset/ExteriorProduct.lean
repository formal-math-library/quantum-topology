import Canon.Lemmas.InfinityCat.ModuleExteriorProduct.Value
import Canon.Lemmas.InfinityCat.MonoidalPoset.ConstantPairs
import Canon.Lemmas.InfinityCat.MonoidalPoset.Tensor
import Canon.Lemmas.InfinityCat.SymmetricMonoidal

/-!
# External products in a monoidal poset

A monoidal poset acts on itself.  Over the point, the external product of two elements is their
product.  The unit is a symmetric monoidal functor out of the point, and of the maps that are
constant at an element the unit alone is the external product of two copies of it.

## Main definitions and results

* `InfinityCat.MonoidalPoset.pair`, `InfinityCat.MonoidalPoset.value_pair`
* `InfinityCat.MonoidalPoset.isExternalTensorProduct_constant_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.OrderedMonoidModule (proj point)

namespace InfinityCat.MonoidalPoset

variable {G : Type u} [CommMonoid G] [PartialOrder G] [MulLeftMono G]

/-- The marked entry of the element `t` is `t`. -/
theorem marked_objectOver (φ : Fin 2 → Option Unit) (t : G) :
    (NMarked.relabel φ ≫ objectOver t ≫ functorModule.marked (proj G) (unitMap G)).app _
      (NMarked.pt 0) = point t := by
  have h := objectOver_fst t
  have e : NMarked.relabel φ ≫ objectOver t ≫ functorModule.marked (proj G) (unitMap G) =
      nerveMap (MarkedFin.relabel φ ⋙ objectFunctor t ⋙ family G) := by
    simp only [reassoc_of% h, object_family]
    rfl
  rw [e]
  refine (nerveMap_pt _).trans (congrArg (fun v => nerveEquiv.symm
    (OrderedElements.mk (FinPtd.of.{u} 1) v)) (funext fun i => ?_))
  obtain rfl : i = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
  exact Pi.mulSingle_eq_same (M := fun _ => G) (Fin.last 0) t

/-- The element lies over the marked sets. -/
theorem objectOver_toBase (t : G) :
    objectOver t ≫ functorModule.toBase (proj G) (unitMap G) = 𝟙 _ :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (objectOver_fst t)).trans (object_toBase t))

/-- The points of the marked set act on the element. -/
theorem relabel_objectOver_toAlgebra (φ : Fin 2 → Option Unit) (t : G) :
    (NMarked.relabel φ ≫ objectOver t) ≫ functorModule.toAlgebra (proj G) (unitMap G) =
      NMarked.collapse := by
  have h : objectOver t ≫ functorModule.toAlgebra (proj G) (unitMap G) = NMarked.collapse :=
    objectOver_snd t
  rw [Category.assoc, h, PointPairs.relabel_collapse]

/-- The pair of two elements. -/
noncomputable def pair (b c : G) :
    NMarked.{u} (Fin 2) ⟶ functorPairs (proj G) (proj G) (unitMap G) (unitMap G) :=
  bilinearDomain.pair (NMarked.relabel NMarked.keepFst ≫ objectOver b)
    (NMarked.relabel NMarked.keepSnd ≫ objectOver c) (𝟙 _)
    (by rw [Category.assoc, objectOver_toBase, Category.comp_id, Category.id_comp])
    (by rw [Category.assoc, objectOver_toBase, Category.comp_id, Category.id_comp])
    ((relabel_objectOver_toAlgebra _ b).trans (relabel_objectOver_toAlgebra _ c).symm)

/-- **The external product of two elements is their product.** -/
theorem value_pair {P : functorPairs (proj G) (proj G) (unitMap G) (unitMap G) ⟶
      functorModule (proj G) (unitMap G)}
    (hP : IsExternalTensorProduct (proj G) (proj G) (proj G) (unitMap G) (unitMap G) (unitMap G)
      (𝟙 _) (𝟙 _) P) (b c : G) :
    (pair b c ≫ P ≫ functorModule.marked (proj G) (unitMap G)).app _ (NMarked.pt 0) =
      point (b * c) := by
  have e : pair b c ≫ bilinearDomain.toBase _ _ _ _ = 𝟙 _ := bilinearDomain.pair_toBase
  have hx : (bilinearDomain.toBase _ _ _ _).app _ ((pair b c).app _ (NMarked.pt 0)) =
      NMarked.pt 0 := ConcreteCategory.congr_hom (NatTrans.congr_app e _) _
  have h := hP.isTensorOf hx
  have h₁ : (pair b c ≫ bilinearDomain.fstVar _ _ _ _ ≫
      functorModule.marked (proj G) (unitMap G) ≫ 𝟙 _).app _ (NMarked.pt 0) = point b := by
    rw [Category.comp_id, pair, bilinearDomain.pair_fstVar_assoc, Category.assoc]
    exact marked_objectOver _ b
  have h₂ : (pair b c ≫ bilinearDomain.sndVar _ _ _ _ ≫
      functorModule.marked (proj G) (unitMap G) ≫ 𝟙 _).app _ (NMarked.pt 0) = point c := by
    rw [Category.comp_id, pair, bilinearDomain.pair_sndVar_assoc, Category.assoc]
    exact marked_objectOver _ c
  have h₃ := (OrderedMonoidModule.isTensorOf_iff ![b, c] _).1 (by
    refine (congrArg (IsTensorOf (proj G) · _) (funext fun i => ?_)).mp h
    fin_cases i
    exacts [h₁, h₂])
  exact h₃.trans (congrArg point (Fin.prod_univ_two _))

/-- The unit of a monoidal poset is the external product of two copies of it. -/
theorem isExternalTensorProduct_constant_one :
    IsExternalTensorProduct (𝟙 NFin.{u}) (𝟙 NFin) (proj G) (𝟙 NFin) (𝟙 NFin) (unitMap G)
      (unitMap G) (unitMap G) (PointPairs.constant 1) := by
  have hid : IsSymmetricMonoidal (𝟙 NFin.{u}) := inferInstance
  have hid' : IsSymMonFunctor (𝟙 NFin.{u}) (𝟙 _) (𝟙 _) := ⟨Category.id_comp _, fun _ he => he⟩
  have hu := isSymMonFunctor_unitMap G
  exact ⟨⟨hu.1.symm ▸ hid, hid, hid,
      (OrderedMonoidModule.isCommutativeModule G).isSymmetricMonoidal⟩,
    ⟨hu.1.symm ▸ hid', hu.1.symm ▸ hid', hu, hu, Category.id_comp _, Category.id_comp _⟩,
    ⟨PointPairs.constant_toBase 1, PointPairs.constant_toAlgebra 1,
      fun e _ => isCoCartesianEdge_objectOver 1 _⟩, _, _, PointPairs.object_one_arrow,
    PointPairs.hasCoCartesianEdges_forget 1, PointPairs.hasCoCartesianEdges_merge 1⟩

/-- **The external product of two copies of the unit** is the unit alone. -/
theorem isExternalTensorProduct_constant_iff (t : G) :
    IsExternalTensorProduct (𝟙 NFin.{u}) (𝟙 NFin) (proj G) (𝟙 NFin) (𝟙 NFin) (unitMap G)
      (unitMap G) (unitMap G) (PointPairs.constant t) ↔ t = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ isExternalTensorProduct_constant_one⟩
  obtain ⟨c, hc⟩ : ∃ c : NMarked.{u} (Fin 2) ⟶ functorPairs (𝟙 NFin) (𝟙 NFin) (𝟙 NFin) (𝟙 NFin),
    c ≫ bilinearDomain.toBase _ _ _ _ = 𝟙 _ := PointPairs.exists_section
  have h₀ : functorModule.marked (𝟙 NFin.{u}) (𝟙 NFin) =
      functorModule.toBase (𝟙 NFin) (𝟙 NFin) ≫ selfModule.withMarked :=
    (Category.comp_id _).symm.trans (functorModule.marked_comp _ _)
  have h₁ (φ : Fin 2 → Option Unit)
      {v : functorPairs (𝟙 NFin.{u}) (𝟙 NFin) (𝟙 NFin) (𝟙 NFin) ⟶ functorModule (𝟙 NFin) (𝟙 NFin)}
      (hv : v ≫ functorModule.toBase (𝟙 NFin) (𝟙 NFin) =
        bilinearDomain.toBase _ _ _ _ ≫ NMarked.relabel φ) :
      (c ≫ v ≫ functorModule.marked (𝟙 NFin) (𝟙 NFin) ≫ unitMap G).app _ (NMarked.pt 0) =
        point 1 := by
    rw [h₀, Category.assoc, reassoc_of% hv, reassoc_of% hc]
    exact nerveMap_pt (MarkedFin.relabel φ ⋙ MarkedFin.withMarked ⋙ unitFunctor G)
  have e : c ≫ PointPairs.constant t = NMarked.relabel NMarked.keepBoth ≫ objectOver t :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hc).trans (Category.id_comp _))
  have h₂ := (congrArg (fun φ : NMarked.{u} (Fin 2) ⟶ functorModule (proj G) (unitMap G) =>
    (φ ≫ functorModule.marked (proj G) (unitMap G)).app _ (NMarked.pt 0)) e).trans
      (marked_objectOver _ t)
  have ht := (OrderedMonoidModule.isTensorOf_iff ![(1 : G), 1] _).1 (by
    refine (congrArg (IsTensorOf (proj G) · _) (funext fun i => ?_)).mp
      (h.isTensorOf (ConcreteCategory.congr_hom (NatTrans.congr_app hc _) _))
    fin_cases i
    exacts [h₁ _ (bilinearDomain.fstVar_comp _ _ _ _), h₁ _ (bilinearDomain.sndVar_comp _ _ _ _)])
  exact (OrderedMonoidModule.point_injective (h₂.symm.trans ht)).trans (by simp)

end InfinityCat.MonoidalPoset
