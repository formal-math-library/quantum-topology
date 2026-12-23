/-
Endofunctors of the bimodule category of the graph of a monoidal functor.
-/
import Canon.Lemmas.FusionFieldTheory.Boundary.Graph
import Canon.TensorCat.BimoduleFunctorCategory
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Endofunctors of a graph

A bimodule endofunctor `a` of the graph of a monoidal functor `F : D ⥤ C` is multiplication on
the left by `L = a 𝟙`, with isomorphisms `L ⊗ F d ≅ F d ⊗ L` natural and multiplicative in `d`.

* `FusionFieldTheory.graphShift a c`: the isomorphism `a c ≅ a 𝟙 ⊗ c`.
* `FusionFieldTheory.graphExchange a d`: the isomorphism `a 𝟙 ⊗ F d ≅ F d ⊗ a 𝟙`.
* `FusionFieldTheory.graphExchange_μ`: it is multiplicative.
-/

namespace FusionFieldTheory

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k] {D C : FinTensorCat.{w, v, u} k} {F : D.carrier ⥤ C.carrier}
  [F.Monoidal] {hF : IsRightExactLinear k F}

variable (a : graphBimod F hF ⟶ graphBimod F hF)

/-- An endofunctor of the graph as an endofunctor of the target category. -/
noncomputable def graphFunctor : C.carrier ⥤ C.carrier := a.toFunctor

/-- An endofunctor of the graph on objects. -/
noncomputable abbrev graphObj (c : C.carrier) : C.carrier := (graphFunctor a).obj c

/-- An endofunctor of the graph on morphisms. -/
noncomputable abbrev graphMap {c c' : C.carrier} (g : c ⟶ c') : graphObj a c ⟶ graphObj a c' :=
  (graphFunctor a).map g

/-- The isomorphism with the right action. -/
noncomputable def graphRight (m c : C.carrier) : graphObj a (m ⊗ c) ≅ graphObj a m ⊗ c :=
  letI := a.rightLinear
  (Functor.RightLinear.μᵣIso a.toFunctor (C := C.carrier) m c).symm

/-- The isomorphism with the left action, through `F`. -/
noncomputable def graphLeft (d : D.carrier) (m : C.carrier) :
    graphObj a (F.obj d ⊗ m) ≅ F.obj d ⊗ graphObj a m :=
  letI := a.leftLinear
  (Functor.LeftLinear.μₗIso a.toFunctor (C := D.carrier) d m).symm

/-- The left isomorphism is natural in the acting object. -/
theorem graphLeft_naturality {d d' : D.carrier} (g : d ⟶ d') (m : C.carrier) :
    graphMap a (F.map g ▷ m) ≫ (graphLeft a d' m).hom =
      (graphLeft a d m).hom ≫ F.map g ▷ graphObj a m :=
  δₗ_naturality_left (F := a.toFunctor) g m

/-- The left isomorphism is natural in the object acted on. -/
theorem graphLeft_naturality_right (d : D.carrier) {m m' : C.carrier} (g : m ⟶ m') :
    graphMap a (F.obj d ◁ g) ≫ (graphLeft a d m').hom =
      (graphLeft a d m).hom ≫ F.obj d ◁ graphMap a g :=
  δₗ_naturality_right (F := a.toFunctor) d g

/-- The right isomorphism is natural in the acting object. -/
theorem graphRight_naturality (m : C.carrier) {c c' : C.carrier} (g : c ⟶ c') :
    graphMap a (m ◁ g) ≫ (graphRight a m c').hom =
      (graphRight a m c).hom ≫ graphObj a m ◁ g :=
  δᵣ_naturality_right (F := a.toFunctor) m g

/-- The right isomorphism is natural in the object acted on. -/
theorem graphRight_naturality_left {m m' : C.carrier} (g : m ⟶ m') (c : C.carrier) :
    graphMap a (g ▷ c) ≫ (graphRight a m' c).hom =
      (graphRight a m c).hom ≫ graphMap a g ▷ c :=
  δᵣ_naturality_left (F := a.toFunctor) g c

/-- The right isomorphism is associative. -/
theorem graphRight_assoc (m c c' : C.carrier) :
    graphMap a (α_ m c c').hom ≫ (graphRight a m (c ⊗ c')).hom =
      (graphRight a (m ⊗ c) c').hom ≫ (graphRight a m c).hom ▷ c' ≫
        (α_ (graphObj a m) c c').hom := by
  have h : (graphRight a m (c ⊗ c')).hom ≫ (α_ (graphObj a m) c c').inv =
      graphMap a (α_ m c c').inv ≫ (graphRight a (m ⊗ c) c').hom ≫
        (graphRight a m c).hom ▷ c' :=
    δᵣ_associativity (F := a.toFunctor) m c c'
  rw [← Category.assoc (graphRight a (m ⊗ c) c').hom, ← Iso.comp_inv_eq, Category.assoc, h,
    ← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- The left isomorphism at a tensor product. -/
theorem graphLeft_tensor (d d' : D.carrier) (m : C.carrier) :
    graphMap a (μ F d d' ▷ m) ≫ (graphLeft a (d ⊗ d') m).hom =
      graphMap a (α_ (F.obj d) (F.obj d') m).hom ≫ (graphLeft a d (F.obj d' ⊗ m)).hom ≫
        F.obj d ◁ (graphLeft a d' m).hom ≫ (α_ (F.obj d) (F.obj d') (graphObj a m)).inv ≫
          μ F d d' ▷ graphObj a m := by
  have h : (graphLeft a (d ⊗ d') m).hom ≫
        (δ F d d' ▷ graphObj a m ≫ (α_ (F.obj d) (F.obj d') (graphObj a m)).hom) =
      graphMap a (δ F d d' ▷ m ≫ (α_ (F.obj d) (F.obj d') m).hom) ≫
        (graphLeft a d (F.obj d' ⊗ m)).hom ≫ F.obj d ◁ (graphLeft a d' m).hom :=
    δₗ_associativity (F := a.toFunctor) d d' m
  have e : (graphLeft a (d ⊗ d') m).hom = graphMap a (δ F d d' ▷ m ≫ (α_ _ _ m).hom) ≫
      (graphLeft a d (F.obj d' ⊗ m)).hom ≫ F.obj d ◁ (graphLeft a d' m).hom ≫
        (α_ (F.obj d) (F.obj d') (graphObj a m)).inv ≫ μ F d d' ▷ graphObj a m := by
    rw [← reassoc_of% h]
    simp
  rw [e, ← Category.assoc, ← Functor.map_comp, ← comp_whiskerRight_assoc,
    Functor.Monoidal.μ_δ, id_whiskerRight, Category.id_comp]

/-- The two isomorphisms commute through the associator. -/
theorem graph_middle (d : D.carrier) (m c : C.carrier) :
    graphMap a (α_ (F.obj d) m c).hom ≫ (graphLeft a d (m ⊗ c)).hom ≫
        F.obj d ◁ (graphRight a m c).hom =
      (graphRight a (F.obj d ⊗ m) c).hom ≫ (graphLeft a d m).hom ▷ c ≫
        (α_ (F.obj d) (graphObj a m) c).hom :=
  a.middle d m c

/-- An endofunctor of the graph is multiplication by its value at the unit. -/
noncomputable def graphShift (c : C.carrier) :
    graphObj a c ≅ graphObj a (𝟙_ C.carrier) ⊗ c :=
  (graphFunctor a).mapIso (λ_ c).symm ≪≫
    graphRight a (𝟙_ C.carrier) c

/-- The shift is natural. -/
theorem graphShift_naturality {c c' : C.carrier} (g : c ⟶ c') :
    graphMap a g ≫ (graphShift a c').hom =
      (graphShift a c).hom ≫ graphObj a (𝟙_ C.carrier) ◁ g := by
  simp only [graphShift, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [← graphRight_naturality, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    leftUnitor_inv_naturality]

/-- The shift is associative. -/
theorem graphShift_tensor (c c' : C.carrier) :
    (graphRight a c c').hom ≫ (graphShift a c).hom ▷ c' =
      (graphShift a (c ⊗ c')).hom ≫ (α_ _ c c').inv := by
  simp only [graphShift, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, comp_whiskerRight,
    Category.assoc]
  have h := graphRight_assoc a (𝟙_ C.carrier) c c'
  rw [← reassoc_of% (graphRight_naturality_left a (λ_ c).inv c'),
    ← Category.assoc ((graphFunctor a).map (λ_ (c ⊗ c')).inv), Iso.eq_comp_inv]
  simp only [Category.assoc]
  rw [← h, ← Functor.map_comp_assoc, leftUnitor_tensor_inv]

/-- Multiplication by the value at the unit exchanges with the objects `F d`. -/
noncomputable def graphExchange (d : D.carrier) :
    graphObj a (𝟙_ C.carrier) ⊗ F.obj d ≅ F.obj d ⊗ graphObj a (𝟙_ C.carrier) :=
  (graphShift a (F.obj d)).symm ≪≫ (graphFunctor a).mapIso (ρ_ (F.obj d)).symm ≪≫
    graphLeft a d (𝟙_ C.carrier)

/-- The exchange is natural. -/
theorem graphExchange_naturality {d d' : D.carrier} (g : d ⟶ d') :
    graphObj a (𝟙_ C.carrier) ◁ F.map g ≫ (graphExchange a d').hom =
      (graphExchange a d).hom ≫ F.map g ▷ graphObj a (𝟙_ C.carrier) := by
  have h : graphObj a (𝟙_ C.carrier) ◁ F.map g ≫ (graphShift a (F.obj d')).inv =
      (graphShift a (F.obj d)).inv ≫ graphMap a (F.map g) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, graphShift_naturality]
  simp only [graphExchange, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% h, ← Functor.map_comp_assoc, rightUnitor_inv_naturality,
    Functor.map_comp_assoc, graphLeft_naturality]

/-- The exchange determines the left isomorphism. -/
theorem graphLeft_shift (d : D.carrier) (c : C.carrier) :
    (graphLeft a d c).hom ≫ F.obj d ◁ (graphShift a c).hom =
      (graphShift a (F.obj d ⊗ c)).hom ≫ (α_ _ (F.obj d) c).inv ≫
        (graphExchange a d).hom ▷ c ≫ (α_ (F.obj d) _ c).hom := by
  have hs : (graphRight a (F.obj d) c).hom = (graphShift a (F.obj d ⊗ c)).hom ≫
      (α_ _ (F.obj d) c).inv ≫ (graphShift a (F.obj d)).inv ▷ c := by
    rw [← reassoc_of% (graphShift_tensor a (F.obj d) c), hom_inv_whiskerRight, Category.comp_id]
  have hm : (graphLeft a d (𝟙_ C.carrier ⊗ c)).hom ≫
        F.obj d ◁ (graphRight a (𝟙_ C.carrier) c).hom =
      graphMap a (α_ (F.obj d) (𝟙_ C.carrier) c).inv ≫
        (graphRight a (F.obj d ⊗ 𝟙_ C.carrier) c).hom ≫
          (graphLeft a d (𝟙_ C.carrier)).hom ▷ c ≫ (α_ (F.obj d) _ c).hom := by
    rw [← graph_middle, ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id,
      Category.id_comp]
  calc
    _ = graphMap a (F.obj d ◁ (λ_ c).inv) ≫ (graphLeft a d (𝟙_ C.carrier ⊗ c)).hom ≫
          F.obj d ◁ (graphRight a (𝟙_ C.carrier) c).hom := by
      rw [reassoc_of% (graphLeft_naturality_right a d (λ_ c).inv), graphShift,
        Iso.trans_hom, MonoidalCategory.whiskerLeft_comp]
      rfl
    _ = graphMap a ((ρ_ (F.obj d)).inv ▷ c) ≫ (graphRight a (F.obj d ⊗ 𝟙_ C.carrier) c).hom ≫
          (graphLeft a d (𝟙_ C.carrier)).hom ▷ c ≫ (α_ (F.obj d) _ c).hom := by
      rw [hm, ← Functor.map_comp_assoc, triangle_assoc_comp_left_inv]
    _ = _ := by
      rw [reassoc_of% (graphRight_naturality_left a (ρ_ (F.obj d)).inv c), hs, graphExchange]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, comp_whiskerRight,
        Category.assoc]

/-- The exchange is multiplicative. -/
theorem graphExchange_μ (d d' : D.carrier) :
    graphObj a (𝟙_ C.carrier) ◁ μ F d d' ≫ (graphExchange a (d ⊗ d')).hom =
      ((α_ _ _ _).inv ≫ (graphExchange a d).hom ▷ F.obj d' ≫ (α_ _ _ _).hom ≫
        F.obj d ◁ (graphExchange a d').hom ≫ (α_ _ _ _).inv) ≫
          μ F d d' ▷ graphObj a (𝟙_ C.carrier) := by
  have h : graphObj a (𝟙_ C.carrier) ◁ μ F d d' ≫ (graphShift a (F.obj (d ⊗ d'))).inv =
      (graphShift a (F.obj d ⊗ F.obj d')).inv ≫ graphMap a (μ F d d') := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, graphShift_naturality]
  have hk : (graphLeft a d (F.obj d')).hom = (graphShift a (F.obj d ⊗ F.obj d')).hom ≫
      (α_ _ (F.obj d) (F.obj d')).inv ≫ (graphExchange a d).hom ▷ F.obj d' ≫
        (α_ (F.obj d) _ (F.obj d')).hom ≫ F.obj d ◁ (graphShift a (F.obj d')).inv := by
    rw [← reassoc_of% (graphLeft_shift a d (F.obj d')), whiskerLeft_hom_inv, Category.comp_id]
  simp only [graphExchange, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% h, ← Functor.map_comp_assoc, rightUnitor_inv_naturality,
    Functor.map_comp_assoc]
  erw [graphLeft_tensor]
  rw [← Functor.map_comp_assoc, rightUnitor_tensor_inv, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, reassoc_of% (graphLeft_naturality_right a d (ρ_ (F.obj d')).inv), hk]
  simp only [graphExchange, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id_assoc, comp_whiskerRight]

end FusionFieldTheory
