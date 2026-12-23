/-
The graph of a monoidal functor as a bimodule category.
-/
import Canon.Lemmas.TensorCat.MoritaRestrict
import Canon.TensorCat.TC.Bicategory

/-!
# The graph of a monoidal functor

A tensor functor `F : D ⥤ C` makes `C` a bimodule category from `D` to `C`: `d` acts by
`F d ⊗ -` and `C` acts by multiplication on the right.

* `FusionFieldTheory.GraphBimodule F`: the category, with its two actions.
* `FusionFieldTheory.graphBimod`: the finite bimodule category of the functor.
-/

namespace FusionFieldTheory

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

section Category

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]
  {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The underlying category of the graph of `F`: the target category, with the left action
restricted along `F`. -/
abbrev GraphBimodule (F : D ⥤ C) : Type u := RestrictAlong F C

variable (F : D ⥤ C)

/-- The target category acts on the graph from the right by multiplication. -/
instance graphRightAction : MonoidalRightAction C (GraphBimodule F) :=
  inferInstanceAs (MonoidalRightAction C C)

variable [F.Monoidal]

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {F}

/-- The middle pentagon of the graph for the left action. -/
theorem graph_pentagon_left (d d' : D) (m c : C) :
    (δ F d d' ▷ m ≫ (α_ (F.obj d) (F.obj d') m).hom) ▷ c ≫
        (α_ (F.obj d) (F.obj d' ⊗ m) c).hom ≫ F.obj d ◁ (α_ (F.obj d') m c).hom =
      (α_ (F.obj (d ⊗ d')) m c).hom ≫ δ F d d' ▷ (m ⊗ c) ≫
        (α_ (F.obj d) (F.obj d') (m ⊗ c)).hom := by
  rw [comp_whiskerRight, Category.assoc, pentagon, associator_naturality_left_assoc]

/-- The middle triangle of the graph for the left action. -/
theorem graph_triangle_left (m c : C) :
    (α_ (F.obj (𝟙_ D)) m c).hom ≫ η F ▷ (m ⊗ c) ≫ (λ_ (m ⊗ c)).hom =
      (η F ▷ m ≫ (λ_ m).hom) ▷ c := by
  rw [comp_whiskerRight, ← associator_naturality_left_assoc]
  simp

omit [MonoidalCategory D] [F.Monoidal] in
/-- The middle associator of the graph is natural. -/
theorem graph_middle_naturality {d d' : D} {m m' c c' : C} (f : d ⟶ d') (g : m ⟶ m')
    (h : c ⟶ c') :
    ((F.map f ▷ m ≫ F.obj d' ◁ g) ⊗ₘ h) ≫ (α_ (F.obj d') m' c').hom =
      (α_ (F.obj d) m c).hom ≫ F.map f ▷ (m ⊗ c) ≫ F.obj d' ◁ (g ⊗ₘ h) := by
  rw [← tensorHom_def, ← tensorHom_def]
  exact associator_naturality _ _ _

omit [MonoidalCategory D] [F.Monoidal] in
/-- The middle pentagon of the graph for the right action. -/
theorem graph_pentagon_right (d : D) (m c c' : C) :
    (α_ (F.obj d) m (c ⊗ c')).hom ≫ F.obj d ◁ (α_ m c c').inv =
      (α_ (F.obj d ⊗ m) c c').inv ≫ (α_ (F.obj d) m c).hom ▷ c' ≫
        (α_ (F.obj d) (m ⊗ c) c').hom :=
  (regularBimoduleCategory C).pentagon_right (F.obj d) m c c'

omit [MonoidalCategory D] [F.Monoidal] in
/-- The middle triangle of the graph for the right action. -/
theorem graph_triangle_right (d : D) (m : C) :
    (α_ (F.obj d) m (𝟙_ C)).hom ≫ F.obj d ◁ (ρ_ m).hom = (ρ_ (F.obj d ⊗ m)).hom :=
  (regularBimoduleCategory C).triangle_right (F.obj d) m

variable (F)

/-- The middle associator of the graph: the associator of the target category. -/
def graphMiddle (d : D) (m c : C) : (F.obj d ⊗ m) ⊗ c ≅ F.obj d ⊗ (m ⊗ c) := α_ _ _ _

/-- The two actions on the graph commute by the associator. -/
instance graphBimoduleCategory : BimoduleCategory D C (GraphBimodule F) where
  middleAssocIso d m c := graphMiddle F d m c
  middleAssocIso_hom_naturality f g h := graph_middle_naturality (F := F) f g h
  pentagon_left d d' m c := graph_pentagon_left (F := F) d d' m c
  pentagon_right d m c c' := graph_pentagon_right (F := F) d m c c'
  triangle_left m c := graph_triangle_left (F := F) m c
  triangle_right d m := graph_triangle_right (F := F) d m

end Category

variable {k : Type w} [Field k] {D C : FinTensorCat.{w, v, u} k}

/-- The bimodule category of a tensor functor `F : D ⥤ C`: the category `C`, acted on from the
left by `D` through `F` and from the right by itself. -/
noncomputable def graphBimod (F : D.carrier ⥤ C.carrier) [F.Monoidal]
    (hF : IsRightExactLinear k F) : FinBimodCat k D C where
  carrier := GraphBimodule F
  category := C.category
  preadditive := C.preadditive
  linear := C.linear
  leftAction := RestrictAlong.restrictAction
  rightAction := graphRightAction F
  bimodule := graphBimoduleCategory F
  isFiniteAbelian := C.isFiniteAbelian
  leftAction_bilinear := by
    obtain ⟨hA, hL, hP⟩ := hF
    refine ⟨fun d => C.tensor_bilinear.1 (F.obj d), fun m => ?_⟩
    obtain ⟨hA', hL', hP'⟩ := C.tensor_bilinear.2 (m : C.carrier)
    exact ⟨inferInstanceAs (F ⋙ (curriedTensor C.carrier).flip.obj m).Additive,
      inferInstanceAs ((F ⋙ (curriedTensor C.carrier).flip.obj m).Linear k),
      comp_preservesFiniteColimits F ((curriedTensor C.carrier).flip.obj m)⟩
  rightAction_bilinear := ⟨C.tensor_bilinear.2, C.tensor_bilinear.1⟩

end FusionFieldTheory
