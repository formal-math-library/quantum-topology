import Canon.InfinityCat.GammaClassifyingDiagram
import Canon.Lemmas.InfinityCat.KanEdges
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.Quasicategory.CoreNerve
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ClassifyingMap
import Mathlib.CategoryTheory.Category.Cat.CartesianClosed
import Mathlib.CategoryTheory.Monoidal.Closed.Functor

/-!
# The classifying diagram of a category

The proofs form the classifying diagram of a category from the nerves of the groupoids of its
chains, and its maps from functors. The official classifying diagram of the nerve consists of the
families of simplices, over a simplex, whose edges are invertible. A chain of isomorphisms of chains
is such a family, and the two simplicial spaces and their maps correspond.

## Main results

* `Published3.Links.ClassifyingSpace.iso`: the isomorphism of the two simplicial spaces.
* `Published3.Links.ClassifyingSpace.classifyingSpaceMap_comp`: it takes the map of a functor to the
  official one.
-/

open CategoryTheory Simplicial MonoidalCategory MonoidalClosed Opposite

namespace Published3.Links.ClassifyingSpace

noncomputable section

/-! ### Maps between nerves -/

/-- The standard simplex is the nerve of its ordered set of vertices. -/
def simplexIso (m : SimplexCategory) : SSet.stdSimplex.{0}.obj m ≅ nerve (Fin (m.len + 1)) :=
  NatIso.ofComponents (fun _ => Equiv.toIso (SSet.stdSimplex.objEquiv.trans
    { toFun := fun f => (SimplexCategory.toCat.map f).toFunctor
      invFun := fun F => SimplexCategory.Hom.mk F.toOrderHom
      left_inv := fun _ => by ext; rfl
      right_inv := fun _ => rfl })) fun _ => by ext; rfl

theorem simplexIso_naturality {m m' : SimplexCategory} (θ : m' ⟶ m) :
    SSet.stdSimplex.map θ ≫ (simplexIso m).hom =
      (simplexIso m').hom ≫ nerveFunctor.map (SimplexCategory.toCat.map θ) := by
  ext
  rfl

/-- The function complexes as a closed structure. -/
local instance (priority := 2000) closedStructure : MonoidalClosed SSet.{0} :=
  FunctorToTypes.monoidalClosed

local instance : MonoidalClosedFunctor nerveFunctor.{0, 0} :=
  cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts nerveFunctor nerveAdjunction

/-- The nerve of a category of functors consists of the maps between the nerves. -/
def mapsIso (J D : Cat.{0, 0}) : nerveFunctor.obj ((ihom J).obj D) ≅
    (ihom (nerveFunctor.obj J)).obj (nerveFunctor.obj D) :=
  (asIso (expComparison nerveFunctor J).natTrans).app D

theorem mapsIso_right {J D E : Cat.{0, 0}} (G : D ⟶ E) :
    nerveFunctor.map ((ihom J).map G) ≫ (mapsIso J E).hom =
      (mapsIso J D).hom ≫ (ihom (nerveFunctor.obj J)).map (nerveFunctor.map G) :=
  (expComparison nerveFunctor J).natTrans.naturality G

theorem mapsIso_left {J J' D : Cat.{0, 0}} (f : J' ⟶ J) :
    nerveFunctor.map ((pre f).app D) ≫ (mapsIso J' D).hom =
      (mapsIso J D).hom ≫ (pre (nerveFunctor.map f)).app (nerveFunctor.obj D) :=
  (congrArg (fun t => t.natTrans.app D) (expComparison_whiskerLeft nerveFunctor f)).symm

/-- Composition with a functor, in the closed structure of categories. -/
theorem pre_app_eq {J J' D : Cat.{0, 0}} (f : J' ⟶ J) :
    (pre f).app D = ((Functor.whiskeringLeft J' J D).obj f.toFunctor).toCatHom := by
  refine uncurry_injective ((uncurry_pre _ _).trans (Eq.trans ?_ (uncurry_eq _).symm))
  refine Cat.Hom.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => ?_)
  change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

theorem pre_comm {X Y Y' W : SSet.{0}} {f : X ⟶ Y} {g : Y ⟶ W} {f' : X ⟶ Y'} {g' : Y' ⟶ W}
    (h : f ≫ g = f' ≫ g') (Z : SSet.{0}) :
    (pre g).app Z ≫ (pre f).app Z = (pre g').app Z ≫ (pre f').app Z := by
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, ← pre_map, h]

/-- The isomorphism of function complexes given by an isomorphism of the sources. -/
def preIso {X Y : SSet.{0}} (e : X ≅ Y) (Z : SSet.{0}) : (ihom Y).obj Z ≅ (ihom X).obj Z where
  hom := (pre e.hom).app Z
  inv := (pre e.inv).app Z
  hom_inv_id := by
    rw [← NatTrans.comp_app, ← pre_map, e.inv_hom_id, pre_id]
    rfl
  inv_hom_id := by
    rw [← NatTrans.comp_app, ← pre_map, e.hom_inv_id, pre_id]
    rfl

/-! ### Chains as families over a simplex -/

/-- The chains in a category are the maps from a simplex to its nerve. -/
def chainsIso (A : Cat.{0, 0}) (m : SimplexCategory) : nerve (ComposableArrows A m.len) ≅
    (ihom (SSet.stdSimplex.{0}.obj m)).obj (nerve A) :=
  mapsIso (SimplexCategory.toCat.obj m) A ≪≫ preIso (simplexIso m) (nerve A)

/-- Four commuting squares give a fifth. -/
theorem comp_of_squares {C : Type*} [Category* C] {a a' a'' b b' b'' c d e : C} {p : a ⟶ b}
    {q : b ⟶ c} {r : c ⟶ d} {s : d ⟶ e} {x : b ⟶ b'} {g : b' ⟶ d} {s' : b' ⟶ b''} {g' : b'' ⟶ e}
    {y : a ⟶ a'} {t : a' ⟶ b'} {u : a' ⟶ a''} {v : a'' ⟶ b''} (h₁ : p ≫ x = y ≫ t)
    (h₂ : q ≫ r = x ≫ g) (h₃ : t ≫ s' = u ≫ v) (h₄ : g ≫ s = s' ≫ g') :
    (p ≫ q) ≫ r ≫ s = (y ≫ u) ≫ v ≫ g' := by
  rw [Category.assoc, reassoc_of% h₂, h₄, reassoc_of% h₁, reassoc_of% h₃, Category.assoc]

theorem chainsIso_naturality {A B : Cat.{0, 0}} {m m' : SimplexCategory} (G : A ⟶ B)
    (θ : m' ⟶ m) : nerveMap (Canon.chainsFunctor G θ) ≫ (chainsIso B m').hom =
      (chainsIso A m).hom ≫ (pre (SSet.stdSimplex.map θ)).app (nerve A) ≫
        (ihom _).map (nerveMap G.toFunctor) := by
  have h : nerveMap (Canon.chainsFunctor G θ) =
      nerveFunctor.map ((pre (SimplexCategory.toCat.map θ)).app A) ≫
        nerveFunctor.map ((ihom (SimplexCategory.toCat.obj m')).map G) := by
    rw [pre_app_eq]
    rfl
  exact (congrArg (· ≫ (chainsIso B m').hom) h).trans
    (comp_of_squares (mapsIso_left (SimplexCategory.toCat.map θ)) (mapsIso_right G)
      (pre_comm (simplexIso_naturality θ) (nerve A))
      ((pre (simplexIso m').hom).naturality (nerveMap G.toFunctor)))

/-! ### Invertible edges -/

/-- The isomorphism of cores given by an isomorphism of simplicial sets. -/
def coreIso {X Y : SSet.{0}} (e : X ≅ Y) :
    (InfinityCat.core X : SSet.{0}) ≅ (InfinityCat.core Y : SSet.{0}) where
  hom := InfinityCat.coreMap e.hom
  inv := InfinityCat.coreMap e.inv
  hom_inv_id := by rw [← InfinityCat.coreMap_comp, e.hom_inv_id, InfinityCat.coreMap_id]
  inv_hom_id := by rw [← InfinityCat.coreMap_comp, e.inv_hom_id, InfinityCat.coreMap_id]

variable (C D : Type) [SmallCategory C] [SmallCategory D]

/-- The chains of isomorphisms of a category, in the core of its nerve. -/
def coreChains : nerve (Core D) ⟶ (InfinityCat.core (nerve D) : SSet.{0}) :=
  have := Canon.kanComplex_nerve (Core D)
  SSet.Subcomplex.lift (nerveMap (Core.inclusion D)) (InfinityCat.range_le_core_of_kanComplex _)

/-- They are the whole core. -/
theorem isIso_coreChains : IsIso (coreChains D) := by
  have : ∀ m, IsIso ((coreChains D).app m) := fun m =>
    (isIso_iff_bijective _).2 ⟨fun a b h => ?_, fun s => ?_⟩
  · exact NatIso.isIso_of_isIso_app _
  · exact Canon.functor_ext_of_inclusion (congrArg Subtype.val h)
  · refine ⟨SSet.coherentCoreNerve.lift s.1 fun i j h => ?_, Subtype.ext rfl⟩
    exact SSet.coherentCoreNerve.isIso_of_conj _ _ _
      ((InfinityCat.isInvertibleEdge_iff_isIso_homEquiv _).1
        (s.2 (SimplexCategory.mkOfLe i j h.le)))

variable {C D} in
theorem coreChains_naturality (F : C ⥤ D) :
    nerveMap F.core ≫ coreChains D = coreChains C ≫ InfinityCat.coreMap (nerveMap F) :=
  (cancel_mono (InfinityCat.core (nerve D)).ι).1 rfl

/-! ### The two classifying diagrams -/

/-- The isomorphism of the two classifying diagrams in one degree. -/
def levelIso (A : Cat.{0, 0}) (m : SimplexCategoryᵒᵖ) : (Canon.classifyingSpace A).obj m ≅
    (InfinityCat.classifyingDiagram (nerve A)).obj m :=
  @asIso _ _ _ _ _ (isIso_coreChains (ComposableArrows A m.unop.len)) ≪≫
    coreIso (chainsIso A m.unop)

theorem levelIso_naturality {A B : Cat.{0, 0}} {m m' : SimplexCategoryᵒᵖ} (G : A ⟶ B)
    (θ : m ⟶ m') : nerveMap (Canon.chainsFunctor G θ.unop).core ≫ (levelIso B m').hom =
      (levelIso A m).hom ≫ (InfinityCat.classifyingDiagram (nerve A)).map θ ≫
        (InfinityCat.classifyingDiagramMap (nerveMap G.toFunctor)).app m' := by
  have h := congrArg InfinityCat.coreMap (chainsIso_naturality G θ.unop)
  rw [InfinityCat.coreMap_comp, InfinityCat.coreMap_comp, InfinityCat.coreMap_comp] at h
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ InfinityCat.coreMap _)
    (coreChains_naturality _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (coreChains _ ≫ ·) h).trans (Category.assoc _ _ _).symm)))

/-- **Classifying diagrams.** The classifying diagram of a category is isomorphic to the official
classifying diagram of its nerve. -/
def iso (A : Cat.{0, 0}) : Canon.classifyingSpace A ≅ InfinityCat.classifyingDiagram (nerve A) :=
  NatIso.ofComponents (levelIso A) fun {m m'} θ => by
    refine (levelIso_naturality (𝟙 A) θ).trans (congrArg ((levelIso A m).hom ≫ ·) ?_)
    refine (congrArg ((InfinityCat.classifyingDiagram (nerve A)).map θ ≫ ·) ?_).trans
      (Category.comp_id _)
    exact (congrArg InfinityCat.coreMap (CategoryTheory.Functor.map_id _ _)).trans
      (InfinityCat.coreMap_id _)

/-- **Maps of classifying diagrams.** For every functor `G`, under the isomorphisms the map that `G`
gives is the official functor of classifying diagrams applied to the nerve of `G`. -/
theorem classifyingSpaceMap_comp {A B : Cat.{0, 0}} (G : A ⟶ B) :
    Functor.whiskerLeft (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op
        (Canon.SimplicialSpace.classifyingSpaceMap G ≫ (iso B).hom) =
      Functor.whiskerLeft (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op (iso A).hom ≫
        InfinityCat.classifyingSegalSpace.map (nerveFunctor.map G) := by
  refine NatTrans.ext (funext fun m => (levelIso_naturality G (𝟙 _)).trans ?_)
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

end

end Published3.Links.ClassifyingSpace
