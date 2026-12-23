import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.LevelwiseEquivalence
import Canon.Lemmas.HigherCat.BicharacterDelooping
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.BicharacterLoops

/-!
# The double delooping of a bicharacter with one object is a 3-fold Segal space

Every configuration of a bicharacter is isomorphic to one that is trivial at every single vertex,
and chains of arrows in a groupoid are isomorphic to constant chains. So the 3-uple simplicial
space of the classification diagrams of these configurations is levelwise equivalent to the
diagram of the nerves of all configurations, which is a 2-fold delooping.

## Main results

* `HigherFusion.BicharacterLoops.isNFoldSegal_space`: the simplicial space is 3-fold Segal.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bicharacter

noncomputable section

namespace HigherFusion.BicharacterLoops

/-- The inclusion of the core of a groupoid is an equivalence. -/
instance {G : Type*} [Category G] [IsGroupoid G] : (Core.inclusion G).IsEquivalence where
  full := ⟨fun f => ⟨⟨@asIso _ _ _ _ f (IsGroupoid.all_isIso f)⟩, rfl⟩⟩
  essSurj := ⟨fun x => ⟨⟨x⟩, ⟨Iso.refl _⟩⟩⟩

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B] (c : A →+ A →+ B)

/-- Every configuration is trivial at every vertex. -/
instance (P Q : Type) : (isNormal c P Q).ι.IsEquivalence where
  essSurj := ⟨fun s => ⟨⟨s, s.φ_self⟩, ⟨Iso.refl _⟩⟩⟩

instance (a b : SimplexCategory) : IsGroupoid (Grid c a b) where
  all_isIso f := (isIso_iff_of_reflects_iso f (ObjectProperty.ι _)).1 inferInstance

/-- The nerves of the groupoids of configurations, constant in the last direction. -/
def gridNerves : NUpleSimplicialSpace.{u} 3 where
  obj m := nerve (Core (Grid c (m.unop 0) (m.unop 1)))
  map θ := nerveMap (gridRestrict (c := c) (θ.unop 0) (θ.unop 1)).core
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Configurations as constant chains. -/
def constChains : gridNerves c ⟶ space c where
  app m := nerveMap (Functor.const (Fin ((m.unop 2).len + 1))).core
  naturality _ _ _ := rfl

/-- The configurations that are trivial at every vertex among all configurations. -/
def toDelooping : gridNerves c ⟶ delooping c where
  app _ := nerveMap (Core.inclusion _ ⋙ (isNormal c _ _).ι)
  naturality _ _ _ := rfl

/-- **The double delooping with one object and one arrow is a 3-fold Segal space.** -/
theorem isNFoldSegal_space : IsNFoldSegal (space c) := by
  have kN : ∀ m, SSet.KanComplex ((gridNerves c).obj m) := fun m =>
    kanComplex_nerve_of_groupoid (Core (Grid c (m.unop 0) (m.unop 1)))
  refine (FurtherTheory.FusionLoops.HigherCat.isNFoldSegal_iff_of_levelwise (constChains c) kN
    (fun m => kanComplex_isoNerve_obj (Grid c (m.unop 0) (m.unop 1)) _) fun m => ?_).1
    ((FurtherTheory.FusionLoops.HigherCat.isNFoldSegal_iff_of_levelwise (toDelooping c) kN
      (fun m => kanComplex_nerve_of_groupoid (Config c _ _)) fun m => ?_).2
      (isKMonoidal_delooping (c := c)).1.1)
  · have := isEquivalence_const_fin (Grid c (m.unop 0) (m.unop 1)) (m.unop 2).len
    have : ((Functor.const (Fin ((m.unop 2).len + 1))).core :
        Core (Grid c (m.unop 0) (m.unop 1)) ⥤ _).IsEquivalence :=
      (Functor.asEquivalence (Functor.const (Fin ((m.unop 2).len + 1)))).core.isEquivalence_functor
    exact isWeakEquivalence_nerveMap_of_isEquivalence (Functor.const _).core
  · exact isWeakEquivalence_nerveMap_of_isEquivalence (Core.inclusion _ ⋙ (isNormal c _ _).ι)

end HigherFusion.BicharacterLoops
