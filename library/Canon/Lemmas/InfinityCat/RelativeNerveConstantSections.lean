import Canon.Lemmas.InfinityCat.ReflectiveRestriction
import Canon.Lemmas.InfinityCat.RelativeNerveConstantsOn
import Canon.Lemmas.InfinityCat.RelativeNerveReindex
import Canon.Lemmas.InfinityCat.RelativeNerveSectionsKernel
import Canon.Lemmas.InfinityCat.StronglyInitialContraction
import Canon.Lemmas.InfinityCat.Boundary

/-!
# Constant sections of a relative nerve along maps to the nerve

A map from a constant diagram to a diagram gives sections of its relative nerve over every map to
the nerve.  They are natural in the map, in the diagram and in the category, and over a category
with an initial object the constants of the value there are all sections up to homotopy.

## Main definitions and results

* `InfinityCat.RelativeNerve.constantSectionsOn`
* `InfinityCat.RelativeNerve.isWeakEquivalence_constantSectionsOn_initial`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat.Monadicity

noncomputable section

namespace InfinityCat.RelativeNerve

open Export (relativeNerve)

variable {I J : Type u} [SmallCategory I] [SmallCategory J] {K L B : SSet.{u}}

section

variable {F G : I ⥤ SSet.{u}} (c : (Functor.const I).obj B ⟶ F) (b : K ⟶ nerve I)

theorem constant_compat {k l : SimplexCategory} (ψ : l ⟶ k) (a : K.obj (op k)) :
    (c.app (lastObj b (K.map ψ.op a)) : B ⟶ F.obj _) ≫ F.map (lastTransition b ψ a) =
      c.app (lastObj b a) :=
  (c.naturality (lastTransition b ψ a)).symm.trans (Category.id_comp _)

/-- The constant sections over a map to the nerve. -/
def constantSectionsOn : B ⟶ mapOver b (Export.relativeNerve.proj F) :=
  constantsOn b (fun _ a => c.app (lastObj b a)) (constant_compat c b)

/-- Constant sections restrict to constant sections. -/
theorem constantSectionsOn_precomp (g : L ⟶ K) {b' : L ⟶ nerve I} (hg : g ≫ b = b') :
    constantSectionsOn c b ≫ mapOver.precomp g hg (Export.relativeNerve.proj F) =
      constantSectionsOn c b' := by
  subst hg
  exact constantsOn_precomp_eq b _ _ g _ _ fun _ _ => rfl

/-- Constant sections follow a map of diagrams. -/
theorem constantSectionsOn_postcomp (α : F ⟶ G) :
    constantSectionsOn c b ≫ mapOver.postcomp b (nerveMapNat α) (nerveMapNat_proj α) =
      constantSectionsOn (c ≫ α) b := by
  refine eq_constantsOn _ _ _ _ fun k p => ?_
  have h : (K ◁ (constantSectionsOn c b ≫
      mapOver.postcomp b (nerveMapNat α) (nerveMapNat_proj α))) ≫ mapOver.ev b _ =
      (constantsFamily b (fun _ a => c.app (lastObj b a)) (constant_compat c b)).toHom ≫ nerveMapNat α := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_postcomp_ev,
      ← Category.assoc]
    exact congrArg (· ≫ nerveMapNat α) (whiskerLeft_constantsOn_ev _ _ _)
  simp only [h]
  refine (Family.ofHom_nerveMapNat α _ (Family.toHom_proj _) k p).trans ?_
  exact congrArg ((α.app _).app (op k))
    (congrArg (fun φ : Family _ F => φ.val k p)
      (constantsFamily b (fun _ a => c.app (lastObj b a)) (constant_compat c b)).ofHom_toHom)

/-- Constant sections are natural in the parameters. -/
theorem comp_constantSectionsOn {B' : SSet.{u}} (f : B' ⟶ B) :
    f ≫ constantSectionsOn c b = constantSectionsOn ((Functor.const I).map f ≫ c) b :=
  comp_constantsOn b _ _ f

end

section Reindex

variable (π : I ⥤ J) (F : J ⥤ SSet.{u}) (c : (Functor.const J).obj B ⟶ F) (v : K ⟶ nerve I)

/-- A map from a constant diagram, restricted along a functor. -/
def restrictConstant : (Functor.const I).obj B ⟶ π ⋙ F where
  app i := c.app (π.obj i)
  naturality _ _ f := c.naturality (π.map f)

/-- Constant sections are those of the restricted diagram. -/
theorem constantSectionsOn_reindex :
    constantSectionsOn (restrictConstant π F c) v ≫
        (mapOverIsoOfIsPullback (isPullback_reindex π F) v).hom =
      constantSectionsOn c (v ≫ nerveMap π) := by
  refine eq_constantsOn _ _ _ _ fun k p => ?_
  have h : (K ◁ (constantSectionsOn (restrictConstant π F c) v ≫
      (mapOverIsoOfIsPullback (isPullback_reindex π F) v).hom)) ≫ mapOver.ev _ _ =
      (constantsFamily v (fun _ a => (restrictConstant π F c).app (lastObj v a))
      (constant_compat (restrictConstant π F c) v)).toHom ≫ reindex π F := by
    rw [mapOverIsoOfIsPullback, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      mapOver.whiskerLeft_curry_ev, ← Category.assoc]
    exact congrArg (· ≫ reindex π F) (whiskerLeft_constantsOn_ev _ _ _)
  simp only [h]
  refine (ofHom_comp_reindex π F _ (Family.toHom_proj _) _ k p).trans ?_
  exact congrArg (fun φ : Family _ (π ⋙ F) => φ.val k p)
    (constantsFamily v (fun _ a => (restrictConstant π F c).app (lastObj v a))
      (constant_compat (restrictConstant π F c) v)).ofHom_toHom

end Reindex

section Initial

variable (F : I ⥤ SSet.{u}) {i₀ : I} (hi₀ : IsInitial i₀)

/-- The value at an initial object, as constants. -/
def initialConstant : (Functor.const I).obj (F.obj i₀) ⟶ F where
  app i := F.map (hi₀.to i)
  naturality _ j f := (Category.id_comp _).trans
    ((congrArg F.map (hi₀.hom_ext (hi₀.to j) (hi₀.to _ ≫ f))).trans (F.map_comp _ _))

/-- **Over a category with an initial object the constants of the value there are all sections.** -/
theorem isWeakEquivalence_constantSectionsOn_initial (hF : ∀ i, KanComplex (F.obj i)) :
    HigherCat.IsWeakEquivalence (constantSectionsOn (initialConstant F hi₀) (𝟙 (nerve I))) := by
  have hv : IsStronglyInitial (X := nerve I) (objVertex i₀) := fun n σ hσ =>
    nerve_boundary_extension_of_isInitial hi₀ n σ hσ
  have : IsIso ((initialConstant F hi₀).app (lastObj (𝟙 (nerve I)) (objVertex i₀))) := by
    have h : hi₀.to (lastObj (𝟙 (nerve I)) (objVertex i₀)) = 𝟙 i₀ := hi₀.hom_ext _ _
    show IsIso (F.map (hi₀.to (lastObj (𝟙 (nerve I)) (objVertex i₀))))
    rw [h]
    exact inferInstanceAs (IsIso (F.map (𝟙 i₀)))
  exact isWeakEquivalence_constantsOn_of_vertex _ (fun _ a => (initialConstant F hi₀).app (lastObj (𝟙 (nerve I)) a))
    (constant_compat (initialConstant F hi₀) _) (objVertex i₀) hF hv.leftAnodyne

end Initial

end InfinityCat.RelativeNerve

end
