import Canon.Lemmas.InfinityCat.KanExtension.ReflectiveCone
import Canon.Lemmas.InfinityCat.KanExtension.Transitivity

/-!
# Colimit cones along embeddings with reflective image

Let `S : K' ⥤ K` be fully faithful and injective on objects, such that every object outside its
image has a reflection into the image.  A cone on `K` is a colimit cone exactly when its pullback
along `S` is one.

## Main results

* `InfinityCat.Reflective.isColimitOver_of_comp_embedding`
* `InfinityCat.Reflective.isColimitOver_comp_embedding`
-/

universe u

open CategoryTheory Simplicial SSet
open InfinityCat.NerveCone

namespace InfinityCat.Reflective

variable {K K' : Type u} [Category.{0} K] [Category.{0} K'] (S : K' ⥤ K) [S.Full] [S.Faithful]
  {X T : SSet.{u}} {p : X ⟶ T} [InnerFibration p]

/-- The objects in the image of a functor. -/
abbrev inImage : ObjectProperty K := fun a ↦ ∃ b, S.obj b = a

omit [S.Full] [S.Faithful] in
/-- The embedding onto its image is a bijection on objects. -/
theorem lift_inImage_bijective (hinj : Function.Injective S.obj) :
    Function.Bijective ((inImage S).lift S fun b ↦ ⟨b, rfl⟩).obj :=
  ⟨fun _ _ h ↦ hinj (congrArg ObjectProperty.FullSubcategory.obj h),
    fun ⟨_, b, hb⟩ ↦ ⟨b, ObjectProperty.FullSubcategory.ext hb⟩⟩

omit [S.Full] [S.Faithful] in
/-- Restricting a cone along an embedding factors through the image. -/
theorem mapPair_lift_comp_inclFull :
    Join.mapPair ((inImage S).lift S fun b ↦ ⟨b, rfl⟩) (𝟭 (Fin 1)) ⋙ inclFull (inImage S) 0 =
      Join.mapPair S (𝟭 (Fin 1)) := by
  refine CategoryTheory.Functor.hext (fun z ↦ ?_) fun z z' φ ↦ ?_
  · cases z <;> rfl
  · cases φ <;> rfl

variable {S} (hinj : Function.Injective S.obj) (hS : HasReflections (inImage S))
  {F : nerve (Join K (Fin 1)) ⟶ X}

include hinj hS

/-- A cone is a colimit cone if its pullback along an embedding with reflective image is one. -/
theorem isColimitOver_of_comp_embedding
    (h : IsColimitOver p (nerveMap (Join.mapPair S (𝟭 (Fin 1))) ≫ F)) : IsColimitOver p F := by
  refine isColimitOver_of_restrict hS ((NerveCone.isColimitOver_comp_iff.{0, u}
    ((inImage S).lift S fun b ↦ ⟨b, rfl⟩) (lift_inImage_bijective S hinj)).1 ?_)
  exact (congrArg (fun Φ ↦ IsColimitOver p (nerveMap Φ ≫ F))
    (mapPair_lift_comp_inclFull S)).mpr h

/-- The pullback of a colimit cone along an embedding with reflective image is one. -/
theorem isColimitOver_comp_embedding [Quasicategory T] (h : IsColimitOver p F) :
    IsColimitOver p (nerveMap (Join.mapPair S (𝟭 (Fin 1))) ≫ F) :=
  (congrArg (fun Φ ↦ IsColimitOver p (nerveMap Φ ≫ F)) (mapPair_lift_comp_inclFull S)).mp
    ((NerveCone.isColimitOver_comp_iff.{0, u} _ (lift_inImage_bijective S hinj)).2
      (isColimitOver_restrict hS h))

end InfinityCat.Reflective
