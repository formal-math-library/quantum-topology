import Canon.Lemmas.InfinityCat.RelativeNerveEvaluation
import Canon.Lemmas.InfinityCat.RelativeNerveSectionsKernel

/-!
# The relative nerve of a restricted diagram

For a functor `π : I ⥤ J` the nerve relative to `π ⋙ F` is the base change of the nerve relative
to `F` along the nerve of `π`.

## Main definitions and results

* `InfinityCat.RelativeNerve.reindex`
* `InfinityCat.RelativeNerve.isPullback_reindex`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat.Monadicity

noncomputable section

namespace InfinityCat.RelativeNerve

open Export (relativeNerve)

variable {I J : Type u} [SmallCategory I] [SmallCategory J] (π : I ⥤ J) (F : J ⥤ SSet.{u})
  {L : SSet.{u}} (v : L ⟶ nerve I)

/-- A family for the restricted diagram, as a family for the diagram. -/
def pushFamily (φ : Family v (π ⋙ F)) : Family (v ≫ nerveMap π) F where
  val k a := φ.val k a
  compat {k l} ψ x := by
    have h := φ.compat ψ x
    rw [lastTransition_comp_nerveMap v π ψ x]
    exact h

/-- A family for the diagram over a restricted map, as a family for the restricted diagram. -/
def pullFamily (φ : Family (v ≫ nerveMap π) F) : Family v (π ⋙ F) where
  val k a := φ.val k a
  compat {k l} ψ x := by
    have h := φ.compat ψ x
    rw [lastTransition_comp_nerveMap v π ψ x] at h
    exact h

/-- The map to the nerve relative to `F`. -/
def reindex : relativeNerve (π ⋙ F) ⟶ relativeNerve F :=
  (pushFamily π F _ (Family.ofHom (b := Export.relativeNerve.proj (π ⋙ F)) (𝟙 _)
    (Category.id_comp _))).toHom

/-- It lies over the nerve of the functor. -/
theorem reindex_proj :
    reindex π F ≫ Export.relativeNerve.proj F =
      Export.relativeNerve.proj (π ⋙ F) ≫ nerveMap π :=
  Family.toHom_proj _

variable {v}

/-- The family of a composite with `reindex` is that of the map. -/
theorem ofHom_comp_reindex (s : L ⟶ relativeNerve (π ⋙ F))
    (h : s ≫ Export.relativeNerve.proj (π ⋙ F) = v)
    (h' : (s ≫ reindex π F) ≫ Export.relativeNerve.proj F = v ≫ nerveMap π)
    (k : SimplexCategory) (a : L.obj (op k)) :
    (Family.ofHom (s ≫ reindex π F) h').val k a = (Family.ofHom s h).val k a := by
  subst h
  refine (Family.ofHom_comp (reindex π F) (reindex_proj π F) s k a).trans ?_
  refine (congrArg (fun φ : Family _ F => φ.val k (s.app _ a)) (Family.ofHom_toHom _)).trans ?_
  exact (Family.ofHom_comp (𝟙 _) (Category.id_comp _) s k a).symm

/-- **The restricted relative nerve is the base change.** -/
theorem isPullback_reindex :
    IsPullback (reindex π F) (Export.relativeNerve.proj (π ⋙ F)) (Export.relativeNerve.proj F)
      (nerveMap π) := by
  refine ⟨⟨reindex_proj π F⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => (pullFamily π F s.snd (Family.ofHom s.fst s.condition)).toHom)
    (fun s => ?_) (fun s => Family.toHom_proj _) fun s m h₁ h₂ => ?_⟩⟩
  · refine Monadicity.hom_ext (b := s.snd ≫ nerveMap π)
      (by rw [Category.assoc, reindex_proj, ← Category.assoc, Family.toHom_proj]) s.condition
      fun k a => ?_
    refine (ofHom_comp_reindex π F _ (Family.toHom_proj _) _ k a).trans ?_
    exact congrArg (fun φ : Family _ (π ⋙ F) => φ.val k a) (Family.ofHom_toHom _)
  · refine Monadicity.hom_ext (b := s.snd) h₂ (Family.toHom_proj _) fun k a => ?_
    refine ((ofHom_comp_reindex π F m h₂ (by rw [h₁, s.condition]) k a).symm.trans ?_).trans
      (congrArg (fun φ : Family _ (π ⋙ F) => φ.val k a) (Family.ofHom_toHom _)).symm
    exact family_val_congr h₁ _ s.condition a

end InfinityCat.RelativeNerve

end
