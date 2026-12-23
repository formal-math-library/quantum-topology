import Canon.InfinityCat.EnvelopingAlgebra.ModuleCategory
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Finish
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.FamilyMemberTransport

/-!
# The map that a coCartesian fibration over a cylinder amounts to

Let `P : E ⟶ K × Δ¹` be a coCartesian fibration.  The coCartesian edges over the edges
`{k} × Δ¹`, with their projection to `K`, form a coCartesian fibration, and so does the part of
`E` over the last end.  The map from the first to the second that takes the target is an
isofibration over `K` that preserves coCartesian edges.

## Main results

* `InfinityCat.transportArrows.target_proj`
* `InfinityCat.isCoCartesianFibration_lastPart`
* `InfinityCat.transportArrows.isIsofibration_target`
* `InfinityCat.transportArrows.isCoCartesianEdge_target`
* `InfinityCat.transportArrows.isAssociatedMap_target`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {K E : SSet.{u}} {P : E ⟶ K ⊗ Δ[1]}

/-- The cylinder on an infinity-category is one. -/
theorem quasicategory_cylinder (K : SSet.{u}) [Quasicategory K] : Quasicategory (K ⊗ Δ[1]) :=
  have := ChainColimit.quasicategory_stdSimplex.{u} 1
  quasicategory_tensorObj K Δ[1]

/-- The edges `{k} × Δ¹` of a cylinder. -/
noncomputable abbrev cylinderArrows (K : SSet.{u}) :
    K ⟶ (ihom (Δ[1] : SSet.{u})).obj (K ⊗ Δ[1]) :=
  MonoidalClosed.curry (β_ (Δ[1] : SSet.{u}) K).hom

/-- The ends of the edges `{k} × Δ¹`. -/
theorem cylinderArrows_arrowEnd (K : SSet.{u}) (i : Fin 2) :
    cylinderArrows K ≫ arrowEnd (K ⊗ Δ[1]) i =
      lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
  rw [curry_arrowEnd]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp

variable (P) in
/-- The last part is the base change along the last end. -/
theorem isPullback_lastPart :
    IsPullback (lastPart P).ι (lastPart.proj P) P
      (cylinderArrows K ≫ arrowEnd (K ⊗ Δ[1]) 1) := by
  have h := isPullback_fibre_snd (P ≫ fst K Δ[1]) (P ≫ snd K Δ[1]) (stdSimplex.obj₀Equiv.symm 1)
  rwa [← comp_lift, lift_fst_snd, Category.comp_id, ← cylinderArrows_arrowEnd] at h

/-- The last part is a coCartesian fibration. -/
theorem isCoCartesianFibration_lastPart (hP : IsCoCartesianFibration P) :
    IsCoCartesianFibration (lastPart.proj P) :=
  hP.of_isPullback (isPullback_lastPart P)

namespace transportArrows

variable (P) in
/-- The target as a vertex of `E`. -/
theorem target_ι : target P ≫ (lastPart P).ι = coCartesianArrowsOver.finish _ _ :=
  Subcomplex.lift_ι _ _

variable (P) in
/-- The map to the targets lies over the base. -/
theorem target_proj : target P ≫ lastPart.proj P = proj P := by
  rw [← Category.assoc, target_ι, ← Category.assoc, coCartesianArrowsOver.finish_comp,
    Category.assoc, cylinderArrows_arrowEnd, lift_fst, Category.comp_id]

/-- **The map to the targets is an isofibration.** -/
theorem isIsofibration_target [Quasicategory K] (hP : IsCoCartesianFibration P) :
    IsIsofibration (target P) :=
  have := quasicategory_cylinder K
  coCartesianArrowsOver.isIsofibration_of_isPullback hP (isPullback_lastPart P) (target_ι P)
    (target_proj P)

/-- The map to the targets preserves coCartesian edges. -/
theorem isCoCartesianEdge_target [Quasicategory K] (hP : IsCoCartesianFibration P)
    {e : (transportArrows P) _⦋1⦌} (he : IsCoCartesianEdge (proj P) e) :
    IsCoCartesianEdge (lastPart.proj P) ((target P).app _ e) := by
  have := quasicategory_cylinder K
  refine IsCoCartesianEdge.of_isPullback (isPullback_lastPart P) ?_
  rw [← NatTrans.comp_app_apply, target_ι]
  exact coCartesianArrowsOver.isCoCartesianEdge_finish hP
    ((coCartesianArrowsOver.isCoCartesianEdge_proj_iff hP e).1 he)

/-- The map to the targets is associated to the coCartesian fibration. -/
theorem isAssociatedMap_target (hP : IsCoCartesianFibration P) :
    IsAssociatedMap P (lastPart.proj P) (target P) := by
  have := (coCartesianArrowsOver.isCoCartesianFibration_proj (g := cylinderArrows K) hP).1
  have := (isCoCartesianFibration_lastPart hP).1
  refine ⟨𝟙 _, 𝟙 _, ?_, CatTransfer.isEquivalenceOver_refl _, ?_⟩
  · rw [target_proj]
    exact CatTransfer.isEquivalenceOver_refl _
  · rw [Category.id_comp, Category.comp_id]
    exact CatTransfer.areNaturallyEquivalentOver_rfl _

end transportArrows

end InfinityCat
