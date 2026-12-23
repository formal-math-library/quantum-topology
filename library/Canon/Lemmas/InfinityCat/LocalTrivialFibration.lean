import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.LeftStraighten.PushforwardRetract
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.InfinityCat.PathFibreProduct.Invariance

/-!
# Locality along trivial fibrations over the base

A trivial fibration over the base has a section and a contraction onto it, so it is a homotopy
equivalence over the base and its source is local along a map exactly when its target is.

## Main results

* `SSet.isLocalAlong_iff_of_rlp`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite InfinityCat

noncomputable section

namespace SSet

variable {B : SSet.{u}} {P X T T' : Over B}

/-- **Locality is invariant under trivial fibrations over the base.** -/
theorem isLocalAlong_iff_of_rlp (p : P ⟶ X) (hX : leftFibrations X.hom)
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p.left) (g : T ⟶ T') :
    IsLocalAlong g P ↔ IsLocalAlong g X := by
  have hP : leftFibrations P.hom := Over.w p ▸
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (leftFibrations.of_rlp_monomorphisms hp) hX
  obtain ⟨σ, -, hσ⟩ := InfinityCat.exists_lift_of_rlp_mono hp
    (⊥ : X.left.Subcomplex).ι (SSet.Subcomplex.isInitialBot.to P.left) (𝟙 X.left)
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  have hσh : σ ≫ P.hom = X.hom := by rw [← Over.w p, reassoc_of% hσ]
  obtain ⟨H, hH, hH₀, hH₁, -⟩ := LeftStraighten.exists_contraction_of_section hp hσ
  have hHh : H ≫ P.hom = fst _ _ ≫ P.hom := by rw [← Over.w p, reassoc_of% hH]
  have he : ∀ {S : SSet.{u}} (r : S ⟶ B),
      HigherCat.IsWeakEquivalence (mapOver.postcomp r σ hσh) := fun {S} r =>
    mapOver.isWeakEquivalence_postcomp r σ hσh p.left (Over.w p) (fst _ _)
      ((ι₀_fst _).trans hσ.symm) (ι₁_fst _) rfl H hH₀ hH₁ hHh
  have := hP.kanComplex_mapOver T.hom
  have := hP.kanComplex_mapOver T'.hom
  have := hX.kanComplex_mapOver T.hom
  have := hX.kanComplex_mapOver T'.hom
  rw [isLocalAlong_iff_isEquivalence_precomp, isLocalAlong_iff_isEquivalence_precomp,
    isEquivalence_iff_isWeakEquivalence, isEquivalence_iff_isWeakEquivalence]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine HigherCat.IsWeakEquivalence.of_comp_right (he T.hom) ?_
    rw [← mapOver.postcomp_precomp]
    exact (he T'.hom).comp h
  · refine HigherCat.IsWeakEquivalence.of_comp_left (he T'.hom) ?_
    rw [mapOver.postcomp_precomp]
    exact h.comp (he T.hom)

end SSet
