import Canon.Lemmas.CobordismGeneral.Localisation.SmallUniverse
import Canon.Lemmas.HigherCat.CylinderFillers
import Canon.Lemmas.HigherCat.SphereLiftEquivalence
import Canon.Lemmas.SSet.ClassesTransport
import Mathlib.CategoryTheory.Adhesive.Basic

/-!
# Weak equivalences detected by homotopy classes of small maps

A map from a small Kan complex to a Kan complex of any size is a weak homotopy equivalence as soon
as it is bijective on free homotopy classes of maps out of small simplicial sets.

## Main result

* `HigherCat.isWeakEquivalence_of_bijective_postcomp`
-/

universe v

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra CobordismGeneral.Localisation
open scoped SSet.modelCategoryQuillen

namespace HigherCat

/-- **A small Kan complex is determined by the homotopy classes of maps to it.**  A map from a small
Kan complex to a Kan complex that is bijective on free homotopy classes of maps out of small
simplicial sets is a weak homotopy equivalence. -/
theorem isWeakEquivalence_of_bijective_postcomp {E T : SSet.{v}} [SSet.KanComplex E]
    [SSet.KanComplex T] (hE : ∀ m, Small.{0} (E.obj m)) (f : E ⟶ T)
    (hf : ∀ B : SSet.{0},
      Function.Bijective (HomotopyClass.postcomp (SSet.uliftFunctor.{v}.obj B) f)) :
    IsWeakEquivalence f := by
  have h (B : SSet.{v}) (hB : ∀ m, Small.{0} (B.obj m)) :
      Function.Bijective (HomotopyClass.postcomp B f) := by
    obtain ⟨K, ⟨i⟩⟩ := exists_iso_ulift B hB
    exact SSet.bijective_postcomp_congr i (hf K)
  refine isWeakEquivalence_of_sphere_lifts f fun n b c hc => ?_
  let P := pushout b ∂Δ[n].ι
  let i : E ⟶ P := pushout.inl _ _
  let j : Δ[n] ⟶ P := pushout.inr _ _
  have w : b ≫ i = ∂Δ[n].ι ≫ j := pushout.condition
  have : Mono i := Adhesive.mono_of_isPushout_of_mono_right (IsPushout.of_hasPushout b ∂Δ[n].ι)
  let g : P ⟶ T := pushout.desc f c hc.symm
  have hi : i ≫ g = f := pushout.inl_desc _ _ _
  have hj : j ≫ g = c := pushout.inr_desc _ _ _
  obtain ⟨r, hr⟩ := (h P (small_pushout_obj b ∂Δ[n].ι hE (small_stdSimplex_obj (.mk n)))).2 (.mk g)
  obtain ⟨r, rfl⟩ := HomotopyClass.mk_surjective r
  -- the map to `E` can be chosen to be the identity on `E`
  obtain ⟨H⟩ := nonempty_homotopy_of_mk_eq ((h E hE).1 (a₁ := .mk (i ≫ r)) (a₂ := .mk (𝟙 E)) (by
    have := HomotopyClass.mk_comp_congr_right i hr
    rw [hi] at this
    exact (congrArg _ (Category.assoc _ _ _)).trans (this.trans (congrArg _
      (Category.id_comp f).symm))))
  obtain ⟨R, hR, hr₀⟩ := exists_cylinder_of_mono i H.h 0 r H.h₀.symm
  obtain ⟨r', hr'⟩ : ∃ r' : P ⟶ E, SSet.ι₁ ≫ R = r' := ⟨_, rfl⟩
  have hi' : i ≫ r' = 𝟙 E := by
    rw [← H.h₁, ← hR, ← hr']
    exact (SSet.ι₁_comp_assoc _ _).symm
  obtain ⟨K⟩ := nonempty_homotopy_of_mk_eq (f := g) (g := r' ≫ f) (hr.symm.trans
    (HomotopyClass.mk_comp_congr_left (k := r) (k' := r') (HomotopyClass.mk_eq_of_homotopy
      { h := R, h₀ := hr₀, h₁ := hr', rel := by ext _ ⟨⟨_, hx⟩, _⟩; simp at hx }) f))
  let a : Δ[n] ⟶ E := j ≫ r'
  have ha : ∂Δ[n].ι ≫ a = b := by
    rw [← Category.comp_id b, ← hi', reassoc_of% w]
  obtain ⟨L, h₀, h₁, hL⟩ := exists_homotopy_of_cylinders ∂Δ[n].ι (j ▷ Δ[1] ≫ K.h)
    ((a ≫ i) ▷ Δ[1] ≫ K.h) (by
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, reassoc_of% ha, w]) (by
      rw [SSet.ι₁_comp_assoc, SSet.ι₁_comp_assoc, K.h₁, Category.assoc, reassoc_of% hi',
        Category.assoc])
  have e₀ : SSet.ι₀ ≫ j ▷ Δ[1] ≫ K.h = c := by rw [SSet.ι₀_comp_assoc, K.h₀, hj]
  refine ⟨a, ha, L, h₀.trans e₀, h₁.trans ?_, hL.trans ?_⟩
  · rw [SSet.ι₀_comp_assoc, K.h₀, Category.assoc, hi]
  · rw [e₀]

end HigherCat
