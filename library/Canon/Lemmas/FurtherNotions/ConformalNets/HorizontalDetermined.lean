/-
Two identifications of one horizontal fusion.
-/
import Canon.Lemmas.ConformalNet.FusionActions
import Canon.Lemmas.ConformalNet.Intertwiners
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalFusion
import Canon.FieldTheoryResults.ConformalNets.Composition

/-!
# The sector of a horizontal fusion

The glued space of two sectors determines their horizontal fusion: two sectors that are both
identified with it are isomorphic, for all nets.

## Main results

* `FurtherNotions.ConformalNets.exists_horizontalComparison`: the isomorphism of sectors.
-/

open VonNeumannAlgebra ConformalNet FieldTheoryResults.ConformalNets

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {A B C : Net} {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C}
  {F₁ F₂ : BicolouredNet A C} {φ : BicolouredNet.Fusion D₁ D₂ F₁}
  {ψ : BicolouredNet.Fusion E₁ E₂ F₂} {H : Sector D₁ E₁} {K : Sector D₂ E₂}
  {L L' : Sector F₁ F₂} {G : Sector.Gluing H K}
  {U : G.space ≃ₗᵢ[ℂ] L.space} {U' : G.space ≃ₗᵢ[ℂ] L'.space}

/-- **The glued space determines the fused sector**, up to an isomorphism of sectors. -/
theorem exists_horizontalComparison (h : IsHorizontalFusionUnitary φ ψ L G U)
    (h' : IsHorizontalFusionUnitary φ ψ L' G U') :
    ∃ f : Sector.Hom L L', ∀ v, f.toCLM (U v) = U' v := by
  let T : L.space →L[ℂ] L'.space := (U.symm.trans U').toContinuousLinearEquiv
  have key : ∀ (R : L.space →L[ℂ] L.space) (R' : L'.space →L[ℂ] L'.space),
      (U.symm.toContinuousLinearEquiv : L.space →L[ℂ] G.space) ∘L R ∘L
          (U.toContinuousLinearEquiv : G.space →L[ℂ] L.space) =
        (U'.symm.toContinuousLinearEquiv : L'.space →L[ℂ] G.space) ∘L R' ∘L
          (U'.toContinuousLinearEquiv : G.space →L[ℂ] L'.space) → T ∘L R = R' ∘L T :=
    fun R R' e => ContinuousLinearMap.ext fun v => by
      have hv : U.symm (R (U (U.symm v))) = U'.symm (R' (U' (U.symm v))) :=
        DFunLike.congr_fun e (U.symm v)
      rw [U.apply_symm_apply] at hv
      exact (congrArg U' hv).trans (U'.apply_symm_apply _)
  -- operators of the first sector commute with the gluing interval
  have first : ∀ {a : H.space →L[ℂ] H.space} {R : L.space →L[ℂ] L.space}
      {R' : L'.space →L[ℂ] L'.space}, (∀ y, H.black _ isBlack_gluingBlack y ∘L a =
        a ∘L H.black _ isBlack_gluingBlack y) →
      G.ActsOnFirst a ((U.symm.toContinuousLinearEquiv : L.space →L[ℂ] G.space) ∘L R ∘L
          (U.toContinuousLinearEquiv : G.space →L[ℂ] L.space)) →
      G.ActsOnFirst a ((U'.symm.toContinuousLinearEquiv : L'.space →L[ℂ] G.space) ∘L R' ∘L
          (U'.toContinuousLinearEquiv : G.space →L[ℂ] L'.space)) → T ∘L R = R' ∘L T :=
    fun ha e e' => key _ _ (G.actsOnFirst_unique
      (comp_mem_boundedVectors G fun y => (ha (B.map toGluingBlack y)).symm) e e')
  refine ⟨⟨T, fun J hJ x => first (fun y => (H.white_black_comm hJ isBlack_gluingBlack x y).symm)
      (h.white J hJ x) (h'.white J hJ x),
    fun J hJ y => key _ _ (G.actsOnSecond_unique (h.black J hJ y) (h'.black J hJ y)),
    fun I hI => ?_, fun I hI => ?_⟩, fun v => congrArg U' (U.symm_apply_apply v)⟩
  · exact Sector.comp_eq_of_generated (f₁ := (φ.left I).toStarAlgHom.toAlgHom.toLinearMap)
      (f₂ := (φ.right I).toStarAlgHom.toAlgHom.toLinearMap) (L.upper_normal I hI)
      (L'.upper_normal I hI) (fun x => map_star (φ.left I).toStarAlgHom x)
      (fun y => map_star (φ.right I).toStarAlgHom y) (φ.generate I) T
      (fun x => first (fun y => H.black_upper_comm isBlack_gluingBlack hI.leftPart
        (show (1 / 3 : ℝ) ≤ 1 / 3 from le_rfl) y x) (h.upper_first I hI x) (h'.upper_first I hI x))
      fun y => key _ _ (G.actsOnSecond_unique (h.upper_second I hI y) (h'.upper_second I hI y))
  · exact Sector.comp_eq_of_generated (f₁ := (ψ.left I).toStarAlgHom.toAlgHom.toLinearMap)
      (f₂ := (ψ.right I).toStarAlgHom.toAlgHom.toLinearMap) (L.lower_normal I hI)
      (L'.lower_normal I hI) (fun x => map_star (ψ.left I).toStarAlgHom x)
      (fun y => map_star (ψ.right I).toStarAlgHom y) (ψ.generate I) T
      (fun x => first (fun y => H.black_lower_comm isBlack_gluingBlack hI.leftPart
        (show (1 / 3 : ℝ) ≤ 2 - 5 / 3 by norm_num) y x) (h.lower_first I hI x)
        (h'.lower_first I hI x))
      fun y => key _ _ (G.actsOnSecond_unique (h.lower_second I hI y) (h'.lower_second I hI y))

end FurtherNotions.ConformalNets

end
