import Canon.Lemmas.InfinityCat.CommaInitialOverSource
import Canon.Lemmas.InfinityCat.RelativeAdjoint.InitialVertices

/-!
# Universal arrows out of the values of a diagram

Universal arrows from the values of a diagram to the values of a functor `G` are the components of a
transformation from the diagram to `G` after another diagram.

## Main results

* `InfinityCat.exists_homotopy_of_isUniversalArrow`: universal arrows extend to transformations.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits

namespace InfinityCat

variable {C D L : SSet.{u}}

/-- **Universal arrows extend to transformations.**  If there are universal arrows to `G` from the
values of a diagram at the vertices, then they are the components of a transformation from the
diagram to a composite with `G`. -/
theorem exists_homotopy_of_isUniversalArrow [Quasicategory C] [Quasicategory D] (G : C ⟶ D)
    (χ : L ⟶ D) {d : L _⦋0⦌ → C _⦋0⦌} (η : ∀ v, Edge (χ.app _ v) (G.app _ (d v)))
    (hη : ∀ v, IsUniversalArrow G (η v)) :
    ∃ (B : L ⟶ C) (T : L ⊗ Δ[1] ⟶ D) (h₀ : ι₀ ≫ T = χ) (h₁ : ι₁ ≫ T = B ≫ G),
      (∀ v, B.app _ v = d v) ∧ ∀ v, (MapEdge.component T h₀ h₁ v).edge = (η v).edge := by
  let u : ∀ v, (Δ[0] : SSet.{u}) ⟶ underObjects G (χ.app _ v) := fun v =>
    SSet.const (underObjects.ofEdge (η v))
  have hu : ∀ v, u v ≫ underToArrowsInto G (χ.app _ v) = SSet.const
      ((underToArrowsInto G (χ.app _ v)).app _ (underObjects.ofEdge (η v))) := fun v =>
    const_comp _ _
  have hsnd : ∀ v, underToArrowsInto G (χ.app _ v) ≫ pullback.snd G (arrowTarget D) =
      pullback.fst _ _ := fun v => pullback.lift_snd _ _ _
  have hfst : ∀ v, underToArrowsInto G (χ.app _ v) ≫ pullback.fst G (arrowTarget D) =
      underObjects.base G _ := fun v => pullback.lift_fst _ _ _
  have hsrc : ∀ v, pullback.fst _ _ ≫ arrowSource D =
      (SSet.const (χ.app _ v) : underObjects G (χ.app _ v) ⟶ D) := fun v => by
    have h := (pullback.condition (f := lift (arrowEnd D 0) (arrowEnd D 1))
      (g := lift (SSet.const (χ.app _ v)) G)) =≫ fst D D
    rw [Category.assoc, Category.assoc, lift_fst, lift_fst, comp_const] at h
    exact h
  obtain ⟨F, hF, hFπ⟩ := IsInitialOver.exists_extension_vertices
    (fun v => (underToArrowsInto G (χ.app _ v)).app _ (underObjects.ofEdge (η v))) χ
    (fun v => (congrArg (fun φ => (φ ≫ arrowSource D).app _ (underObjects.ofEdge (η v)))
      (hsnd v)).trans ((congrArg (fun φ => φ.app _ (underObjects.ofEdge (η v))) (hsrc v)).trans
        (const_app_zero _ _))) fun v => isInitialOver_source_of_isStronglyInitial G
      (underObjects.isStronglyInitial_of_isUniversalArrow (hη v))
  let T : L ⊗ Δ[1] ⟶ D := lift (snd L Δ[1]) (fst L Δ[1]) ≫ uncurry (F ≫ pullback.snd _ _)
  have hT : curry (lift (snd Δ[1] L) (fst Δ[1] L) ≫ T) = F ≫ pullback.snd _ _ := by
    rw [← Category.assoc, comp_lift, lift_fst, lift_snd, lift_fst_snd, Category.id_comp,
      curry_uncurry]
  have h₀ : ι₀ ≫ T = χ := by
    refine (arrowsFrom.comp_arrowEnd T 0).symm.trans ?_
    rw [hT, Category.assoc]
    exact hFπ
  have h₁ : ι₁ ≫ T = (F ≫ pullback.fst _ _) ≫ G := by
    refine (arrowsFrom.comp_arrowEnd T 1).symm.trans ?_
    rw [hT, Category.assoc, Category.assoc]
    exact congrArg (F ≫ ·) pullback.condition.symm
  refine ⟨F ≫ pullback.fst _ _, T, h₀, h₁, fun v => ?_, fun v => ?_⟩
  · refine (congrArg ((pullback.fst G (arrowTarget D)).app _) (hF v)).trans ?_
    refine (congrArg (fun φ : underObjects G (χ.app _ v) ⟶ C =>
      φ.app _ (underObjects.ofEdge (η v))) (hfst v)).trans ?_
    exact underObjects.base_ofEdge (η v)
  · have e : SSet.const v ≫ F = u v ≫ underToArrowsInto G (χ.app _ v) := by
      rw [hu, const_comp, hF]
    have h : (SSet.const v ▷ Δ[1]) ≫ T = snd Δ[0] _ ≫ SSet.yonedaEquiv.symm (η v).edge := by
      refine Eq.trans ?_ (underObjects.homotopy_const_ofEdge (η v) _)
      change _ = lift _ _ ≫ uncurry (u v ≫ _)
      rw [← hsnd, ← Category.assoc (u v), ← e, Category.assoc, uncurry_natural_left]
      rfl
    change SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ T) = _
    rw [← SSet.yonedaEquiv.apply_symm_apply (η v).edge]
    refine congrArg SSet.yonedaEquiv ?_
    refine Eq.trans ?_
      ((congrArg (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[1]) ≫ ·) h).trans ?_)
    · rw [← Category.assoc]
      rfl
    · rw [lift_snd_assoc, Category.id_comp]

end InfinityCat
