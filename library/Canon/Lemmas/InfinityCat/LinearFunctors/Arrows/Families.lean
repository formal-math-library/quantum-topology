import Canon.Lemmas.InfinityCat.LinearFunctors.Arrows.Extension

/-!
# Extension of families of coCartesian arrows

A family of maps on the points of the coCartesian arrows over given arrows of the base, with
parameters, extends to the points of all arrows that lead to the end of their cylinder.

## Main results

* `InfinityCat.coCartesianArrowsOver.exists_toEnd_family`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)

noncomputable section

namespace InfinityCat.coCartesianArrowsOver

section

variable {X S W K : SSet.{u}} {p : X ⟶ S} {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj S}

/-- The starts and the ends of a family of arrows that lead to the end. -/
theorem lift_const_toEndPoint (σ : K ⟶ toEnd p g) (i : Fin 2) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 K) ≫ Δ[1] ◁ σ ≫ toEndPoint p g =
      σ ≫ arrow _ _ ≫ arrowEnd _ i :=
  (congrArg (lift _ (𝟙 K) ≫ ·) (MonoidalClosed.uncurry_natural_left _ _).symm).trans
    ((lift_const_uncurry _ _).trans (Category.assoc _ _ _))

/-- Families of arrows that lead to the end are determined by their points. -/
theorem hom_ext_toEnd {σ τ : K ⟶ toEnd p g}
    (h : Δ[1] ◁ σ ≫ toEndPoint p g = Δ[1] ◁ τ ≫ toEndPoint p g) : σ = τ := by
  refine hom_ext ?_ ((MonoidalClosed.uncurry_natural_left _ _).trans
    (h.trans (MonoidalClosed.uncurry_natural_left _ _).symm))
  rw [← toEnd_start_snd, ← Category.assoc, ← lift_const_toEndPoint, h, lift_const_toEndPoint,
    Category.assoc]

variable {h : Δ[1] ⊗ coCartesianArrowsOver p g ⟶ toEnd p g}

/-- The coCartesian arrows, as arrows that lead to the end, keep their points. -/
theorem shift_zero_toEndPoint (hh : Δ[1] ◁ h ≫ toEndPoint p g = supMap _ ≫ evaluation p g) :
    Δ[1] ◁ (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ h) ≫ toEndPoint p g =
      evaluation p g := by
  rw [MonoidalCategory.whiskerLeft_comp_assoc, hh, ← Category.assoc, whiskerLeft_lift_zero_supMap,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The coCartesian arrows have the level `0`. -/
theorem shift_zero_toEndLevel (hh : Δ[1] ◁ h ≫ toEndPoint p g = supMap _ ≫ evaluation p g) :
    (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ h) ≫ toEndLevel p g =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  have h₀ := lift_const_toEndPoint (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ h) 0
  rw [shift_zero_toEndPoint hh] at h₀
  rw [toEndLevel, ← toEnd_start_snd, Category.assoc (start _ _), ← Category.assoc, ← h₀,
    Category.assoc, evaluation_snd_assoc, whiskerLeft_fst, lift_fst]

end

variable {D : Type u} [Category.{0} D] {X Y W B : SSet.{u}} {p : X ⟶ nerve D}
  {p' : Y ⟶ nerve D} {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve D)} {φ : last p g ⟶ Y}
  {h : Δ[1] ⊗ coCartesianArrowsOver p g ⟶ toEnd p g}

/-- A family of maps on the coCartesian arrows extends to the arrows that lead to the end. -/
theorem exists_toEnd_family [InnerFibration p'] (hp : IsCoCartesianFibration p)
    (hφ : φ ≫ p' = pullback.fst _ _ ≫ p)
    (hh : Δ[1] ◁ h ≫ toEndPoint p g = supMap _ ≫ evaluation p g)
    (G : Δ[1] ⊗ (coCartesianArrowsOver p g ⊗ B) ⟶ Y)
    (hG : ExtendsLast p' φ (Δ[1] ◁ fst _ _ ≫ evaluation p g) G) :
    ∃ F : Δ[1] ⊗ (toEnd p g ⊗ B) ⟶ Y,
      ExtendsLast p' φ (Δ[1] ◁ fst _ _ ≫ toEndPoint p g) F ∧
        Δ[1] ◁ (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ h) ▷ B ≫ F = G := by
  let Z₀ := fibre (fst (toEnd p g) B ≫ toEndLevel p g) (stdSimplex.obj₀Equiv.symm 0)
  obtain ⟨t, ht⟩ := exists_of_toEnd hp (Z₀.ι ≫ fst _ _) (by
    rw [Category.assoc]
    exact fibre_ι_comp _ _)
  obtain ⟨F, hF, hF'⟩ := exists_extension_of_level_zero hp hφ (fst (toEnd p g) B)
    (Δ[1] ◁ lift t (Z₀.ι ≫ snd _ _) ≫ G) (by
      have h := hG.precomp (Δ[1] ◁ lift t (Z₀.ι ≫ snd _ _))
      rwa [← MonoidalCategory.whiskerLeft_comp_assoc, lift_fst, ht,
        MonoidalCategory.whiskerLeft_comp_assoc] at h)
  refine ⟨F, hF, ?_⟩
  let j := lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ h
  let i : coCartesianArrowsOver p g ⊗ B ⟶ (Z₀ : SSet.{u}) := Subcomplex.lift (j ▷ B)
    (range_le_fibre _ _ _ (by
      rw [whiskerRight_fst_assoc, shift_zero_toEndLevel hh, comp_const]))
  have hi : i ≫ Z₀.ι = j ▷ B := Subcomplex.lift_ι _ _
  have hit : i ≫ t = fst _ _ := by
    refine hom_ext_evaluation ?_
    rw [MonoidalCategory.whiskerLeft_comp_assoc, ht, ← MonoidalCategory.whiskerLeft_comp_assoc,
      reassoc_of% hi, whiskerRight_fst, MonoidalCategory.whiskerLeft_comp_assoc,
      shift_zero_toEndPoint hh]
  rw [← hi, MonoidalCategory.whiskerLeft_comp_assoc, hF', ← MonoidalCategory.whiskerLeft_comp_assoc,
    comp_lift, hit, reassoc_of% hi, whiskerRight_snd, lift_fst_snd, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

end InfinityCat.coCartesianArrowsOver
