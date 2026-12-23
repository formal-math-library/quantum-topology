import Canon.Lemmas.InfinityCat.EquivalencePrecomp
import Canon.Lemmas.InfinityCat.LeftFibrationLocality

/-!
# Locality along naturally equivalent diagrams

A left fibration over a quasicategory that is local along the restriction of a diagram to a part of
its shape is local along that of every naturally equivalent diagram: both restrictions are
equivalent to the one of the homotopy.

## Main results

* `SSet.IsLocalAlong.of_areNaturallyEquivalent`: the statement.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory InfinityCat Simplicial

noncomputable section

namespace SSet

variable {S J L : SSet.{u}} [Quasicategory S] {φ φ' : L ⟶ S} (i : J ⟶ L) {W : Over S}

/-- **Locality moves along natural equivalences of diagrams.** -/
theorem IsLocalAlong.of_areNaturallyEquivalent (hW : leftFibrations W.hom)
    (h : AreNaturallyEquivalent φ φ')
    (hl : IsLocalAlong (Over.homMk i rfl : Over.mk (i ≫ φ) ⟶ Over.mk φ) W) :
    IsLocalAlong (Over.homMk i rfl : Over.mk (i ≫ φ') ⟶ Over.mk φ') W := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  let K : J ⊗ Δ[1] ⟶ S := (i ▷ _) ≫ H
  have hK : IsInvertibleTransformation K := fun j => by
    have e : lift (SSet.const j) (𝟙 Δ[1]) ≫ K =
        lift (SSet.const (i.app _ j)) (𝟙 Δ[1]) ≫ H := by
      rw [← Category.assoc]
      exact congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _
        (by simp [SSet.const_comp]) (by simp))
    rw [e]
    exact hH _
  have k₀ : SSet.ι₀ ≫ K = i ≫ φ := by
    rw [← h₀, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  have k₁ : SSet.ι₁ ≫ K = i ≫ φ' := by
    rw [← h₁, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  let a₀ : Over.mk (i ≫ φ) ⟶ Over.mk K := Over.homMk SSet.ι₀ k₀
  let a₁ : Over.mk (i ≫ φ') ⟶ Over.mk K := Over.homMk SSet.ι₁ k₁
  let b₀ : Over.mk φ ⟶ Over.mk H := Over.homMk SSet.ι₀ h₀
  let b₁ : Over.mk φ' ⟶ Over.mk H := Over.homMk SSet.ι₁ h₁
  let g : Over.mk K ⟶ Over.mk H := Over.homMk (i ▷ _) rfl
  have ha₀ : IsLocalAlong a₀ W := (isLocalAlong_iff_isEquivalence_precomp a₀ W).2
    (isEquivalence_precomp_cylinder_zero hW K k₀)
  have ha₁ : IsLocalAlong a₁ W := (isLocalAlong_iff_isEquivalence_precomp a₁ W).2
    (isEquivalence_precomp_cylinder_one hW K hK k₁)
  have hb₀ : IsLocalAlong b₀ W := (isLocalAlong_iff_isEquivalence_precomp b₀ W).2
    (isEquivalence_precomp_cylinder_zero hW H h₀)
  have hb₁ : IsLocalAlong b₁ W := (isLocalAlong_iff_isEquivalence_precomp b₁ W).2
    (isEquivalence_precomp_cylinder_one hW H hH h₁)
  have e₀ : (Over.homMk i rfl : Over.mk (i ≫ φ) ⟶ Over.mk φ) ≫ b₀ = a₀ ≫ g :=
    Over.OverMorphism.ext (CartesianMonoidalCategory.hom_ext _ _ (by simp [a₀, b₀, g])
      (by simp [a₀, b₀, g]))
  have e₁ : a₁ ≫ g = (Over.homMk i rfl : Over.mk (i ≫ φ') ⟶ Over.mk φ') ≫ b₁ :=
    Over.OverMorphism.ext (CartesianMonoidalCategory.hom_ext _ _ (by simp [a₁, b₁, g])
      (by simp [a₁, b₁, g]))
  have hg : IsLocalAlong g W := IsLocalAlong.of_comp_left ha₀ (e₀ ▸ hl.comp hb₀)
  exact IsLocalAlong.of_comp_right hb₁ (e₁ ▸ ha₁.comp hg)

end SSet

end
