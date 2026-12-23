/-
Uniqueness of labelled categories with given parameters.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.FusionUnique
import Canon.Lemmas.StatementNotions.TubaWenzl.HasParameters

/-!
# Labelled categories with given parameters

* `TubaWenzl.exists_equivalence_of_hasParameters`: two categories labelled by one set of diagrams
  with the same parameters are braided equivalent, if some category so labelled has a generated
  tower for them.
-/

open CategoryTheory MonoidalCategory TensorCat KazhdanWenzl StatementNotions

namespace TubaWenzl

universe w v' u' v u v₂ u₂

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsSemisimple C] [IsTensor ℂ C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  [Linear ℂ D] [MonoidalCategory D] [BraidedCategory D] [IsSemisimple D] [IsTensor ℂ D]

/-- **Uniqueness for given parameters.** Two categories labelled by one set of diagrams with the
same parameters are braided equivalent, and the equivalence respects the objects of one box, if some
category so labelled has a nondegenerate generated tower for these parameters. -/
theorem exists_equivalence_of_hasParameters {S : Set YoungDiagram} (hS : IsConnectedBelow S)
    (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S) {P : Param ℂ} (hP : (P.q : ℂ) ^ 2 ≠ -1)
    (href : HasReference.{w, v', u'} S P) {X : YoungDiagram → C} {Y : YoungDiagram → D}
    (hX : IsBoxRuleLabelling S X) (hY : IsBoxRuleLabelling S Y) {γ : ℂ} (hγ : γ ^ 4 = 1)
    (h : HasParameters X P γ) (h' : HasParameters Y P γ) :
    ∃ (F : C ⥤ D) (_ : F.Braided),
      IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj (X oneBox) ≅ Y oneBox) := by
  have hγ0 : γ ≠ 0 := fun h => by simp [h] at hγ
  obtain ⟨A₀, _, B₀, 𝒵, Z, T₀, hZ, h₀, hgen⟩ := href
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalPreadditive D := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  have : MonoidalLinear ℂ D := IsMultitensor.monoidalLinear
  have : ∀ Y W : 𝒵.C, FiniteDimensional ℂ (Y ⟶ W) := 𝒵.isTensor.finite_hom
  have := 𝒵.isTensor.toIsMultitensor
  have : MonoidalPreadditive 𝒵.C := IsMultitensor.monoidalPreadditiveB ℂ
  obtain ⟨p, T, hT, hbot, hright⟩ := exists_powerTower_of_eigenvalues
    (IsBoxRuleLabelling.hasThreeSummandSquare ℂ hX h₂ h₁₁) P hγ hP h.1 h.2
  obtain ⟨p', T', hT', hbot', hright'⟩ := exists_powerTower_of_eigenvalues
    (IsBoxRuleLabelling.hasThreeSummandSquare ℂ hY h₂ h₁₁) P hγ hP h'.1 h'.2
  exact Tower.exists_equivalence_of_reference hS hX hY hZ hγ0 hT hT' hbot hright hbot' hright' T₀ h₀
    hgen

end TubaWenzl
