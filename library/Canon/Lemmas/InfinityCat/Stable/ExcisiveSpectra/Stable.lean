import Canon.Lemmas.InfinityCat.Limits.PullbackDiagramsStable
import Canon.Lemmas.InfinityCat.Stable.ExcisiveSpectra.FiniteSpaces
import Canon.Lemmas.InfinityCat.Stable.ExcisiveSpectra.Suspension

/-!
# Reduced excisive functors form a stable ∞-category

Let `J` be a quasicategory with finite colimits and a zero object, and `X` a quasicategory with
pullbacks and a terminal object.  The reduced excisive functors from `J` to `X` form a stable
∞-category: the value at the suspension of an object is a delooping of the value at the object.

See more: Lurie, *Higher algebra*, Proposition 1.4.2.16 and Corollary 1.4.2.17.

## Main results

* `InfinityCat.isStableCategory_excZero`
* `InfinityCat.isStableCategory_excSpectrumObjects`: functors from pointed finite spaces.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {J X : SSet.{u}} [Quasicategory J] [Quasicategory X]

omit [Quasicategory X] in
/-- A right exact functor keeps initial objects. -/
theorem isHomInitial_app_of_isRightExact {φ : J ⟶ J} (hφ : SSet.IsRightExact φ) {c : J _⦋0⦌}
    (hc : IsHomInitial J c) : IsHomInitial J (φ.app _ c) :=
  (isStronglyInitial_app_of_isRightExact hφ (isStronglyInitial_of_isHomInitial hc)).isHomInitial

/-- A right exact functor keeps pushout squares. -/
theorem isPushoutSquare_comp_of_isRightExact {φ : J ⟶ J} (hφ : SSet.IsRightExact φ)
    {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ J}
    (hz : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (z ≫ φ))
      ((unitSquareTriangle 1 0).map (z ≫ φ)) := by
  rw [isPushoutSquare_iff_isColimitCocone] at hz ⊢
  rw [← Category.assoc]
  exact (isRightExact_iff_isColimitCocone _).1 hφ _ _ _ hz

/-- **Reduced excisive functors form a stable ∞-category.** -/
theorem isStableCategory_excZero (hJ : SSet.HasFiniteColimits J) (hJ₀ : ∃ z, IsZeroVertex J z)
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ (c : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ X) (y : X _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ IsFinalCone c y) (h₀ : ∃ t, IsHomTerminal X t) :
    IsStableCategory (excZero J X : SSet.{u}) := by
  obtain ⟨i, hi, -⟩ := id hJ₀
  obtain ⟨θ, hθ₀, hθ₁⟩ := exists_homotopy_of_isStronglyInitial_values (SSet.const i) (𝟙 J)
    fun x => by
      rw [SSet.const_app_vertex]
      exact isStronglyInitial_of_isHomInitial hi
  obtain ⟨σ, hσ, -⟩ := exists_section_of_hasLiftingProperty_boundary _
    (hasLiftingProperty_suspensionFirstCorner hJ₀ (hasColimitsOfShape_of_hasFiniteColimits hJ _))
  have hθ : ∀ v : (Δ[1] : SSet.{u}) _⦋0⦌, SSet.IsRightExact (lift (𝟙 _) (const v) ≫ θ) := fun v => by
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases k
    · change SSet.IsRightExact (ι₀ ≫ θ)
      rw [hθ₀, ← homOfVertex_diagramVertex_eq (SSet.const i : J ⟶ J)]
      refine (isRightExact_and_isStronglyInitial_of_values hJ fun x => ?_).1
      rw [SSet.evalAt_app_diagramVertex, SSet.const_app_vertex]
      exact isStronglyInitial_of_isHomInitial hi
    · change SSet.IsRightExact (ι₁ ≫ θ)
      rw [hθ₁]
      exact (isEquivalence_identity J).isRightExact
  let H : J ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ J :=
    (β_ _ _).hom ≫ MonoidalClosed.uncurry (σ ≫ (suspensionDiagrams J).ι)
  have hH : ∀ v, lift (𝟙 _) (const v) ≫ H = σ ≫ (suspensionDiagrams J).ι ≫ SSet.evalAt J v :=
    fun v => by
      rw [← Category.assoc, lift_braiding_hom, ← Category.assoc σ, comp_evalAt]
  have hHr := fun v => (hH v).symm ▸ isRightExact_suspensionCorner hJ hσ v
  have hmem := fun x => (mem_suspensionDiagrams_iff _).1 (σ.app _ x).2
  have hcorner : ∀ v x, (lift (𝟙 _) (const v) ≫ H).app _ x = (homOfVertex (σ.app _ x).1).app _ v :=
    fun v x => by
      rw [hH]
      exact evalAt_app_eq_homOfVertex_app (σ.app _ x).1 v
  rw [excZero_eq_pullbackDiagrams, image_isStronglyCocartesianCube]
  refine isStableCategory_pullbackDiagrams hX h₀ (exists_isZeroVertex_pullbackDiagrams hX h₀
    (fun v _ => isHomInitial_app_of_isRightExact (hθ v))
    (fun v _ => isPushoutSquare_comp_of_isRightExact (hθ v)) hi hθ₀ hθ₁)
    (fun v _ => isHomInitial_app_of_isRightExact (hHr v))
    (fun v _ => isPushoutSquare_comp_of_isRightExact (hHr v))
    ((hH _).trans hσ) (fun x => ?_) (fun x => ?_) fun x => ?_
  · rw [hcorner]
    exact (hmem x).1.1.1
  · rw [hcorner]
    exact (hmem x).2.1
  · have e : lift (const x) (𝟙 _) ≫ H = homOfVertex (σ.app _ x).1 := by
      rw [← Category.assoc, lift_braiding_hom]
      exact (homOfVertex_app_eq (σ ≫ (suspensionDiagrams J).ι) x).symm
    rw [e]
    exact (hmem x).1.2

/-- Pointed finite spaces have finite colimits. -/
theorem hasFiniteColimits_pointedFiniteSpaces :
    SSet.HasFiniteColimits (pointedFiniteSpaces.{u} : SSet.{u + 1}) :=
  have := quasicategory_pointedFiniteSpaces.{u}
  hasFiniteColimits_of_pushouts (isStronglyInitial_of_isHomInitial isZeroVertex_pointedPoint.1)
    (hasColimitsOfShape_of_iso_shape (squareSpanIsoPushout ≪≫ squareSpanIsoHorn)
      ComplementaryLemmas.hasColimitsOfShape_pointedFiniteSpaces)

/-- **Spectrum objects form a stable ∞-category.** -/
theorem isStableCategory_excSpectrumObjects {X : SSet.{u + 1}} [Quasicategory X]
    (hX : ∀ p : (Λ[2, 2] : SSet.{u + 1}) ⟶ X,
      ∃ (c : (Λ[2, 2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X) (y : X _⦋0⦌),
        ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ IsFinalCone c y) (h₀ : ∃ t, IsHomTerminal X t) :
    IsStableCategory (excSpectrumObjects X : SSet.{u + 1}) :=
  have := quasicategory_pointedFiniteSpaces.{u}
  isStableCategory_excZero hasFiniteColimits_pointedFiniteSpaces ⟨_, isZeroVertex_pointedPoint⟩
    hX h₀

end InfinityCat
