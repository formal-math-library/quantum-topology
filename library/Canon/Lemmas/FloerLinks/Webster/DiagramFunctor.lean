/-
The functors of diagrams: existence, exactness, uniqueness.
-/
import Canon.FoamCategories.Webster.Functors
import Canon.Lemmas.FloerLinks.Webster.Slices
import Canon.Lemmas.FloerLinks.Webster.Assembly
import Canon.Lemmas.FoamCategories.Webster.CrossingFinite
import Canon.Lemmas.FoamCategories.Webster.EmptyCup
import Canon.Lemmas.FoamCategories.Webster.TrivialCap

/-!
# The functors of diagrams

By induction on the slices: if the derived tensor products with finite-dimensional bimodules exist
and are exact and graded, and every crossing has a negative functor that is exact and graded, the
functor of every diagram exists, is exact and graded, and is unique up to isomorphism.

## Main results

* `FloerLinks.Webster.hasDiagramFunctors_of_derivedTensors`
* `FloerLinks.Webster.nonempty_iso_of_isDiagramFunctor`
-/

universe u v

open CategoryTheory

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]

/-- The derived tensor product with every finite-dimensional bimodule between two blocks exists
and is exact and graded. -/
abbrev HasExactDerivedTensors : Prop :=
  ∀ {l l' : ℕ} (ls : Fin l → I → ℕ) (ls' : Fin l' → I → ℕ) (ν ν' : Multiset I)
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ),
    Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier) →
      ∃ K, IsDerivedTensor P K ∧ IsBlockExactGraded C Q D K

variable [Fintype I] [DecidableEq I] [NeZero D] (w : List I)

/-- Every crossing has a functor of the negative crossing that is exact and graded. -/
abbrev HasNegativeCrossings : Prop :=
  ∀ {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (i : Fin (n - 1)),
    ∃ Ψ, IsNegativeCrossing C D Q (labels C w r) i Ψ ∧ IsExactGraded C Q D Ψ

variable {C Q D w}

variable (C Q D w) in
/-- A functor splits off the functor of the first slice of a diagram. -/
def SplitsFirst : {n m : ℕ} → {r : Fin n → (I → ℕ) × Bool} → {s : Fin m → (I → ℕ) × Bool} →
    Diagram r s → (Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s)) → Prop
  | _, _, _, _, .nil _, Φ => Nonempty (Φ ≅ 𝟭 _)
  | _, _, _, _, .positive r i T, Φ => ∃ Φ₁ Φ₂, IsPositiveCrossing C D Q (labels C w r) i Φ₁ ∧
      IsDiagramFunctor C D Q w T Φ₂ ∧ Nonempty (Φ ≅ Φ₁ ⋙ Φ₂)
  | _, _, _, _, .negative r i T, Φ => ∃ Φ₁ Φ₂, IsNegativeCrossing C D Q (labels C w r) i Φ₁ ∧
      IsDiagramFunctor C D Q w T Φ₂ ∧ Nonempty (Φ ≅ Φ₁ ⋙ Φ₂)
  | _, _, _, _, .cup r j _ T, Φ => ∃ Φ₁ Φ₂, IsCup C D Q w (labels C w r) j Φ₁ ∧
      IsDiagramFunctor C D Q w T Φ₂ ∧ Nonempty (Φ ≅ Φ₁ ⋙ Φ₂)
  | _, _, _, _, .cap r j _ T, Φ => ∃ Φ₁ Φ₂, IsCap C D Q w (labels C w r) j Φ₁ ∧
      IsDiagramFunctor C D Q w T Φ₂ ∧ Nonempty (Φ ≅ Φ₁ ⋙ Φ₂)

/-- A functor of a diagram splits off that of its first slice. -/
theorem splitsFirst {n m : ℕ} {r : Fin n → (I → ℕ) × Bool}
    {s : Fin m → (I → ℕ) × Bool} {T : Diagram r s}
    {Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s)}
    (h : IsDiagramFunctor C D Q w T Φ) : SplitsFirst C Q D w T Φ := by
  cases h with
  | nil r Φ e => exact ⟨e⟩
  | positive i T Φ₁ Φ₂ Φ h₁ h₂ e => exact ⟨Φ₁, Φ₂, h₁, h₂, ⟨e⟩⟩
  | negative i T Φ₁ Φ₂ Φ h₁ h₂ e => exact ⟨Φ₁, Φ₂, h₁, h₂, ⟨e⟩⟩
  | cup j hj T Φ₁ Φ₂ Φ h₁ h₂ e => exact ⟨Φ₁, Φ₂, h₁, h₂, ⟨e⟩⟩
  | cap j hj T Φ₁ Φ₂ Φ h₁ h₂ e => exact ⟨Φ₁, Φ₂, h₁, h₂, ⟨e⟩⟩

/-- Functors of the same diagram are isomorphic. -/
theorem nonempty_iso_of_isDiagramFunctor {n m : ℕ} {r : Fin n → (I → ℕ) × Bool}
    {s : Fin m → (I → ℕ) × Bool} {T : Diagram r s}
    {Φ Φ' : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s)}
    (h : IsDiagramFunctor C D Q w T Φ) (h' : IsDiagramFunctor C D Q w T Φ') :
    Nonempty (Φ ≅ Φ') := by
  induction h with
  | nil r Φ e =>
    obtain ⟨e'⟩ := splitsFirst h'
    exact ⟨e ≪≫ e'.symm⟩
  | positive i T Φ₁ Φ₂ Φ h₁ _ e ih =>
    obtain ⟨Φ₁', Φ₂', h₁', h₂', ⟨e'⟩⟩ := splitsFirst h'
    obtain ⟨a⟩ := nonempty_iso_of_isPositiveCrossing h₁ h₁'
    obtain ⟨b⟩ := ih h₂'
    exact ⟨e ≪≫ Functor.isoWhiskerRight a Φ₂ ≪≫ Functor.isoWhiskerLeft Φ₁' b ≪≫ e'.symm⟩
  | negative i T Φ₁ Φ₂ Φ h₁ _ e ih =>
    obtain ⟨Φ₁', Φ₂', h₁', h₂', ⟨e'⟩⟩ := splitsFirst h'
    obtain ⟨a⟩ := nonempty_iso_of_isNegativeCrossing h₁ h₁'
    obtain ⟨b⟩ := ih h₂'
    exact ⟨e ≪≫ Functor.isoWhiskerRight a Φ₂ ≪≫ Functor.isoWhiskerLeft Φ₁' b ≪≫ e'.symm⟩
  | cup j hj T Φ₁ Φ₂ Φ h₁ _ e ih =>
    obtain ⟨Φ₁', Φ₂', h₁', h₂', ⟨e'⟩⟩ := splitsFirst h'
    obtain ⟨a⟩ := nonempty_iso_of_isCup h₁ h₁'
    obtain ⟨b⟩ := ih h₂'
    exact ⟨e ≪≫ Functor.isoWhiskerRight a Φ₂ ≪≫ Functor.isoWhiskerLeft Φ₁' b ≪≫ e'.symm⟩
  | cap j hj T Φ₁ Φ₂ Φ h₁ _ e ih =>
    obtain ⟨Φ₁', Φ₂', h₁', h₂', ⟨e'⟩⟩ := splitsFirst h'
    obtain ⟨a⟩ := nonempty_iso_of_isCap h₁ h₁'
    obtain ⟨b⟩ := ih h₂'
    exact ⟨e ≪≫ Functor.isoWhiskerRight a Φ₂ ≪≫ Functor.isoWhiskerLeft Φ₁' b ≪≫ e'.symm⟩

/-- The functor of a diagram exists and every functor of it is exact and graded. -/
theorem hasDiagramFunctors_of_derivedTensors (hK : HasExactDerivedTensors C Q D)
    (hneg : HasNegativeCrossings C Q D w) : HasDiagramFunctors C k Q w D := by
  have hpos : ∀ {l : ℕ} (lam : Fin l → I → ℕ) (i : Fin (l - 1)) ν,
      ∃ K, IsDerivedTensor (crossingBimodule C D Q lam i ν) K ∧ IsBlockExactGraded C Q D K :=
    fun lam i ν => hK _ _ _ _ _
      (FoamCat.Webster.finite_carrier_crossingBimodule Q C D lam i ν)
  have hcup : ∀ {l : ℕ} (lamPlus : Fin (l + 2) → I → ℕ) (j : Fin (l + 1)) ν,
      ∃ K, IsDerivedTensor (cupBimodule C Q D w lamPlus j ν) K ∧ IsBlockExactGraded C Q D K :=
    fun lamPlus j ν => hK _ _ _ _ _ (finite_cupBimodule C D Q w lamPlus j ν)
  have hcap : ∀ {l : ℕ} (lamPlus : Fin (l + 2) → I → ℕ) (j : Fin (l + 1)) ν,
      ∃ K, IsDerivedTensor (capBimodule C Q D w lamPlus j ν) K ∧ IsBlockExactGraded C Q D K :=
    fun lamPlus j ν => hK _ _ _ _ _ (finite_capBimodule C D Q w lamPlus j ν)
  intro n m r s T
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · induction T with
    | nil r => exact ⟨_, .nil r _ (Iso.refl _)⟩
    | positive r i T ih =>
      obtain ⟨Φ₂, h₂⟩ := ih
      obtain ⟨Φ₁, h₁⟩ := exists_isPositiveCrossing fun ν =>
        (hpos (labels C w r) i ν).imp fun _ h => h.1
      exact ⟨_, .positive i T Φ₁ Φ₂ _ h₁ h₂ (Iso.refl _)⟩
    | negative r i T ih =>
      obtain ⟨Φ₂, h₂⟩ := ih
      obtain ⟨Φ₁, h₁, -⟩ := hneg r i
      exact ⟨_, .negative i T Φ₁ Φ₂ _ h₁ h₂ (Iso.refl _)⟩
    | cup r j h T ih =>
      obtain ⟨Φ₂, h₂⟩ := ih
      obtain ⟨Φ₁, h₁⟩ := exists_isCup fun ν => (hcup (labels C w r) j ν).imp fun _ h => h.1
      exact ⟨_, .cup j h T Φ₁ Φ₂ _ h₁ h₂ (Iso.refl _)⟩
    | cap r j h T ih =>
      obtain ⟨Φ₂, h₂⟩ := ih
      obtain ⟨Φ₁, h₁⟩ := exists_isCap fun ν => (hcap (labels C w r) j ν).imp fun _ h => h.1
      exact ⟨_, .cap j h T Φ₁ Φ₂ _ h₁ h₂ (Iso.refl _)⟩
  · induction hΦ with
    | nil r Φ e => exact isExactGraded_of_iso (isExactGraded_id C Q D) e
    | positive i T Φ₁ Φ₂ Φ h₁ _ e ih =>
      exact isExactGraded_of_iso
        (isExactGraded_comp (isExactGraded_isPositiveCrossing (hpos _ i) h₁) ih) e
    | negative i T Φ₁ Φ₂ Φ h₁ _ e ih =>
      exact isExactGraded_of_iso
        (isExactGraded_comp (isExactGraded_isNegativeCrossing (hneg _ i) h₁) ih) e
    | cup j hj T Φ₁ Φ₂ Φ h₁ _ e ih =>
      refine isExactGraded_of_iso (isExactGraded_comp ?_ ih) e
      exact isExactGraded_isCup (fun ν => hcup _ j ν) h₁
    | cap j hj T Φ₁ Φ₂ Φ h₁ _ e ih =>
      refine isExactGraded_of_iso (isExactGraded_comp ?_ ih) e
      exact isExactGraded_isCap (fun ν => hcap _ j ν) h₁

end FloerLinks.Webster
