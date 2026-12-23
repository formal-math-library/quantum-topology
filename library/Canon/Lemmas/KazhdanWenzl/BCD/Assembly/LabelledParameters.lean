/-
Every labelled category has the eigenvalues of allowed parameters.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.LabelledChains
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Permissible

/-!
# The parameters of a labelled category

* `TubaWenzl.exists_hasFamilyData_permissibleOrthogonal`,
  `TubaWenzl.exists_hasFamilyData_permissibleSymplectic`: a category labelled by the diagrams of
  `O(N)` or `Sp(2N)` has the eigenvalues and the self-duality scalar of a member of the family.
* `TubaWenzl.exists_isFusionTriple_of_labelling`: one labelled by a fusion label set with all
  diagrams of three boxes has the eigenvalues of a fusion triple.
-/

open CategoryTheory MonoidalCategory YoungDiagram KazhdanWenzl TensorCat

namespace TubaWenzl

universe w v u

variable {A : Type w} [Ring A] {B : Set A}

/-- The eigenvalues and the self-duality scalar of a category labelled by the diagrams of `O(N)`
are those of a member of the family of `O(N)`. -/
theorem exists_hasFamilyData_permissibleOrthogonal {N : ℕ} (hN : 3 ≤ N)
    (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X : YoungDiagram → 𝒞.C)
    (hX : IsBoxRuleLabelling (permissibleOrthogonal N) X) :
    ∃ (q : ℂˣ) (γ : ℂ), IsClassicalValue (q : ℂ) ∧ γ ^ 4 = 1 ∧
      HasFamilyData 1 (N - 1) X q γ := by
  have := 𝒞.isTensor.toIsMultitensor
  obtain ⟨h₂, h₁₁, a, b, c⟩ := threeBoxes_permissibleOrthogonal hN
  obtain ⟨P, γ, p, T, hγ, hq, hT, -, -, he, hd⟩ :=
    exists_parameters (k := ℂ) hX h₂ h₁₁ (Or.inl ⟨a, b, c⟩)
  have hlab : T.IsLabelled p γ (permissibleOrthogonal N) :=
    ⟨hX, .of_le mem_permissibleOrthogonal_of_le, hT, fun h => by simp [h] at hγ, hq, he⟩
  obtain ⟨hcol, hrow⟩ := hlab.hasChain h₂ h₁₁ (Or.inl ⟨a, b, c⟩)
    (fun j hj => by
      obtain ⟨x, y, -, -⟩ := lengths_colDiagram (j + 2)
      obtain ⟨x', y', -, -⟩ := lengths_colHook j
      simp only [permissibleOrthogonal, Set.mem_ofPred_eq, x, y, x', y'] at hj ⊢
      omega)
    (fun j _ => by
      obtain ⟨-, -, x, y⟩ := lengths_rowHook j
      simp only [permissibleOrthogonal, Set.mem_ofPred_eq, x, y]
      omega)
  exact exists_hasFamilyData_orthogonal hN hcol hrow hγ hq he hd

/-- The eigenvalues and the self-duality scalar of a category labelled by the diagrams of
`Sp(2N)` are those of a member of the family of `Sp(2N)`. -/
theorem exists_hasFamilyData_permissibleSymplectic {N : ℕ} (hN : 2 ≤ N)
    (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X : YoungDiagram → 𝒞.C)
    (hX : IsBoxRuleLabelling (permissibleSymplectic N) X) :
    ∃ (q : ℂˣ) (γ : ℂ), IsClassicalValue (q : ℂ) ∧ γ ^ 4 = 1 ∧
      HasFamilyData (-1) (2 * N + 1) X q γ := by
  have := 𝒞.isTensor.toIsMultitensor
  obtain ⟨h₂, h₁₁, a, b, c⟩ := threeBoxes_permissibleSymplectic hN
  obtain ⟨P, γ, p, T, hγ, hq, hT, -, -, he, hd⟩ :=
    exists_parameters (k := ℂ) hX h₂ h₁₁ (Or.inl ⟨a, b, c⟩)
  have hlab : T.IsLabelled p γ (permissibleSymplectic N) :=
    ⟨hX, .of_le mem_permissibleSymplectic_of_le, hT, fun h => by simp [h] at hγ, hq, he⟩
  obtain ⟨hcol, hrow⟩ := hlab.hasChain h₂ h₁₁ (Or.inl ⟨a, b, c⟩)
    (fun j hj => by
      obtain ⟨x, -, -, -⟩ := lengths_colDiagram (j + 2)
      obtain ⟨x', -, -, -⟩ := lengths_colHook j
      simp only [permissibleSymplectic, Set.mem_ofPred_eq, x, x'] at hj ⊢
      omega)
    (fun j _ => by
      obtain ⟨-, -, x, -⟩ := lengths_rowHook j
      simp only [permissibleSymplectic, Set.mem_ofPred_eq, x]
      omega)
  exact exists_hasFamilyData_symplectic hN hcol hrow hγ hq he hd

/-- A category labelled by a fusion label set with symplectic bound on the rows and all diagrams
of three boxes has the eigenvalues of one of its fusion triples. -/
theorem exists_isFusionTriple_of_labelling {o : Bool} {N M : ℕ}
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ labelSet o false N M)
    (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X : YoungDiagram → 𝒞.C)
    (hX : IsBoxRuleLabelling (labelSet o false N M) X) :
    ∃ q r γ : ℂ, IsFusionTriple (labelSet o false N M) q r γ ∧
      HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (γ * q) (-γ * q⁻¹) (γ * r⁻¹) := by
  have := 𝒞.isTensor.toIsMultitensor
  have hS : labelSet o false N M = orthogonalLabels N M ∨
      labelSet o false N M = orthoSymplecticLabels N M ∨
      labelSet o false N M = symplecticLabels N M := by
    cases o
    · exact Or.inr (Or.inr (labelSet_false_false N M))
    · exact Or.inr (Or.inl (labelSet_true_false N M))
  obtain ⟨hN, hM⟩ := three_le_of_forall_card_three h3
  obtain ⟨h₂, h₁₁, h₃⟩ := threeBoxes_fusionLabels hS h3
  obtain ⟨P, γ, p, T, hγ, hq, hT, -, -, he, -⟩ := exists_parameters (k := ℂ) hX h₂ h₁₁ h₃
  have hlab : T.IsLabelled p γ (labelSet o false N M) :=
    ⟨hX, .of_le mem_labelSet_of_le, hT, fun h => by simp [h] at hγ, hq, he⟩
  obtain ⟨hcol, hrow⟩ := hlab.hasChain h₂ h₁₁ h₃
    (fun j hj => by
      obtain ⟨x, y, z, -⟩ := lengths_colDiagram (j + 2)
      obtain ⟨x', y', z', -⟩ := lengths_colHook j
      cases o <;>
        simp only [labelSet, Set.mem_ofPred_eq, x, y, z, x', y', z', if_true, Bool.false_eq_true,
          if_false] at hj ⊢ <;> omega)
    (fun j hj => by
      obtain ⟨x, -, -, -⟩ := lengths_rowDiagram (j + 2)
      obtain ⟨x', -, z', w'⟩ := lengths_rowHook j
      cases o <;>
        simp only [labelSet, Set.mem_ofPred_eq, x, x', z', w', if_true, Bool.false_eq_true,
          if_false] at hj ⊢ <;> omega)
  exact exists_isFusionTriple hS h3 hcol hrow hγ hq he

end TubaWenzl
