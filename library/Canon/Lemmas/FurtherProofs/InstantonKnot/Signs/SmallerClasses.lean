/-
Signs which are given for smaller classes of operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComparableClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingClasses

/-!
# Signs of smaller classes

Signs for some operators of a class give signs for all of them, and if the class moves with a
parameter, signs for one parameter are enough.  If the given signs multiply for glued operators,
then all do.  An example are the operators over a cylinder whose terms converge in both directions:
they are some of the operators with the same limits over the cylinder as a manifold with two ends.

## Main results

* `FurtherProofs.InstantonKnot.hull_eq_hull`: smaller classes have the same comparable operators.
* `FurtherProofs.InstantonKnot.IsMoving.exists_orientsMoving_of_subset`: **signs** are continued
  from smaller classes.
* `FurtherProofs.InstantonKnot.OrientsMoving.multiplies_of_subset`: **signs multiply** if they do
  on smaller classes.
-/

open Filter

namespace FurtherProofs.InstantonKnot

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {𝒟' : Set (E →L[ℝ] F)}

section Class

variable {𝒟 : Set (E →L[ℝ] F)}

/-- **Smaller classes** have the same comparable operators. -/
theorem hull_eq_hull (h : IsOperatorClass 𝒟') (h' : IsOperatorClass 𝒟) (hD : 𝒟' ⊆ 𝒟) :
    hull 𝒟' = hull 𝒟 := by
  refine Set.Subset.antisymm (fun T ⟨T₀, h₀, hT⟩ => ⟨T₀, hD h₀, hT⟩) fun T ⟨T₀, h₀, hT⟩ => ?_
  obtain ⟨_, _, S, hS, -⟩ := h.exists_isInvertible
  have h1 := add_mem hT (h'.sub_mem (hD hS) h₀)
  rw [sub_add_sub_cancel] at h1
  exact ⟨_, hS, h1⟩

private theorem isMultiple_symm {σ τ : BorderFunction E F} (h : IsMultiple 1 𝒟 σ τ) :
    IsMultiple 1 𝒟 τ σ := fun _ _ S hS i => by rw [h S hS i, one_mul, one_mul]

end Class

variable {Z : Type*} [TopologicalSpace Z] {z₀ : Z} {D : Z → E →L[ℝ] F} {𝒟 : Z → Set (E →L[ℝ] F)}
  {σ' : BorderFunction E F} [CompleteSpace E] [CompleteSpace F]

/-- **Signs of a smaller class** for one parameter are continued to the whole class and to all
parameters. -/
theorem IsMoving.exists_orientsMoving_of_subset [SimplyConnectedSpace Z]
    [LocallyPathConnectedSpace Z] (hD : IsMoving D 𝒟) (hσ : Orients 𝒟' σ')
    (h : IsOperatorClass 𝒟') (h𝒟 : 𝒟' ⊆ 𝒟 z₀) :
    ∃ σ, OrientsMoving D 𝒟 σ ∧ IsMultiple 1 𝒟' σ' (σ z₀) := by
  obtain ⟨ρ, hρ, i⟩ := hσ.exists_hull h
  rw [hull_eq_hull h (hD.isOperatorClass z₀) h𝒟] at hρ
  have h1 : Orients (𝒟 z₀) ρ :=
    ⟨fun hS hS' => hρ.mul_eq_sign (subset_hull _ hS) (subset_hull _ hS')⟩
  obtain ⟨σ, hσ, j⟩ := hD.exists_orientsMoving h1
  exact ⟨σ, hσ, fun _ _ S hS k => by rw [j S (h𝒟 hS) k, one_mul, i S hS k]⟩

section Glueing

variable {E₁ F₁ E₂ F₂ ι : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂]
  {l : Filter ι} {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)} {𝒟₁' : Set (E₁ →L[ℝ] F₁)}
  {𝒟₂ : Set (E₂ →L[ℝ] F₂)} {σ₁' : BorderFunction E₁ F₁} {σ₂ : BorderFunction E₂ F₂} {χ : ℤ}

private theorem multiplies_of_subset {𝒟 : Set (E →L[ℝ] F)} {𝒟₁ : Set (E₁ →L[ℝ] F₁)}
    {σ : BorderFunction E F} {σ₁ : BorderFunction E₁ F₁} (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂)
    (h' : IsGlueing l P 𝒟' 𝒟₁' 𝒟₂) (hD : 𝒟' ⊆ 𝒟) (hD₁ : 𝒟₁' ⊆ 𝒟₁) (hσ : Orients 𝒟 σ)
    (hσ₁ : Orients 𝒟₁ σ₁) (hσ₂ : Orients 𝒟₂ σ₂) (e : IsMultiple 1 𝒟' σ' σ)
    (e₁ : IsMultiple 1 𝒟₁' σ₁' σ₁) (hχ : Multiplies l P χ 𝒟' σ' 𝒟₁' σ₁' 𝒟₂ σ₂) :
    Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂ := by
  obtain ⟨ρ, hρ, i⟩ := hσ.exists_hull h.whole
  obtain ⟨ρ₁, hρ₁, i₁⟩ := hσ₁.exists_hull h.first
  obtain ⟨ρ₂, hρ₂, i₂⟩ := hσ₂.exists_hull h.second
  have j := hull_eq_hull h'.whole h.whole hD
  have j₁ := hull_eq_hull h'.first h.first hD₁
  have h1 := h'.multiplies_hull hχ (j ▸ hρ) (j₁ ▸ hρ₁) hρ₂
    (fun _ _ S hS k => by rw [i S (hD hS) k, one_mul, e S hS k])
    (fun _ _ S hS k => by rw [i₁ S (hD₁ hS) k, one_mul, e₁ S hS k]) i₂
  rw [j, j₁] at h1
  have h2 : Multiplies l P χ 𝒟 ρ 𝒟₁ ρ₁ 𝒟₂ ρ₂ := fun _ _ _ _ S₁ S₂ hS₁ hS₂ k₁ k₂ =>
    (h1 S₁ S₂ (subset_hull _ hS₁) (subset_hull _ hS₂) k₁ k₂).imp fun _ h => ⟨h.1, h.2.mono
      fun _ h _ hT => h _ (subset_hull _ hT)⟩
  have h3 := h.multiplies_of_isMultiple h2 (isMultiple_symm i) (isMultiple_symm i₁)
    (isMultiple_symm i₂) (one_mul 1) (one_mul 1)
  rwa [one_mul, one_mul, one_mul] at h3

/-- **Signs multiply** for all parameters if they do on smaller classes for one parameter. -/
theorem OrientsMoving.multiplies_of_subset [PreconnectedSpace Z] {D₁ : Z → E₁ →L[ℝ] F₁}
    {𝒟₁ : Z → Set (E₁ →L[ℝ] F₁)} {σ : Z → BorderFunction E F} {σ₁ : Z → BorderFunction E₁ F₁}
    (hσ : OrientsMoving D 𝒟 σ) (hσ₁ : OrientsMoving D₁ 𝒟₁ σ₁) (hσ₂ : Orients 𝒟₂ σ₂)
    (h : ∀ z, IsGlueing l P (𝒟 z) (𝒟₁ z) 𝒟₂) (h' : IsGlueing l P 𝒟' 𝒟₁' 𝒟₂) (hD : 𝒟' ⊆ 𝒟 z₀)
    (hD₁ : 𝒟₁' ⊆ 𝒟₁ z₀) (e : IsMultiple 1 𝒟' σ' (σ z₀)) (e₁ : IsMultiple 1 𝒟₁' σ₁' (σ₁ z₀))
    (hχ : Multiplies l P χ 𝒟' σ' 𝒟₁' σ₁' 𝒟₂ σ₂) (z : Z) :
    Multiplies l P χ (𝒟 z) (σ z) (𝒟₁ z) (σ₁ z) 𝒟₂ σ₂ :=
  hσ.multiplies hσ₁ (hσ₂.orientsMoving (D := 0) ⟨continuous_const, fun _ => h'.second,
    fun hT _ => by rwa [Pi.zero_apply, Pi.zero_apply, sub_self, add_zero]⟩) h (z₀ := z₀)
      (InstantonKnot.multiplies_of_subset (h z₀) h' hD hD₁ (hσ.orients z₀) (hσ₁.orients z₀) hσ₂ e
        e₁ hχ) z

end Glueing

end FurtherProofs.InstantonKnot
