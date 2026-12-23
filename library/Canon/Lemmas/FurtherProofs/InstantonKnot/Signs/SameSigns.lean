/-
Orientations with the same signs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Coherent
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UniformSign

/-!
# Orientations with the same signs

Two families of operators may have an operator in common, with the same signs.  If this is so for
all operators of one family, on a union and on its halves, then the orientations of this family are
compatible with glueing if those of the other one are.

## Main definition

* `FurtherProofs.InstantonKnot.Orientation.SameAt`: the operators and the signs are the same.

## Main results

* `FurtherProofs.InstantonKnot.Orientation.IsGlued.of_sameAt`: glued orientations.
* `FurtherProofs.InstantonKnot.Orientation.IsGlued.eventuallyEq`: the signs by which the
  orientations of the union differ from those of the halves are unique.
-/

open Filter

namespace FurtherProofs.InstantonKnot.Orientation

section

variable {E F Z Z' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace Z] [TopologicalSpace Z'] {D : Z → E →L[ℝ] F}
  {D' : Z' → E →L[ℝ] F}

/-- The operators and their signs are the same at `z'` and `z`. -/
def SameAt (o' : Orientation D') (z' : Z') (o : Orientation D) (z : Z) : Prop :=
  D' z' = D z ∧ ∀ ⦃p q : ℕ⦄ ⦃S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)⦄, corner S = D' z' →
    S.IsInvertible → o'.sign z' S = o.sign z S

end

variable {ι : Type*} {l : Filter ι} {E F Z Z' : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, TopologicalSpace (Z i)] [∀ i, TopologicalSpace (Z' i)] {D : ∀ i, Z i → E i →L[ℝ] F i}
  {D' : ∀ i, Z' i → E i →L[ℝ] F i} {E₁ F₁ Z₁ Z₁' E₂ F₂ Z₂ Z₂' : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [TopologicalSpace Z₁]
  [TopologicalSpace Z₁'] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] [TopologicalSpace Z₂] [TopologicalSpace Z₂'] {D₁ : Z₁ → E₁ →L[ℝ] F₁}
  {D₁' : Z₁' → E₁ →L[ℝ] F₁} {D₂ : Z₂ → E₂ →L[ℝ] F₂} {D₂' : Z₂' → E₂ →L[ℝ] F₂}
  {P : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)} {χ χ' : ι → ℤ} {o : ∀ i, Orientation (D i)}
  {o' : ∀ i, Orientation (D' i)} {o₁ : Orientation D₁} {o₁' : Orientation D₁'}
  {o₂ : Orientation D₂} {o₂' : Orientation D₂'}

/-- **Glued orientations** of operators which have the same signs in another family. -/
theorem IsGlued.of_sameAt [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)]
    (h : IsGlued l P (fun i _ _ => χ i) o o₁ o₂) (hP : IsExhausting l P)
    (h₁ : ∀ z', ∃ z, o₁'.SameAt z' o₁ z) (h₂ : ∀ z', ∃ z, o₂'.SameAt z' o₂ z)
    (h₀ : ∀ᶠ i in l, ∀ z', ∃ z, (o' i).SameAt z' (o i) z) :
    IsGlued l P (fun i _ _ => χ i) o' o₁' o₂' := by
  intro z₁' z₂' p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂
  obtain ⟨z₁, h3, h4⟩ := h₁ z₁'
  obtain ⟨z₂, h5, h6⟩ := h₂ z₂'
  obtain ⟨ε, hε, h7⟩ := h z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ (hS₁.trans h3) (hS₂.trans h5) i₁ i₂
  obtain ⟨ε', hε', h8⟩ := hP.exists_isInvertible_glued (isInvertible_together i₁ i₂)
  rw [corner_together, hS₁, hS₂] at h8
  refine ⟨min ε ε', lt_min hε hε', ?_⟩
  filter_upwards [h7, h8, h₀] with i h7 h8 h9 z' hz'
  obtain ⟨z, h10, h11⟩ := h9 z'
  rw [h11 Pieces.corner_glued (h8 _ (hz'.mono (min_le_right _ _))), h4 hS₁ i₁, h6 hS₂ i₂, h10]
  refine h7 z ?_
  rw [← h10, ← h3, ← h5]
  exact hz'.mono (min_le_left _ _)

/-- **The signs of the unions are unique**, if there are operators which split. -/
theorem IsGlued.eventuallyEq (h : IsGlued l P (fun i _ _ => χ i) o o₁ o₂)
    (h' : IsGlued l P (fun i _ _ => χ' i) o o₁ o₂) {z₁ : Z₁} {z₂ : Z₂} {p₁ q₁ p₂ q₂ : ℕ}
    {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
    {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)} (hS₁ : corner S₁ = D₁ z₁)
    (hS₂ : corner S₂ = D₂ z₂) (i₁ : S₁.IsInvertible) (i₂ : S₂.IsInvertible)
    (hz : ∀ ε > 0, ∀ᶠ i in l, ∃ z, (P i).IsSplit (D i z) ((D₁ z₁).prodMap (D₂ z₂)) ε) :
    χ =ᶠ[l] χ' := by
  obtain ⟨ε, hε, h1⟩ := h z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂
  obtain ⟨ε', hε', h2⟩ := h' z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂
  have h3 : o₁.sign z₁ S₁ * o₂.sign z₂ S₂ ≠ 0 := by
    rcases o₁.sign_eq_one_or hS₁ i₁ with h | h <;> rcases o₂.sign_eq_one_or hS₂ i₂ with h' | h' <;>
      simp [h, h']
  filter_upwards [h1, h2, hz _ (lt_min hε hε')] with i h1 h2 ⟨z, h4⟩
  have h5 := (h1 z (h4.mono (min_le_left _ _))).symm.trans (h2 z (h4.mono (min_le_right _ _)))
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) (mul_right_cancel₀ h3 h5)

end FurtherProofs.InstantonKnot.Orientation
