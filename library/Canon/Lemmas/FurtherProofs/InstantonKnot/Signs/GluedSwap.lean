/-
Orientations which are compatible with glueing: parts of families, and the order of the halves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Coherent
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UniformSign

/-!
# The order of the halves

If orientations are compatible with glueing, they are so with the halves in the other order, up to
a sign which depends on the parities of the indices.

## Main results

* `FurtherProofs.InstantonKnot.Orientation.IsGlued.comap`: parts of families of operators.
* `FurtherProofs.InstantonKnot.Orientation.IsGlued.swap`: the halves in the other order.
-/

open Filter

namespace FurtherProofs.InstantonKnot

open PropertyP

/-- The order of the halves is changed twice. -/
theorem Pieces.swap_swap {E F E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (P : Pieces E F (E₁ × E₂) (F₁ × F₂)) :
    P.swap.swap = P :=
  rfl

section Comap

variable {ι ι' : Type*} {E F : Type*} {Z : ι → Type*} {Z' : ι' → Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ i, TopologicalSpace (Z i)]
  [∀ i, TopologicalSpace (Z' i)] {D : ∀ i, Z i → E →L[ℝ] F} {D' : ∀ i, Z' i → E →L[ℝ] F}
  {E₁ F₁ Z₁ Z₁' E₂ F₂ Z₂ Z₂' : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [TopologicalSpace Z₁] [TopologicalSpace Z₁']
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [TopologicalSpace Z₂] [TopologicalSpace Z₂'] {D₁ : Z₁ → E₁ →L[ℝ] F₁} {D₁' : Z₁' → E₁ →L[ℝ] F₁}
  {D₂ : Z₂ → E₂ →L[ℝ] F₂} {D₂' : Z₂' → E₂ →L[ℝ] F₂} {l : Filter ι} {l' : Filter ι'}
  {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)} {P' : ι' → Pieces E F (E₁ × E₂) (F₁ × F₂)}
  {χ : ι → Z₁ → Z₂ → ℤ} {χ' : ι' → Z₁' → Z₂' → ℤ} {o : ∀ i, Orientation (D i)}
  {o₁ : Orientation D₁} {o₂ : Orientation D₂} {o' : ∀ i, Orientation (D' i)}
  {o₁' : Orientation D₁'} {o₂' : Orientation D₂'} {φ : ι' → ι} {f : ∀ i, Z' i → Z (φ i)}
  {f₁ : Z₁' → Z₁} {f₂ : Z₂' → Z₂}

/-- **Orientations of parts of the families** are compatible with glueing, too. -/
theorem Orientation.IsGlued.comap (h : Orientation.IsGlued l P χ o o₁ o₂) (hφ : Tendsto φ l' l)
    (hP : ∀ i, P' i = P (φ i)) (hχ : ∀ i z₁ z₂, χ' i z₁ z₂ = χ (φ i) (f₁ z₁) (f₂ z₂))
    (hD : ∀ i z, D' i z = D (φ i) (f i z)) (hD₁ : ∀ z, D₁' z = D₁ (f₁ z))
    (hD₂ : ∀ z, D₂' z = D₂ (f₂ z))
    (ho : ∀ i z {p q : ℕ} (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)),
      (o' i).sign z S = (o (φ i)).sign (f i z) S)
    (ho₁ : ∀ z {p q : ℕ} (S : E₁ × (Fin p → ℝ) →L[ℝ] F₁ × (Fin q → ℝ)),
      o₁'.sign z S = o₁.sign (f₁ z) S)
    (ho₂ : ∀ z {p q : ℕ} (S : E₂ × (Fin p → ℝ) →L[ℝ] F₂ × (Fin q → ℝ)),
      o₂'.sign z S = o₂.sign (f₂ z) S) :
    Orientation.IsGlued l' P' χ' o' o₁' o₂' := by
  intro z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ i₁ i₂
  obtain ⟨ε, hε, h3⟩ := h (f₁ z₁) (f₂ z₂) p₁ q₁ p₂ q₂ S₁ S₂ (h₁.trans (hD₁ z₁)) (h₂.trans (hD₂ z₂))
    i₁ i₂
  refine ⟨ε, hε, (hφ.eventually h3).mono fun i h4 z hz => ?_⟩
  rw [hP, hD, hD₁, hD₂] at hz
  rw [hP, hχ, hD, ho, ho₁, ho₂, h4 _ hz]

end Comap

variable {ι : Type*} {l : Filter ι} {E F Z : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, TopologicalSpace (Z i)] {D : ∀ i, Z i → E i →L[ℝ] F i}
  {E₁ F₁ Z₁ E₂ F₂ Z₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [TopologicalSpace Z₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [TopologicalSpace Z₂] {D₁ : Z₁ → E₁ →L[ℝ] F₁}
  {D₂ : Z₂ → E₂ →L[ℝ] F₂} {P P' : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)}
  {χ χ' : ι → Z₁ → Z₂ → ℤ} {o : ∀ i, Orientation (D i)} {o₁ : Orientation D₁} {o₂ : Orientation D₂}

/-- An operator which splits with the halves in the other order. -/
theorem Pieces.IsSplit.of_swap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Pieces E F (E₁ × E₂) (F₁ × F₂)} {T : E →L[ℝ] F}
    {S₁ : E₁ →L[ℝ] F₁} {S₂ : E₂ →L[ℝ] F₂} {ε : ℝ} (h : P.swap.IsSplit T (S₂.prodMap S₁) ε) :
    P.IsSplit T (S₁.prodMap S₂) ε where
  comm_cut u := ((Prod.norm_def _).trans (max_comm _ _)).trans_le (h.comm_cut u)
  comm_glue v := (h.comm_glue v.swap).trans_eq (congrArg (ε * ·) (max_comm _ _))

namespace Orientation

/-- The cuts and the signs in another form. -/
theorem IsGlued.of_eq (h : IsGlued l P χ o o₁ o₂) (hP : P = P') (hχ : χ = χ') :
    IsGlued l P' χ' o o₁ o₂ :=
  hP ▸ hχ ▸ h

/-- **The halves in the other order.** -/
theorem IsGlued.swap [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)] [CompleteSpace E₁]
    [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂] (h : IsGlued l P χ o o₁ o₂)
    (hP : IsExhausting l P) {a : Z₁ → ZMod 2} {b : Z₂ → ZMod 2}
    (ha : ∀ z {p q : ℕ} (S : E₁ × (Fin p → ℝ) →L[ℝ] F₁ × (Fin q → ℝ)), corner S = D₁ z →
      S.IsInvertible → ((p + q : ℕ) : ZMod 2) = a z)
    (hb : ∀ z {p q : ℕ} (S : E₂ × (Fin p → ℝ) →L[ℝ] F₂ × (Fin q → ℝ)), corner S = D₂ z →
      S.IsInvertible → ((p + q : ℕ) : ZMod 2) = b z) :
    IsGlued l (fun i => (P i).swap) (fun i z₂ z₁ => (-1) ^ (a z₁ * b z₂).val * χ i z₁ z₂)
      o o₂ o₁ := by
  intro z₂ z₁ p₂ q₂ p₁ q₁ S₂ S₁ hS₂ hS₁ i₂ i₁
  have j := isInvertible_together i₁ i₂
  have j' := isInvertible_swapped i₁ i₂
  have hc : corner (E := E₁ × E₂) (F := F₁ × F₂) (together S₁ S₂) =
    corner (E := E₁ × E₂) (F := F₁ × F₂) (swapped S₁ S₂) := corner_together.trans corner_swapped.symm
  obtain ⟨ε, hε, h1⟩ := h z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂
  obtain ⟨ε₁, hε₁, h2⟩ := hP.exists_isInvertible_glued j
  obtain ⟨ε₂, hε₂, h3⟩ := hP.exists_isInvertible_glued j'
  obtain ⟨ε₃, hε₃, h4⟩ := hP.exists_sign_glued_eq j' j (by
    rw [hc, sub_self]
    exact zero_mem _)
  simp only [corner_together, corner_swapped, hS₁, hS₂] at h2 h3 h4
  refine ⟨min (min ε ε₁) (min ε₂ ε₃), by positivity, ?_⟩
  filter_upwards [h1, h2, h3, h4] with i f1 f2 f3 f4 z hz
  have hz' := hz.of_swap
  have k1 := f2 _ (hz'.mono ((min_le_left _ _).trans (min_le_right _ _)))
  have k2 := f3 _ (hz'.mono ((min_le_right _ _).trans (min_le_left _ _)))
  have k3 := hz'.mono ((min_le_right _ _).trans (min_le_right _ _))
  have e1 := (o i).sign_eq_mul_relSign Pieces.corner_glued Pieces.corner_glued k2 k1
  have e2 := f4 (D i z) (D i z) k3 k3 (by
    rw [sub_self]
    exact zero_mem _)
  rw [sign_swapped_together i₁ i₂] at e2
  rw [f1 z (hz'.mono ((min_le_left _ _).trans (min_le_left _ _)))] at e1
  have e3 : (-1 : ℤ) ^ (a z₁ * b z₂).val = (-1) ^ ((p₁ + q₁) * (p₂ + q₂)) := by
    rw [← ha z₁ S₁ hS₁ i₁, ← hb z₂ S₂ hS₂ i₂, ← Nat.cast_mul, ZMod.val_natCast,
      ← neg_one_pow_eq_pow_mod_two]
  have e4 : (-1 : ℤ) ^ (p₁ * (p₂ + q₂)) * (-1) ^ (p₁ * p₂ + q₁ * q₂) =
      (-1) ^ (p₂ * (p₁ + q₁)) * (-1) ^ ((p₁ + q₁) * (p₂ + q₂)) := by
    rw [← pow_add, ← pow_add, show p₂ * (p₁ + q₁) + (p₁ + q₁) * (p₂ + q₂) =
      p₁ * (p₂ + q₂) + (p₁ * p₂ + q₁ * q₂) + 2 * (p₂ * q₁) by ring, pow_add _ _ (2 * _), pow_mul,
      neg_one_sq, one_pow, mul_one]
  have e5 : (-1 : ℤ) ^ (p₁ * p₂ + q₁ * q₂) * (-1) ^ (p₁ * p₂ + q₁ * q₂) = 1 := by
    rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
  replace e1 := e1.trans (congrArg _ e2)
  change (o i).sign z ((P i).glued (D i z) (swapped S₁ S₂)) = _
  rw [e3]
  generalize (o i).sign z ((P i).glued (D i z) (swapped S₁ S₂)) = X at e1 ⊢
  linear_combination (-(-1 : ℤ) ^ (p₁ * p₂ + q₁ * q₂)) * e1 - X * e5 +
    χ i z₁ z₂ * (o₁.sign z₁ S₁ * o₂.sign z₂ S₂) * e4

end Orientation

end FurtherProofs.InstantonKnot
