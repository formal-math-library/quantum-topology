/-
Glued orientations with other cuts and with the halves in the other order.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ClosePieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.GluedSwap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OtherOrder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SameSigns

/-!
# Glued orientations with the halves in the other order

Let orientations be compatible with glueing, with the second half first.  Then operators which have
the same signs in other families are oriented in a way which is compatible with glueing, with the
first half first and with cuts which are close to the given ones.  The sign of the exchange is the
product of the parities of the halves.

## Main result

* `FurtherProofs.InstantonKnot.Orientation.IsGlued.of_swap`: the theorem.
-/

open Filter

namespace FurtherProofs.InstantonKnot

variable {ι ι' : Type*} {l : Filter ι} {l' : Filter ι'} {φ : ι' → ι} {E F Z : ι → Type*}
  {Z' : ι' → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [∀ i, CompleteSpace (E i)]
  [∀ i, CompleteSpace (F i)] [∀ i, TopologicalSpace (Z i)] [∀ i, TopologicalSpace (Z' i)]
  {D : ∀ i, Z i → E i →L[ℝ] F i} {D' : ∀ i, Z' i → E (φ i) →L[ℝ] F (φ i)}
  {E₁ F₁ Z₁ Z₁' E₂ F₂ Z₂ Z₂' : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [TopologicalSpace Z₁]
  [TopologicalSpace Z₁'] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [TopologicalSpace Z₂]
  [TopologicalSpace Z₂'] {D₁ : Z₁ → E₁ →L[ℝ] F₁} {D₁' : Z₁' → E₁ →L[ℝ] F₁}
  {D₂ : Z₂ → E₂ →L[ℝ] F₂} {D₂' : Z₂' → E₂ →L[ℝ] F₂}
  {P : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)}
  {P' : ∀ i, Pieces (E (φ i)) (F (φ i)) (E₁ × E₂) (F₁ × F₂)} {χ : ι → ℤ}
  {o : ∀ i, Orientation (D i)} {o' : ∀ i, Orientation (D' i)} {o₁ : Orientation D₁}
  {o₁' : Orientation D₁'} {o₂ : Orientation D₂} {o₂' : Orientation D₂'} {a b : ZMod 2}

/-- Glued orientations with other cuts and with the halves in the other order, for operators which
have the same signs in other families. -/
theorem Orientation.IsGlued.of_swap
    (h : Orientation.IsGlued l (fun i => (P i).swap) (fun i _ _ => χ i) o o₂ o₁)
    (hφ : Tendsto φ l' l) (hP : IsExhausting l' fun i => P (φ i))
    (h₀ : ∀ i z', ∃ z, (o' i).SameAt z' (o (φ i)) z) (h₁ : ∀ z', ∃ z, o₁'.SameAt z' o₁ z)
    (h₂ : ∀ z', ∃ z, o₂'.SameAt z' o₂ z)
    (ha : ∀ z {p q : ℕ} (S : E₁ × (Fin p → ℝ) →L[ℝ] F₁ × (Fin q → ℝ)), corner S = D₁' z →
      S.IsInvertible → ((p + q : ℕ) : ZMod 2) = a)
    (hb : ∀ z {p q : ℕ} (S : E₂ × (Fin p → ℝ) →L[ℝ] F₂ × (Fin q → ℝ)), corner S = D₂' z →
      S.IsInvertible → ((p + q : ℕ) : ZMod 2) = b)
    (hPP' : ∀ η > 0, ∀ᶠ i in l', (P (φ i)).IsClose (P' i) η) :
    Orientation.IsGlued l' P' (fun i _ _ => χ (φ i) * (-1) ^ (a * b).val) o' o₁' o₂' := by
  have h3 : Orientation.IsGlued l' (fun i => (P (φ i)).swap) (fun i _ _ => χ (φ i))
      (fun i => o (φ i)) o₂ o₁ := fun z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ e₁ e₂ i₁ i₂ =>
    (h z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ e₁ e₂ i₁ i₂).imp fun _ h1 => ⟨h1.1, hφ.eventually h1.2⟩
  have h4 := (h3.of_sameAt hP.swap h₂ h₁ (.of_forall h₀)).swap hP.swap hb ha
  refine (h4.of_eq rfl (funext fun i => funext₂ fun _ _ => ?_)).of_isClose hP hPP'
  rw [mul_comm, mul_comm b]

end FurtherProofs.InstantonKnot
