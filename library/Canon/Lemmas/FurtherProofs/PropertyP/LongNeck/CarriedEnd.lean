/-
The perturbations of two halves agree on the neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Translates
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Half

/-!
# End terms on a neck

If the perturbations of the two halves of a neck are on the neck the same term of the slices, seen
from the two sides, then the identification of the halves carries the one to the other.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.isCarriedBy_of_isEndTerm`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The opposite of a rotation acts in the same way on self-dual parts. -/
theorem selfDualTurn_neg (R : Matrix (Fin 4) (Fin 4) ℝ) : selfDualTurn (-R) = selfDualTurn R := by
  ext i k
  simp only [selfDualTurn, minor, Matrix.of_apply, Matrix.neg_apply, neg_mul_neg]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {hf : IsLocalFrameOn J E' ∞ f univ}

/-- **The end terms agree on the neck.** -/
theorem TwistedHalf.isCarriedBy_of_isEndTerm {L : TwistedHalf f A c}
    {R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c} [MeasurableSpace L.toPiece]
    [BorelSpace L.toPiece] [MeasurableSpace R.toPiece] [BorelSpace R.toPiece]
    {hf' : IsLocalFrameOn J E' ∞ (fun i y => -f i y) univ}
    {S : SliceTerm hf pairTwist} {S' : SliceTerm hf' pairTwist}
    (hS : ∀ B, S'.toFun (-B) = S.toFun B) (hS' : ∀ B b, S'.deriv (-B) (-b) = S.deriv B b)
    {P₁ : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
    {P₂ : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist}
    (h₁ : P₁.IsEndTerm S L.neckTime A L.neck fun _ => 1)
    (h₂ : P₂.IsEndTerm S' R.neckTime (fun y => -A y) R.neck fun _ => 1)
    {X : TwistedSpace} {i : OpenPartialHomeomorph L.toPiece X}
    {k : OpenPartialHomeomorph R.toPiece X} {σ : X → ℝ} {T : ℝ}
    (h : IsLongNeck (Fin 2 → ℤˣ) L.toPiece.frame R.toPiece.frame X.frame i k L.neckTime R.neckTime
      σ T) (hik : ∀ t y, 0 < t → t < 2 * T → i (L.neck (t, y)) = k (R.neck (2 * T - t, y))) :
    P₁.IsCarriedBy P₂ (fun x => max 0 (L.neckTime x)) (i.trans k.symm) := by
  have key : ∀ x ∈ (i.trans k.symm).source, ∃ t y, 0 < t ∧ t < 2 * T ∧ x = L.neck (t, y) := by
    intro x hx
    have h3 : x ∈ i.source ∧ i x ∈ k.target := hx
    rw [h.left.source_eq, h.right.target_eq] at h3
    have h4 := h.left.apply_eq x h3.1
    have h5 : -σ (i x) < T := h3.2
    have h6 : 0 < L.neckTime x := by linarith
    obtain ⟨y, hy⟩ := L.isProductEnd.isNeckEnd.exists_eq x h6
    exact ⟨_, y, h6, h3.1, hy.symm⟩
  have hmap : ∀ {t} y, 0 < t → t < 2 * T →
      (i.trans k.symm) (L.neck (t, y)) = R.neck (2 * T - t, y) := fun {t} y ht ht' => by
    refine (congrArg k.symm (hik t y ht ht')).trans (k.left_inv ?_)
    rw [h.right.source_eq]
    exact (R.isProductEnd.height (2 * T - t, y) (by linarith)).trans_lt (by linarith)
  have hform : ∀ {B : Fin 4 → R.toPiece → ℍ[ℝ]} {C : Fin 4 → L.toPiece → ℍ[ℝ]} {t : ℝ} {y : N},
      0 < t → t < 2 * T → (∀ z, max 0 (L.neckTime z) = max 0 (L.neckTime (L.neck (t, y))) →
        ∀ m, B m ((i.trans k.symm) z) = C m z) →
      sliceForm (fun y => -A y) R.neck B (2 * T - t) = -sliceForm A L.neck C t :=
    fun {B C t y} ht ht' hBC => by
      funext m z
      have h3 : ∀ l, B l (R.neck (2 * T - t, z)) = C l (L.neck (t, z)) := fun l => by
        rw [← hmap z ht ht']
        exact hBC _ (by rw [L.isProductEnd.height _ ht, L.isProductEnd.height _ ht]) l
      simp only [sliceForm, productForm, h3, Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib,
        Pi.neg_apply]
  have hturn : ∀ {y} {w w' : Fin 3 → ℍ[ℝ]}, (∀ m, ∑ l, selfDualTurn (A y) m l • w l =
      ∑ l, selfDualTurn (A y) m l • w' l) → w = w' := fun {y w w'} hw =>
    sub_eq_zero.1 (eq_zero_of_sum_selfDualTurn (L.isProductEnd.turn_mem y) fun m => by
      simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib, hw m, sub_self])
  refine ⟨fun {B C x} m hB hC hx hBC => ?_, fun {B b C a x} m hB hb hC ha hx hBC hba => ?_⟩
  · obtain ⟨t, y, ht, ht', rfl⟩ := key x hx
    rw [hmap y ht ht']
    refine congrFun (hturn (y := y) (w := fun m => P₂.toFun B m (R.neck (2 * T - t, y)))
      (w' := fun m => P₁.toFun C m (L.neck (t, y))) fun m => ?_) m
    rw [h₁.toFun_eq m y hC ht, ← selfDualTurn_neg, h₂.toFun_eq m y hB (by linarith),
      hform ht ht' hBC, hS]
  · obtain ⟨t, y, ht, ht', rfl⟩ := key x hx
    rw [hmap y ht ht']
    refine congrFun (hturn (y := y) (w := fun m => P₂.deriv B b m (R.neck (2 * T - t, y)))
      (w' := fun m => P₁.deriv C a m (L.neck (t, y))) fun m => ?_) m
    rw [h₁.deriv_eq m y hC ha ht, ← selfDualTurn_neg, h₂.deriv_eq m y hB hb (by linarith),
      hform ht ht' hBC, hform ht ht' hba, hS']

end FurtherProofs.PropertyP
