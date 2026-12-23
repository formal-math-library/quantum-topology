/-
Regular solutions with limits on disjoint unions of halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.MatchedFamily
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumLimits
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumSign

/-!
# Regular solutions on disjoint unions of halves

Regular solutions with insertions on finitely many halves, which have limits on the necks, are one
on the disjoint union of the halves.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsSum.isRegularToward`
* `FurtherProofs.PropertyP.TwistedHalf.IsSum.hasRegularLimit`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf.IsSum

variable {N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {α : Type} [Fintype α] {K : α → Type} [∀ a, TopologicalSpace (K a)] [∀ a, ChartedSpace H' (K a)]
  [∀ a, MulAction (Fin 2 → ℤˣ) (K a)] {e : ∀ a, Fin 3 → (y : K a) → TangentSpace J y}
  {B : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ} {b : ∀ a, K a → ℍ[ℝ]}
  {L : TwistedHalf f A c} {M : ∀ a, TwistedHalf (e a) (B a) (b a)} {φ : ∀ a, K a → N}
  {j : ∀ a, (M a).toPiece → L.toPiece} (h : L.IsSum M φ j)
  [∀ a, MeasurableSpace (M a).toPiece] [∀ a, BorelSpace (M a).toPiece]
  [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
  {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {Q : ∀ a, Perturbation (I := 𝓡 4) (M a).toPiece.frame pairTwist}
  {ι : α → Type*} [∀ a, Fintype (ι a)] {ι' : Type*} [Fintype ι'] {i : (Σ a, ι a) ≃ ι'} {ϑ : Type}
  [Fintype ϑ] {C : ∀ a, Insertions (M a).toPiece.frame (Fin 2 → ℤˣ) (ι a) ϑ ℂ}
  {C' : Insertions L.toPiece.frame (Fin 2 → ℤˣ) ι' ϑ ℂ} (hP : P.IsSum Q j) (hC : C'.IsSum C i j)
  (hC' : C'.IsAdmissible P) (hQ : ∀ a, (C a).IsAdmissible (Q a))
  (hCr : ∀ a n k, ((C a).path n k).RunsIn ((C a).region n))
  {X D : Fin 4 → L.toPiece → ℍ[ℝ]} {p : ι' → L.toPiece} {w : ∀ a, ι a → (M a).toPiece}
  (hp : ∀ a n, p (i ⟨a, n⟩) = j a (w a n))

include h hP hC hC' hQ hCr hp

/-- **Regular solutions with limits** on a disjoint union. -/
theorem isRegularToward (H : ∀ a, IsRegularToward (M a).toPiece.isLocalFrameOn (Q a) (C a)
      (M a).neckTime (fun k x => X k (j a x)) (fun k x => D k (j a x)) (w a)) :
    IsRegularToward L.toPiece.isLocalFrameOn P C' L.neckTime X D p where
  isSolution := (hP.isSolution_iff h.isEmbedding h.bijective).2 fun a => (H a).isSolution
  exists_norm_le := (Piece.exists_norm_le_sigma_iff h.bijective).2 fun a => (H a).exists_norm_le
  exists_hasGap := by
    choose K hK using fun a => (H a).exists_hasGap
    exact ⟨_, (Piece.hasGap_sigma_iff h.isEmbedding h.bijective).2 fun a ψ hψ =>
      (hK a ψ hψ).trans (by gcongr; exact Finset.le_sup (f := K) (Finset.mem_univ a))⟩
  hasEndLimit := (hP.hasEndLimit_iff h.isEmbedding h.bijective).2 fun a => by
    simpa only [h.neckTime_eq] using (H a).hasEndLimit
  mem_domain n := by
    obtain ⟨⟨a, n⟩, rfl⟩ := i.surjective n
    rw [(hC.isImage a).domain_eq, hp]
    exact ⟨_, (H a).mem_domain n, rfl⟩
  value_eq_zero := funext fun n => by
    obtain ⟨⟨a, n⟩, rfl⟩ := i.surjective n
    exact ((hC.isImage a).value_eq (hQ a).isTransportWeight (hCr a) (fun _ _ _ => rfl)
      ((hQ a).domain_subset n ((H a).mem_domain n)) (hp a n)).trans (congrFun (H a).value_eq_zero n)
  isRegular := isRegularInsertion_of_sigma h.isEmbedding h.bijective hP hC hC' hQ
    ((Piece.isConnection_sigma_iff h.isEmbedding h.bijective).2 fun a =>
      (H a).isSolution.isConnection)
    (fun a n => (hQ a).domain_subset n ((H a).mem_domain n)) hp fun a => (H a).isRegular

/-- **Regular solutions with limits on the slices** of a disjoint union. -/
theorem hasRegularLimit {β : Fin 3 → N → ℍ[ℝ]} (H : ∀ a, (M a).HasRegularLimit (Q a) (C a)
      (fun k y => β k (φ a y)) (fun k x => X k (j a x)) (fun k x => D k (j a x)) (w a)) :
    L.HasRegularLimit P C' β X D p where
  isRegularToward := h.isRegularToward hP hC hC' hQ hCr hp fun a => (H a).isRegularToward
  hasExpLimit := by
    choose δ hδ K hK using fun a => (H a).hasExpLimit
    obtain ⟨δ₀, hδ₀, hδ'⟩ : ∃ δ₀ > 0, ∀ a, δ₀ ≤ δ a :=
      let ⟨s, hs, hs'⟩ := Pi.exists_forall_pos_add_lt hδ
      ⟨s, hs, fun a => by simpa using (hs' a).le⟩
    refine ⟨δ₀, hδ₀, ∑ a, |K a|, fun z hz k => ?_⟩
    obtain ⟨a, x, rfl⟩ := Piece.exists_eq_of_sigma h.bijective z
    rw [h.neckTime_eq] at hz ⊢
    have h1 := one_pos.trans_le hz
    obtain ⟨y, hy⟩ := (M a).isProductEnd.exists_eq h1
    have h2 := hK a x hz k
    have h3 : L.neck.symm (j a x) = ((M a).neckTime x, φ a y) := by
      rw [← hy, ← h.neck_eq a _ y h1, hy]
      exact L.neck.left_inv (L.isProductEnd.mem_source h1)
    have h4 : (M a).neck.symm x = ((M a).neckTime x, y) := by
      conv_lhs => rw [← hy]
      exact (M a).neck.left_inv ((M a).isProductEnd.mem_source h1)
    simp only [h3, h4, h.turn_eq] at h2 ⊢
    refine h2.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_nonneg _)).trans ?_)
    gcongr
    · exact Finset.single_le_sum (f := fun a => |K a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    · exact hδ' a
  isConstantAt t ht z := by
    obtain ⟨⟨a, y⟩, rfl⟩ := h.bijective_slices.2 z
    have h1 := (H a).isConstantAt t ht y
    simp only [productForm, h.turn_eq, h.neck_eq a t y (one_pos.trans_le ht)] at h1 ⊢
    exact h1

end FurtherProofs.PropertyP.TwistedHalf.IsSum
