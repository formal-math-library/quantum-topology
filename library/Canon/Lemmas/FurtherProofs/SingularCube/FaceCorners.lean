/-
Corners between the faces of the times of events.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Gaps

/-!
# Corners between faces

The times of finitely many events have a face for each way to cut the events into earlier and later
ones.  Where two faces meet there are three groups of events, and both gaps between them are large.

## Main definition

* `FurtherProofs.SingularCube.IsFace A B ρ e g`: coordinates near a face.

## Main result

* `FurtherProofs.SingularCube.IsFace.exists_corner`: the coordinates near two faces where these
  meet.
-/

open scoped ContDiff
open Finset

namespace FurtherProofs.SingularCube

variable {E : Type} [Fintype E] [DecidableEq E] {A A' B B' D : Finset E}
  {ρ ρ₁₂ ρ₂₃ : (E → ℝ) → E → ℝ} {R R₁₂ R₂₃ R₁ R₂ R₃ : Submodule ℝ (E → ℝ)}

omit [DecidableEq E] in
/-- Gaps do not change if all times change by the same amount. -/
theorem gap_congr (hA : A.Nonempty) (hB : B.Nonempty) {τ τ' : E → ℝ} {c : ℝ}
    (h : ∀ i ∈ A, τ i = τ' i + c) (h' : ∀ i ∈ B, τ i = τ' i + c) : gap A B τ = gap A B τ' := by
  have h1 : softMax B (-τ) = softMax B (-τ') + -c := softMax_eq_add hB fun i hi => by
    rw [Pi.neg_apply, Pi.neg_apply, h' i hi]
    ring
  rw [gap, gap, softMax_eq_add hA h, h1]
  ring

/-- **Coordinates near the face** at which the events in `B` are much later than those in `A`: the
times of both parts up to translation, and the gap between them, for times which `ρ` has put in the
right order. -/
structure IsFace (A B : Finset E) (ρ : (E → ℝ) → E → ℝ) (e : ((R₁ × R₂) × ℝ) ≃L[ℝ] R)
    (g : R₁ × R₂ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ g
  fst_eq (τ : R) : ((e.symm τ).1.1 : E → ℝ) = part A τ.1
  snd_eq (τ : R) : ((e.symm τ).1.2 : E → ℝ) = part B τ.1
  time_eq (τ : R) : 2 ≤ faceTime e g τ ∨ 2 ≤ gap A B (ρ τ) → faceTime e g τ = gap A B (ρ τ)

/-- Parameters with given coordinates near a face. -/
theorem eq_faceMap {Λ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
    [NormedSpace ℝ Λ'] {e : (Λ' × ℝ) ≃L[ℝ] Λ} {g : Λ' → ℝ} {l : Λ} {t : ℝ} {l' : Λ'}
    (h : (e.symm l).1 = l') (h' : faceTime e g l = t) : l = faceMap e g t l' := by
  rw [← h, ← h', faceMap_faceTime]

section Constant

variable {Λ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] (e : (Λ' × ℝ) ≃L[ℝ] Λ) (g : Λ' → ℝ) (d t : ℝ)

/-- A neck which is shorter by a constant. -/
theorem faceTime_add_const (l : Λ) : faceTime e (fun l => g l + d) l = faceTime e g l - d :=
  sub_add_eq_sub_sub _ _ _

theorem faceMap_add_const (l : Λ') : faceMap e (fun l => g l + d) (t - d) l = faceMap e g t l := by
  rw [faceMap, faceMap, ← add_assoc, sub_add_eq_add_sub, sub_add_cancel]

end Constant

/-- The parts of a part. -/
private theorem part_part (h : A ⊆ B) (τ : E → ℝ) : part A (part B τ).1 = part A τ :=
  part_congr (c := -mean B τ) fun i hi => by rw [part_apply_of_mem _ (h hi), sub_eq_add_neg]

/-- **Corners between two faces.**  At the corner the events are those in `A`, then those in `D` and
then those in `B`. -/
theorem IsFace.exists_corner {e : ((R₁ × R₂₃) × ℝ) ≃L[ℝ] R} {g : R₁ × R₂₃ → ℝ}
    (h : IsFace A B' ρ e g) {e' : ((R₁₂ × R₃) × ℝ) ≃L[ℝ] R} {g' : R₁₂ × R₃ → ℝ}
    (h' : IsFace A' B ρ e' g') {e₁₂ : ((R₁ × R₂) × ℝ) ≃L[ℝ] R₁₂} {g₁₂ : R₁ × R₂ → ℝ}
    (h₁₂ : IsFace A D ρ₁₂ e₁₂ g₁₂) {e₂₃ : ((R₂ × R₃) × ℝ) ≃L[ℝ] R₂₃} {g₂₃ : R₂ × R₃ → ℝ}
    (h₂₃ : IsFace D B ρ₂₃ e₂₃ g₂₃) (hA : A.Nonempty) (hD : D.Nonempty) (hB : B.Nonempty)
    (hAD : A ∪ D = A') (hDB : D ∪ B = B') {τ : R} (ht : 2 ≤ faceTime e g τ)
    (ht' : 2 ≤ faceTime e' g' τ) (hρ₁₂ : ∃ c, ∀ i ∈ A', ρ₁₂ (part A' τ.1).1 i = ρ τ i + c)
    (hρ₂₃ : ∃ c, ∀ i ∈ B', ρ₂₃ (part B' τ.1).1 i = ρ τ i + c) :
    ∃ τ₂, (e.symm τ).1.2 = faceMap e₂₃ g₂₃ (faceTime e' g' τ) (τ₂, (e'.symm τ).1.2) ∧
      (e'.symm τ).1.1 = faceMap e₁₂ g₁₂ (faceTime e g τ) ((e.symm τ).1.1, τ₂) := by
  subst hAD hDB
  have h1 := h.time_eq τ (.inl ht)
  have h2 := h'.time_eq τ (.inl ht')
  have h3 : faceTime e₂₃ g₂₃ (e.symm τ).1.2 = faceTime e' g' τ := by
    obtain ⟨c, hc⟩ := hρ₂₃
    have h4 : gap D B (ρ₂₃ (e.symm τ).1.2) = faceTime e' g' τ := by
      rw [h.snd_eq, h2, gap_congr hD hB (fun i hi => hc i (mem_union_left _ hi))
        fun i hi => hc i (mem_union_right _ hi)]
      exact (gap_union_left hD (h1 ▸ ht)).symm
    rw [← h4]
    exact h₂₃.time_eq _ (.inr (h4 ▸ ht'))
  have h4 : faceTime e₁₂ g₁₂ (e'.symm τ).1.1 = faceTime e g τ := by
    obtain ⟨c, hc⟩ := hρ₁₂
    have h4 : gap A D (ρ₁₂ (e'.symm τ).1.1) = faceTime e g τ := by
      rw [h'.fst_eq, h1, gap_congr hA hD (fun i hi => hc i (mem_union_left _ hi))
        fun i hi => hc i (mem_union_right _ hi)]
      exact (gap_union_right hD (h2 ▸ ht')).symm
    rw [← h4]
    exact h₁₂.time_eq _ (.inr (h4 ▸ ht))
  refine ⟨(e₂₃.symm (e.symm τ).1.2).1.1, eq_faceMap (Prod.ext rfl (Subtype.ext ?_)) h3,
    eq_faceMap (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) h4⟩
  · rw [h₂₃.snd_eq, h.snd_eq, h'.snd_eq, part_part subset_union_right]
  · rw [h₁₂.fst_eq, h'.fst_eq, h.fst_eq, part_part subset_union_left]
  · rw [h₁₂.snd_eq, h'.fst_eq, h₂₃.fst_eq, h.snd_eq, part_part subset_union_right,
      part_part subset_union_left]

end FurtherProofs.SingularCube
