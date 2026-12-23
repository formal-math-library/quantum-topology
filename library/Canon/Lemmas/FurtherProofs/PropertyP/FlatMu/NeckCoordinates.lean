/-
Connections on a neck in the coordinates of the two sheets.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.NeckRelations

/-!
# Connections on a neck in coordinates

## Main result

* `FurtherProofs.PropertyP.IsFramedNeck.exists_isNeckPair`: the pair of forms.
-/

open scoped ContDiff Quaternion
open Set FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {d d' : Fin 3 → G} {up low : ℝ × ℂ → N}
  {e : Fin 3 → (x : N) → TangentSpace I x}

/-- **The neck in coordinates.** -/
theorem IsFramedNeck.exists_isNeckPair (hN : IsFramedNeck I e q d d' up low)
    (he : IsLocalFrameOn I E ∞ e univ) : ∃ C, 0 ≤ C ∧ ∀ A δ, IsConnection I q A → 0 ≤ δ →
      (∀ i j y, ‖curvature he A i j y‖ ≤ δ) → IsNeckPair (q (d 0)) (q (d' 2)) (C * δ)
        (formPullback he up A) (formPullback he low A) := by
  obtain ⟨C₁, hC₁, h₁⟩ := hN.isSheet_up.exists_norm_formCurvature_le he hN.isTwist
  obtain ⟨C₂, hC₂, h₂⟩ := hN.isSheet_low.exists_norm_formCurvature_le he hN.isTwist
  refine ⟨C₁ + C₂, by positivity, fun A δ hA hδ0 hδ => ?_⟩
  have hd := hN.time_eq fun g x => hN.isTwist.eq_one_of_smul_eq g x
  have hu := hN.isSheet_up.isSheetConnection (he := he) hN.isTwist hA
  have hl := hN.isSheet_low.isSheetConnection (he := he) hN.isTwist hA
  have key : ∀ {p X : ℍ[ℝ]}, p = 1 ∨ p = -1 → p * X * p⁻¹ = X := fun {p X} hp => by
    rcases hp with rfl | rfl <;> simp
  have h2 : ∀ x ∈ coreSheet, ∀ v w, ‖formCurvature (formPullback he low A) x v w‖ ≤
      (C₁ + C₂) * δ * ‖v‖ * ‖w‖ := fun x hx v w => (h₂ A δ hA hδ0 hδ x hx v w).trans (by
        gcongr
        linarith)
  exact {
    nonneg := by positivity
    norm_m := hu.norm_eq_one 0
    norm_p := hl.norm_eq_one 2
    anticommute := hd ▸ hN.anticommute
    up := hu.isConnectionOn
    low := hl.isConnectionOn
    curvature_up := fun x v w hx => (h₁ A δ hA hδ0 hδ x hx v w).trans (by
      gcongr
      linarith)
    curvature_low := fun x v w hx => h2 x hx v w
    up_time := hu.add_time
    up_one := fun x v hx => (hu.add_one x v hx).trans (key hN.up_one)
    up_I := fun x v hx => (hu.add_I x v hx).trans (key hN.up_I)
    low_time := fun x v hx => hd ▸ hl.add_time x v hx
    low_one := fun x v hx => (hl.add_one x v hx).trans (key hN.low_one)
    low_I := hl.add_I
    time := fun t => by
      rw [hN.formPullback_up_time he A ringPoint_mem_gluingRing, ringInversion_ringPoint]
    ring := fun hu' hx hy =>
      hN.norm_segmentTransport_sub_le hl.isConnectionOn (by positivity) h2 hu' hx hy }

end FurtherProofs.PropertyP
