/-
Retractions of a manifold with cylindrical ends to compact parts.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.End

/-!
# Retractions to compact parts

On the ends of a manifold the time can be slowed down until it stops.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.exists_stop`: a smooth map which stops the time on the
  ends.
* `FurtherProofs.InstantonKnot.IsEndSystem.exists_retraction`: a smooth map to a compact part.
-/

open scoped Manifold ContDiff
open Set Manifold
open FurtherProofs.PropertyP (stepCutoff stepCutoff_eq_one stepCutoff_eq_zero stepCutoff_nonneg
  stepCutoff_le_one contDiff_stepCutoff)

noncomputable section

namespace FurtherProofs.InstantonKnot.IsEndSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M (n + 1)} {κ : Type*} {τ : M → ℝ}
  {Φ : κ → T.End J}

/-- **The time is stopped on the ends**: the points up to the time `R` are kept, and those from the
time `R + 1` on go to the time `R`. -/
theorem exists_stop (h : IsEndSystem τ Φ) {R : ℝ} (hR : 0 < R) :
    ∃ r : M → M, ContMDiff I I ∞ r ∧ (∀ x, τ x ≤ R → r x = x) ∧ (∀ x, τ (r x) ≤ R + 1) ∧
      ∀ k t y, R + 1 ≤ t →
        r ((Φ k).map ((Φ k).sign * t, y)) = (Φ k).map ((Φ k).sign * R, y) := by
  set ρ : ℝ → ℝ := fun s => R + stepCutoff R s * (s - R)
  have hρ : ContDiff ℝ ∞ ρ := contDiff_const.add
    ((contDiff_stepCutoff R).mul (contDiff_id.sub contDiff_const))
  have hρR {s : ℝ} (hs : s ≤ R) : ρ s = s := by
    simp only [ρ, stepCutoff_eq_one hs]
    ring
  have hρ0 {s : ℝ} (hs : 0 < s) : 0 < ρ s := by
    rcases le_total s R with h1 | h1
    · rwa [hρR h1]
    · exact add_pos_of_pos_of_nonneg hR (mul_nonneg (stepCutoff_nonneg R s) (sub_nonneg.2 h1))
  have hρ1 (s : ℝ) : ρ s ≤ R + 1 := by
    rcases le_total s (R + 1) with h1 | h1
    · have h2 := stepCutoff_nonneg R s
      have h3 := stepCutoff_le_one R s
      simp only [ρ]
      nlinarith
    · simp [ρ, stepCutoff_eq_zero h1]
  -- the time is slowed down on each end
  let r (k : κ) (x : M) : M := (Φ k).map ((Φ k).sign * ρ (τ x), ((Φ k).map.symm x).2)
  have hsrc {x : M} (hx : 0 < τ x) (k : κ) :
      ((Φ k).sign * ρ (τ x), ((Φ k).map.symm x).2) ∈ (Φ k).map.source := by
    rw [(Φ k).mem_source_map, ← mul_assoc, (Φ k).sign_mul_self, one_mul]
    exact hρ0 hx
  have hpos {k : κ} {x : M} (hx : x ∈ (Φ k).map.target) : 0 < τ x :=
    (h.iUnion_target ▸ mem_iUnion_of_mem k hx : x ∈ {x | 0 < τ x})
  have hex (x : M) : ∃ y, (τ x ≤ 0 → y = x) ∧ ∀ k, x ∈ (Φ k).map.target → y = r k x := by
    rcases le_or_gt (τ x) 0 with hx | hx
    · exact ⟨x, fun _ => rfl, fun k hk => absurd (hpos hk) hx.not_gt⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (h.iUnion_target.symm ▸ hx : x ∈ ⋃ k, (Φ k).map.target)
      refine ⟨r k x, fun h1 => absurd hx h1.not_gt, fun l hl => ?_⟩
      rw [h.disjoint.eq (not_disjoint_iff.2 ⟨x, hk, hl⟩)]
  choose f hf0 hf using hex
  have hid {x : M} (hx : τ x ≤ R) : f x = x := by
    rcases le_or_gt (τ x) 0 with h0 | h0
    · exact hf0 x h0
    · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq h0
      rw [hf _ k ((Φ k).map.map_source hp)]
      simp only [r]
      rw [hρR hx, h.apply_map k p hp, ← mul_assoc, (Φ k).sign_mul_self, one_mul,
        (Φ k).map.left_inv hp]
  refine ⟨f, fun x => ?_, fun x hx => hid hx, fun x => ?_, fun k t y ht => ?_⟩
  · rcases le_or_gt (τ x) 0 with h0 | h0
    · refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [h.contMDiff.continuous.continuousAt.eventually_lt continuousAt_const
        (h0.trans_lt hR)] with y hy using hid hy.le
    · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq h0
      have hk := (Φ k).map.map_source hp
      refine ContMDiffAt.congr_of_eventuallyEq (f := r k) ?_ ?_
      · have h1 : ContMDiffAt I (𝓘(ℝ, ℝ).prod J) ∞ (fun x => ((Φ k).sign * ρ (τ x),
            ((Φ k).map.symm x).2)) ((Φ k).map p) :=
          (contMDiffAt_const.mul (hρ.contMDiff.contMDiffAt.comp _ h.contMDiff.contMDiffAt)).prodMk
            (contMDiffAt_snd.comp _ ((Φ k).isIdentification.contMDiffAt_symm hp))
        exact ((Φ k).isIdentification.contMDiffAt (hsrc h0 k)).comp_of_eq h1 rfl
      · filter_upwards [(Φ k).map.open_target.mem_nhds hk] with y hy using hf y k hy
  · rcases le_or_gt (τ x) 0 with h0 | h0
    · rw [hf0 x h0]
      linarith
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (h.iUnion_target.symm ▸ h0 : x ∈ ⋃ k, (Φ k).map.target)
      rw [hf x k hk, h.apply_map k _ (hsrc h0 k), ← mul_assoc, (Φ k).sign_mul_self, one_mul]
      exact hρ1 _
  · have h1 : (Φ k).sign * ((Φ k).sign * t) = t := by
      rw [← mul_assoc, (Φ k).sign_mul_self, one_mul]
    have h2 : ((Φ k).sign * t, y) ∈ (Φ k).map.source := by
      rw [(Φ k).mem_source_map, h1]
      linarith
    rw [hf _ k ((Φ k).map.map_source h2)]
    simp only [r]
    rw [h.apply_map k _ h2, (Φ k).map.left_inv h2, h1]
    simp only [ρ, stepCutoff_eq_zero ht, zero_mul, add_zero]

/-- **Retractions to compact parts.** -/
theorem exists_retraction (h : IsEndSystem τ Φ) {R : ℝ} (hR : 0 < R) :
    ∃ r : M → M, ContMDiff I I ∞ r ∧ (∀ x, τ x ≤ R → r x = x) ∧ ∀ x, τ (r x) ≤ R + 1 :=
  (h.exists_stop hR).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

end FurtherProofs.InstantonKnot.IsEndSystem
