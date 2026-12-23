/-
The cut-off on an end.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LateTime

/-!
# The cut-off on an end

* `FurtherProofs.InstantonKnot.IsEndSystem.neckLeft_lateTimeOn`: the cut-off on an end whose time
  is given up to a constant.
-/

open scoped ContDiff
open FurtherProofs.PropertyP (lateTime_of_ge neckLeft neckLeft_eq_one)

namespace FurtherProofs.InstantonKnot

section Late

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M (n + 1)} {κ : Type*} {τ : M → ℝ}
  {Φ : κ → T.End J}

/-- The cut-off on an end whose time is `s` up to a constant. -/
theorem IsEndSystem.neckLeft_lateTimeOn (h : IsEndSystem τ Φ) {k : κ} {s : M → ℝ}
    (hs : ∀ p ∈ (Φ k).map.source, s ((Φ k).map p) = (Φ k).sign * p.1 + 1)
    (hs' : ∀ x, 4 < s x → x ∈ (Φ k).map.target) {r : ℝ} (hr : 0 < r) (x : M) :
    neckLeft (lateTimeOn τ Φ {k} x / r - 1) = neckLeft ((s x - 4) / r - 1) := by
  have h0 {t : ℝ} (ht : t ≤ 0) : neckLeft (t / r - 1) = 1 :=
    neckLeft_eq_one (by linarith [div_nonpos_of_nonpos_of_nonneg ht hr.le])
  rcases le_or_gt (s x) 4 with h1 | h1
  · rw [h0 (sub_nonpos.2 h1), h0]
    by_contra! h2
    obtain ⟨_, rfl, p, hp, rfl⟩ := h.lateTimeOn_pos_iff.1 h2
    rw [hs p (((Φ _).mem_source_map p).2 (by linarith))] at h1
    linarith
  · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (Φ k).map.source, (Φ k).map p = x :=
      ⟨_, (Φ k).map.map_target (hs' x h1), (Φ k).map.right_inv (hs' x h1)⟩
    rw [hs p hp] at h1 ⊢
    rw [h.lateTimeOn_map (S := {k}) rfl hp, lateTime_of_ge (by linarith)]
    ring_nf

end Late

end FurtherProofs.InstantonKnot
