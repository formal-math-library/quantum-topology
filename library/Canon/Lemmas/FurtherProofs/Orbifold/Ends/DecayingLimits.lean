/-
Connections over four-orbifolds which tend exponentially to critical connections on the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.DecayingSections
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FarGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Dimension
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Ends

/-!
# Connections which tend exponentially to their limits

If a connection over a four-orbifold with cylindrical ends differs from critical connections of the
slices by forms which decay exponentially, then these are its limits.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.mem_near_of_exp`
-/

open MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ}

/-- **Connections which tend exponentially to critical connections** have these limits.  It suffices
that they do so on a dense set. -/
theorem QuaternionBundle.Ends.mem_near_of_exp (W : F.Ends N ε) {a : M → FormSpace}
    (ha : F.IsConnection a) {B : ∀ k, {B // (N k).term.IsCritical B}} {D : Set M} (hD : Dense D)
    {δ C R : ℝ} (hδ : 0 < δ) (h : ∀ k (p : ℝ × (N k).Slice), R < ε k * p.1 →
      (W.endAt k).map p ∈ D → ‖a ((W.endAt k).map p) - liftForm ((B k).1 p.2)‖ ≤
        C * Real.exp (-δ * (ε k * p.1))) : F.theory.IsField a ∧ a ∈ W.near B := by
  obtain ⟨A₁, hA₁, h1⟩ := exists_isConnection_eq (Φ := W.toEnd) W.isEndSystem
    (b := fun k => (B k).1) fun k => (B k).2.1
  have hz : F.forms.IsSmooth (a - A₁) := ha.1.sub hA₁.1
  have ht := W.isEndSystem.contMDiff.continuous
  have hc : Continuous fun x => Real.exp (-δ * W.time x) :=
    Real.continuous_exp.comp (continuous_const.mul ht)
  have h2 (x : M) : W.time x ≤ max R 1 ∨ ‖(a - A₁) x‖ ≤ C * Real.exp (-δ * W.time x) := by
    refine ((isClosed_le ht continuous_const).union (isClosed_le hz.continuous_norm
      (continuous_const.mul hc))).closure_subset_iff.2 (fun x hx => ?_) (hD x)
    rcases le_or_gt (W.time x) (max R 1) with h2 | h2
    · exact .inl h2
    · obtain ⟨hR, h1'⟩ := max_lt_iff.1 h2
      obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (one_pos.trans h1')
      have e : W.time ((W.endAt k).map p) = ε k * p.1 := W.isEndSystem.apply_map k p hp
      have h3 := h k p (e ▸ hR) hx
      rw [← h1 k p.1 p.2 (e ▸ h1'), ← e] at h3
      exact .inr h3
  obtain ⟨D, hD⟩ := exists_orderSize_le_exp (W := W) hz (m := 0) (δ := fun _ => δ) hδ
    (fun _ => le_rfl) fun k => ⟨C.toNNReal, max R 1 + 1, fun p hp => by
      have h3 := (lt_add_one (max R 1)).trans_le hp
      have e : W.time ((W.endAt k).map p) = ε k * p.1 := W.isEndSystem.apply_map k p
        (((W.endAt k).mem_source_map p).2 ((one_pos.trans_le (le_max_right R 1)).trans h3))
      have h4 := (h2 ((W.endAt k).map p)).resolve_left (not_le.2 (e.symm ▸ h3))
      rw [e] at h4
      refine (ofReal_norm _).symm.trans_le ((ENNReal.ofReal_le_ofReal h4).trans ?_)
      rw [ENNReal.ofReal_mul' (Real.exp_pos _).le]
      rfl⟩
  have h3 (x : M) : ‖(a - A₁) x‖ ≤ D * Real.exp (-δ * W.time x) := by
    have h3 : ‖(a - A₁) x‖ₑ ≤ _ := hD x
    rwa [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul D.coe_nonneg,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have h4 : MemLp (fun x => a x - A₁ x) 2 T.volume := by
    have h4 := (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
      ((W.isEndSystem.integrable_exp (mul_pos two_pos hδ)).congr (.of_forall fun x => ?_))
    · exact (h4.const_mul (D : ℝ)).mono' hz.stronglyMeasurable.aestronglyMeasurable (.of_forall h3)
    simp only [sq, ← Real.exp_add]
    ring_nf
  obtain ⟨K, hK⟩ : ∃ K, ∀ x, ‖a x - A₁ x‖ ≤ K := by
    obtain ⟨K, hK⟩ := (W.isEndSystem.isCompact_le 0).exists_bound_of_continuousOn
      hz.continuous_norm.continuousOn
    refine ⟨max K D, fun x => ?_⟩
    rcases le_or_gt (W.time x) 0 with h0 | h0
    · exact ((norm_norm _).symm.trans_le (hK x h0)).trans (le_max_left _ _)
    · exact ((h3 x).trans (mul_le_of_le_one_right D.coe_nonneg (Real.exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hδ.le) h0.le)))).trans (le_max_right _ _)
  have h5 (k : κ) : (W.toEnd k).IsConstantAfter A₁ ⟦B k⟧ 1 := ⟨B k, rfl, fun t y => h1 k t y⟩
  obtain ⟨L, hL⟩ := W.exists_norm_le hA₁ h5
  exact ⟨⟨ha, K + L, fun x => (norm_le_norm_sub_add _ _).trans (add_le_add (hK x) (hL x))⟩,
    A₁, 1, hA₁, ⟨h4, K, hK⟩, h1⟩

end FurtherProofs.Orbifold
