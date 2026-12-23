/-
Self-dual two-forms of length one on the ends of a four-manifold from one-forms on the slices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.EndFunctions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SliceForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SlicePath
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.CylinderSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndField

/-!
# Self-dual two-forms of length one on the ends exist

One-forms of length one on the slices of the ends of a four-manifold belong to a self-dual two-form
on it, of length one on the ends.

## Main results

* `FurtherProofs.InstantonKnot.isBounded_fieldForm`: the self-dual two-form on the cylinder over a
  closed slice.
* `FurtherProofs.InstantonKnot.IsEndSystem.exists_isEndField`: the one on the manifold.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold
open Real (smoothTransition)
open FurtherProofs.InstantonKnot.MetricBundle (trivial)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

/-- **One-forms on a closed slice** belong to bounded self-dual two-forms on the cylinder. -/
theorem isBounded_fieldForm {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] [CompactSpace N] {S : MetricFrame J N 3}
    {v : N → PiLp 2 fun _ : Fin 3 => ℝ} (hv : (trivial S ℝ).forms.IsSmooth v) :
    (trivial S.cylinder ℝ).values.IsBounded fun p => fieldForm (v p.2) := by
  refine (MetricBundle.isBounded_of_forall_eq (R := 0)
    (fun c => (S.isIdentification_translate c).trivial.values) ?_ fun _ _ _ _ => rfl).1
  rw [← MetricBundle.cylinder_trivial, MetricBundle.cylinder_values]
  exact (trivial S ℝ).isParallel_headForm.isSmooth hv.comp_snd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {T : MetricFrame I M 4} {κ : Type*} {τ : M → ℝ}
  {Φ : κ → T.End J} {v : ∀ k, (Φ k).Slice → PiLp 2 fun _ : Fin 3 => ℝ}

/-- **One-forms of length one on the slices** belong to a self-dual two-form on the manifold. -/
theorem IsEndSystem.exists_isEndField [Finite κ] (h : IsEndSystem τ Φ)
    (hv : ∀ k, (trivial (Φ k).frame ℝ).forms.IsSmooth (v k)) (hv1 : ∀ k y, ‖v k y‖ = 1) :
    ∃ w σ, IsEndField Φ v w σ := by
  obtain ⟨u, hu⟩ := h.exists_map_eq_apply fun k p => fieldForm (v k p.2)
  set θ : M → ℝ := fun x => Real.pi / 2 * smoothTransition (τ x - 1)
  have hθ : ContMDiff I 𝓘(ℝ) ∞ θ := contMDiff_const.mul
    (smoothTransition.contDiff.contMDiff.comp (h.contMDiff.sub contMDiff_const))
  have hθ0 {x : M} (hx : τ x ≤ 1) : θ x = 0 := by
    simp [θ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hx)]
  have hθ1 {x : M} (hx : 2 ≤ τ x) : θ x = Real.pi / 2 := by
    simp [θ, Real.smoothTransition.one_of_one_le (show 1 ≤ τ x - 1 by linarith)]
  have hc : HasCompactSupport fun x => Real.cos (θ x) :=
    HasCompactSupport.intro (h.isCompact_le 2) fun x hx => by
      rw [hθ1 (not_le.1 hx).le, Real.cos_pi_div_two]
  have hub (k : κ) := isBounded_fieldForm (hv k)
  have huk {k : κ} {p : ℝ × (Φ k).Slice} (hp : p ∈ (Φ k).map.source) :
      u ∘ (Φ k).map =ᶠ[𝓝 p] fun q => fieldForm (v k q.2) := by
    filter_upwards [(Φ k).map.open_source.mem_nhds hp] with q hq using hu k q hq
  have hw : (trivial T ℝ).values.IsSmooth fun x => Real.sin (θ x) • u x := by
    refine MetricBundle.isSmooth_iff.2 fun x => ?_
    rcases lt_or_ge (τ x) 1 with hx | hx
    · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.preimage h.contMDiff.continuous).mem_nhds hx] with y hy
      rw [hθ0 (le_of_lt hy), Real.sin_zero, zero_smul, Pi.zero_apply]
    · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (zero_lt_one.trans_le hx)
      refine .smul (Real.contDiff_sin.contMDiff.comp hθ).contMDiffAt ?_
      exact ((Φ k).isIdentification.trivial.values.isSmoothAt_comp_iff hp).1
        (((hub k).isSmooth.isSmoothAt p).congr_of_eventuallyEq (huk hp))
  have h0 (x : M) : Real.sin (θ x) = 0 ∨ ‖u x‖ = 1 ∧ u x 0 = 0 := by
    rcases le_or_gt (τ x) 0 with hx | hx
    · exact .inl (by rw [hθ0 (hx.trans zero_le_one), Real.sin_zero])
    · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq hx
      rw [hu k p hp]
      exact .inr ⟨(norm_headForm (v k p.2)).trans (hv1 k p.2), rfl⟩
  have hw1 (x : M) : ‖Real.sin (θ x) • u x‖ ^ 2 + Real.cos (θ x) ^ 2 = 1 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Real.sin_sq_add_cos_sq (θ x)]
    rcases h0 x with h1 | h1 <;> simp [h1]
  have hfar {k : κ} {p : ℝ × (Φ k).Slice} (hp : 2 < (Φ k).sign * p.1) :
      (fun x => Real.sin (θ x) • u x) ∘ (Φ k).map =ᶠ[𝓝 p] fun q => fieldForm (v k q.2) := by
    have h1 : p ∈ (Φ k).map.source := ((Φ k).mem_source_map p).2 (zero_lt_two.trans hp)
    have h2 : Continuous fun q : ℝ × (Φ k).Slice => (Φ k).sign * q.1 := by fun_prop
    filter_upwards [(Φ k).map.open_source.mem_nhds h1, (isOpen_Ioi.preimage h2).mem_nhds hp]
      with q hq hq'
    have h3 := hθ1 ((le_of_lt hq').trans_eq (h.apply_map k q hq).symm)
    rw [Function.comp_apply, h3, Real.sin_pi_div_two, one_smul, hu k q hq]
  choose C hC using fun k => (hub k).exists_bound
  obtain ⟨C', hC'⟩ := (finite_range C).bddAbove
  obtain ⟨D, hD⟩ := (h.isCompact_le 2).exists_bound_of_continuousOn
    (MetricBundle.isSmooth_gradient hw).continuous_norm.continuousOn
  refine ⟨fun x => Real.sin (θ x) • u x, fun x => Real.cos (θ x),
    ⟨hw, max 1 (max C' D), fun x => ⟨?_, ?_⟩⟩,
    MetricBundle.isBoundedCutoff_of_hasCompactSupport T (Real.contDiff_cos.contMDiff.comp hθ) hc,
    hc, fun x => ?_, hw1, 2, fun k p hp => (hfar hp).self_of_nhds⟩
  · refine le_trans ((sq_le_one_iff₀ (norm_nonneg _)).1 ?_) (le_max_left _ _)
    linarith [hw1 x, sq_nonneg (Real.cos (θ x))]
  · refine le_trans ?_ (le_max_right _ _)
    rcases le_or_gt (τ x) 2 with hx | hx
    · exact ((norm_norm _).symm.trans_le (hD x hx)).trans (le_max_right _ _)
    · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (zero_lt_two.trans hx)
      rw [h.apply_map k p hp] at hx
      rw [← (Φ k).isIdentification.trivial.values.gradient_comp hp (hw.isDiffAt _),
        MetricBundle.gradient_congr (hfar hx)]
      exact ((hC k p).2.trans (hC' (mem_range_self k))).trans (le_max_left _ _)
  · rcases h0 x with h1 | h1 <;> simp [h1]

end FurtherProofs.InstantonKnot
