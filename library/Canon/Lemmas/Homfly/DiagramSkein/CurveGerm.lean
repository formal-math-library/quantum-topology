/-
Band germs along framed closed curves in an open subset of space.
-/
import Canon.Lemmas.Homfly.Writhe.Basic
import Canon.Lemmas.Skein.BandGerm

/-!
# Band germs along framed closed curves

Disjoint embedded closed curves with nowhere tangent fields, in an open subset of three-space, are
the cores of band germs in this subset that leave the cores in the direction of the fields.

## Main results

* `Homfly.Writhe.IsFramed.exists_isBandGerm`: the band germs.
-/

open Set Function Skein TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Homfly.Writhe

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {c v : Fin n → ℝ → R3}

/-- Points close enough to framed closed curves in an open set, along the fields, are in the open
set. -/
private theorem IsFramed.exists_pos_mem (h : IsFramed c v) {V : Opens R3}
    (hV : ∀ i t, c i t ∈ V) : ∃ δ > (0 : ℝ), ∀ i t a, |a| ≤ δ → c i t + a • v i t ∈ V := by
  have hK : IsCompact (⋃ i, range (c i)) := isCompact_iUnion fun i =>
    (h.periodic i).compact_of_continuous one_ne_zero (h.contDiff i).continuous
  have hK' : IsCompact (⋃ i, range (v i)) := isCompact_iUnion fun i =>
    (h.periodic_field i).compact_of_continuous one_ne_zero (h.contDiff_field i).continuous
  obtain ⟨ε, hε, hεV⟩ := hK.exists_thickening_subset_open V.isOpen
    (iUnion_subset fun i => range_subset_iff.2 (hV i))
  obtain ⟨C, hC⟩ := hK'.isBounded.exists_norm_le
  have hC1 : 0 < |C| + 1 := by positivity
  refine ⟨ε / 2 / (|C| + 1), by positivity, fun i t a ha => hεV ?_⟩
  refine Metric.mem_thickening_iff.2 ⟨c i t, mem_iUnion.2 ⟨i, t, rfl⟩, ?_⟩
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have h1 : ‖v i t‖ ≤ |C| + 1 := by
    linarith [hC _ (mem_iUnion.2 ⟨i, t, rfl⟩), le_abs_self C]
  calc |a| * ‖v i t‖ ≤ ε / 2 / (|C| + 1) * (|C| + 1) :=
        mul_le_mul ha h1 (norm_nonneg _) (by positivity)
    _ = ε / 2 := div_mul_cancel₀ _ hC1.ne'
    _ < ε := half_lt_self hε

/-- Framed closed curves in an open set are the cores of band germs along their fields. -/
theorem IsFramed.exists_isBandGerm (h : IsFramed c v) {V : Opens R3} (hV : ∀ i t, c i t ∈ V) :
    ∃ (g : Fin n → ℝ × ℝ → V) (δ : ℝ), 0 < δ ∧ IsBandGerm 𝓘(ℝ, R3) g ∧
      (∀ i s, (g i (s, 0) : R3) = c i s) ∧ ∀ i s a b,
        fderiv ℝ (fun q => (g i q : R3)) (s, 0) (a, b) =
          a • deriv (c i) s + (b * δ) • v i s := by
  obtain ⟨δ, hδ, hδV⟩ := h.exists_pos_mem hV
  have hmem : ∀ i (q : ℝ × ℝ), c i q.1 + (δ * Real.sin q.2) • v i q.1 ∈ V := fun i q =>
    hδV i _ _ (by
      rw [abs_mul, abs_of_pos hδ]
      exact mul_le_of_le_one_right hδ.le (Real.abs_sin_le_one _))
  have hsm : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c i q.1 + (δ * Real.sin q.2) • v i q.1 := fun i =>
    ((h.contDiff i).comp contDiff_fst).add
      ((contDiff_const.mul (Real.contDiff_sin.comp contDiff_snd)).smul
        ((h.contDiff_field i).comp contDiff_fst))
  have hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, R3) ∞ fun q => (⟨_, hmem i q⟩ : V) := fun i =>
    (ContMDiff.subtypeVal_comp_iff V _).1 (hsm i).contMDiff
  have hd : ∀ i s a b, fderiv ℝ (fun q : ℝ × ℝ => c i q.1 + (δ * Real.sin q.2) • v i q.1) (s, 0)
      (a, b) = a • deriv (c i) s + (b * δ) • v i s := fun i s a b => by
    have h0 : ∀ {w : Fin n → ℝ → R3}, ContDiff ℝ ∞ (w i) → HasFDerivAt (fun q : ℝ × ℝ => w i q.1)
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (w i) s)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ)) (s, 0) := fun hw =>
      (hw.differentiable (by simp) s).hasDerivAt.hasFDerivAt.comp (s, (0 : ℝ)) hasFDerivAt_fst
    have h0' : HasFDerivAt (fun q : ℝ × ℝ => δ * Real.sin q.2)
        ((ContinuousLinearMap.toSpanSingleton ℝ (δ * Real.cos 0)).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, 0) :=
      HasFDerivAt.comp (g := fun t => δ * Real.sin t) (s, (0 : ℝ))
        ((Real.hasDerivAt_sin 0).const_mul δ).hasFDerivAt hasFDerivAt_snd
    rw [((h0 (h.contDiff i)).fun_add (h0'.fun_smul (h0 (h.contDiff_field i)))).fderiv]
    simp
  refine ⟨fun i q => ⟨_, hmem i q⟩, δ, hδ, ⟨hg, fun i s t => Subtype.ext ?_, fun i s => ?_,
    fun i j s s' e => ?_, fun _ _ => BoundarylessManifold.isInteriorPoint⟩, fun i s => by simp, hd⟩
  · simp only [h.periodic i s, h.periodic_field i s]
  · have h2 : Injective (fderiv ℝ (fun q : ℝ × ℝ => c i q.1 + (δ * Real.sin q.2) • v i q.1)
        (s, 0)) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨a, b⟩ hab
      have h3 := LinearIndependent.pair_iff.1 (h.indep i s) a (b * δ) ((hd i s a b).symm.trans hab)
      exact Prod.ext h3.1 ((mul_eq_zero.1 h3.2).resolve_right hδ.ne')
    rw [← mfderiv_eq_fderiv] at h2
    have h4 := mfderiv_comp (s, (0 : ℝ)) (I'' := 𝓘(ℝ, R3)) (g := (Subtype.val : V → R3))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      ((hg i).mdifferentiableAt (by simp))
    refine Injective.of_comp (f := mfderiv 𝓘(ℝ, R3) 𝓘(ℝ, R3) (Subtype.val : V → R3) _) ?_
    rw [← ContinuousLinearMap.coe_comp, ← h4]
    exact h2
  · have e' : c i s = c j s' := by simpa using congrArg Subtype.val e
    obtain ⟨hij, k, hk⟩ := h.inj i j s s' e'
    exact ⟨hij, -k, by push_cast; linarith⟩

end Homfly.Writhe
