/-
A shear near the rim of a disc which fixes the cylinder and flattens a graph.
-/
import Canon.Lemmas.Analysis.DirectionalShear
import Canon.Lemmas.Analysis.VerticalShear
import Canon.Lemmas.Manifold.GermExtension
import Mathlib.Analysis.Complex.Basic

/-!
# Flattening a graph near the rim of a disc

The graph of a function near the unit circle of the plane, which vanishes on the circle, is moved to
the plane near the circle by an isotopy of `ℂ × ℝ` along the vertical lines. It fixes the vertical
cylinder over the circle and moves points near the circle only.

## Main results

* `exists_rimShear`: the isotopy.
-/

open Set Metric Filter Function Topology
open scoped ContDiff

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- **Flattening a graph.** An isotopy along the vertical lines, supported near the horizontal unit
circle and resting on the vertical cylinder, carries the graph of a function which vanishes on the
circle to the horizontal plane, near the circle. -/
theorem exists_rimShear {O : Set (ℂ × ℝ)} (hO : IsOpen O) (hCO : sphere 0 1 ×ˢ {0} ⊆ O) {V : Set ℂ}
    (hV : IsOpen V) (hcV : sphere 0 1 ⊆ V) {a : ℂ → ℝ} (ha : ContDiffOn ℝ ∞ a V)
    (ha0 : ∀ z ∈ sphere (0 : ℂ) 1, a z = 0) :
    ∃ (σ : ℝ × ℂ × ℝ → ℂ × ℝ) (K : Set (ℂ × ℝ)), IsCompact K ∧ K ⊆ O ∧ ContDiff ℝ ∞ σ ∧
      (∀ t, ∀ p ∉ K, σ (t, p) = p) ∧ (∀ p, σ (0, p) = p) ∧ (∀ t p, (σ (t, p)).1 = p.1) ∧
      (∀ t p, ‖p.1‖ = 1 → σ (t, p) = p) ∧
      (∀ t, ∃ k : ℂ × ℝ → ℂ × ℝ, ContDiff ℝ ∞ k ∧ LeftInverse k (fun p => σ (t, p)) ∧
        RightInverse k fun p => σ (t, p)) ∧
      ∀ᶠ z in 𝓝ˢ (sphere (0 : ℂ) 1), σ (1, (z, a z)) = (z, 0) := by
  obtain ⟨u, w, hu, hw, hcu, h0w, huw⟩ := generalized_tube_lemma (isCompact_sphere (0 : ℂ) 1)
    (isCompact_singleton (x := (0 : ℝ))) hO hCO
  obtain ⟨s₀, hs₀, hs₀w⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hw.mem_nhds (h0w rfl))
  obtain ⟨β, hβ, hβ0, hβ0', hβ1, C, hC⟩ :=
    VerticalShear.exists_cutoff (-s₀) s₀ (δ := s₀ / 4) (by linarith)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hβs : ∀ s, β s ≠ 0 → s ∈ closedBall (0 : ℝ) s₀ := fun s hs => by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
    constructor <;> by_contra hlt
    · exact hs (hβ0 s (by linarith))
    · exact hs (hβ0' s (by linarith))
  set η : ℝ := min (s₀ / 2) (1 / (2 * (C + 1)))
  have hη : 0 < η := lt_min (by linarith) (by positivity)
  set U : Set ℂ := (V ∩ (fun z => |a z|) ⁻¹' Iio η) ∩ u
  have hU : IsOpen U := (ha.continuousOn.abs.isOpen_inter_preimage hV isOpen_Iio).inter hu
  have hcU : sphere 0 1 ⊆ U := fun z hz => ⟨⟨hcV hz, by simpa [ha0 z hz] using hη⟩, hcu hz⟩
  obtain ⟨χ, hχ, hχI, hχ1, L, hL, hLU, hχ0⟩ :=
    Manifold.exists_contDiff_eq_one_near (isCompact_sphere (0 : ℂ) 1) hU hcU
  set g : ℂ → ℝ := fun z => χ z * a z
  have hg0 : ∀ z ∉ L, g z = 0 := fun z hz => by simp only [g, hχ0 z hz, zero_mul]
  have hg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ L
    · exact hχ.contDiffAt.mul (ha.contDiffAt (hV.mem_nhds (hLU hz).1.1))
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (eventually_of_mem (hL.isClosed.isOpen_compl.mem_nhds hz) hg0)
  have hgη : ∀ z, |g z| ≤ η := fun z => by
    by_cases hz : z ∈ L
    · rw [abs_mul, abs_of_nonneg (hχI z).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχI z).2).trans (le_of_lt (hLU hz).1.2)
    · simp [hg0 z hz, hη.le]
  have hg1 : ∀ z, ‖z‖ = 1 → g z = 0 := fun z hz => by
    simp only [g]
    rw [ha0 z (mem_sphere_zero_iff_norm.2 hz), mul_zero]
  -- the displacement along the vertical lines
  let ρ : ℝ → ℂ × ℝ → ℝ := fun t p => -(Real.smoothTransition t * g p.1) * β p.2
  have hρ : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℝ => ρ q.1 q.2 :=
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (hg.comp (contDiff_fst.comp contDiff_snd))).neg.mul (hβ.comp (contDiff_snd.comp contDiff_snd))
  have hρt : ∀ t, ContDiff ℝ ∞ (ρ t) := fun t => hρ.comp (contDiff_const.prodMk contDiff_id)
  have hsm : ∀ t z, |Real.smoothTransition t * g z| ≤ η := fun t z => by
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one t)).trans (hgη z)
  have hfd : ∀ t p, fderiv ℝ (ρ t) p ((0 : ℂ), (1 : ℝ)) =
      -(Real.smoothTransition t * g p.1) * deriv β p.2 := fun t p => by
    have h1 := VerticalShear.hasDerivAt_vertical (x := p.1) (s := p.2)
      ((hρt t).differentiable (by simp) p)
    exact h1.unique ((hβ.differentiable (by simp) p.2).hasDerivAt.const_mul
      (-(Real.smoothTransition t * g p.1)))
  have hpos : ∀ t p, 0 < 1 + fderiv ℝ (ρ t) p ((0 : ℂ), (1 : ℝ)) := fun t p => by
    have h1 : |-(Real.smoothTransition t * g p.1) * deriv β p.2| ≤ η * C := by
      rw [abs_mul, abs_neg]
      exact mul_le_mul (hsm t p.1) (hC _) (abs_nonneg _) hη.le
    have h2 : η * C < 1 := by
      have h3 : η * (2 * (C + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      nlinarith
    rw [hfd]
    linarith [(abs_le.1 h1).1]
  have hbd : ∃ B : ℝ, ∀ t p, |ρ t p| ≤ B := by
    have hβc : HasCompactSupport β := HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℝ) s₀) fun s hs => hβs s hs
    obtain ⟨B, hB⟩ := hβ.continuous.bounded_above_of_compact_support hβc
    refine ⟨η * B, fun t p => ?_⟩
    rw [abs_mul, abs_neg]
    exact mul_le_mul (hsm t p.1) (hB _) (abs_nonneg _) hη.le
  obtain ⟨B, hB⟩ := hbd
  refine ⟨fun q => q.2 + ρ q.1 q.2 • ((0 : ℂ), (1 : ℝ)), L ×ˢ closedBall 0 s₀,
    hL.prod (isCompact_closedBall _ _), fun p hp => huw ⟨(hLU hp.1).2, hs₀w hp.2⟩,
    contDiff_snd.add (hρ.smul contDiff_const), fun t p hp => ?_, fun p => ?_, fun t p => ?_,
    fun t p hp => ?_, fun t => ?_, ?_⟩
  · have h0 : ρ t p = 0 := by
      by_contra hne
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
      exact hp ⟨by_contra fun h3 => h1 (by rw [hg0 _ h3, mul_zero, neg_zero]), hβs _ h2⟩
    simp only [h0, zero_smul, add_zero]
  · simp [ρ, Real.smoothTransition.zero]
  · simp
  · simp [ρ, hg1 _ hp]
  · obtain ⟨φ, hφ⟩ := DirectionalShear.exists_diffeomorph (hρt t) ((0 : ℂ), (1 : ℝ)) (hpos t)
      (hB t)
    exact ⟨φ.symm, φ.symm.contMDiff.contDiff, fun p => by simp only [← hφ, φ.symm_apply_apply],
      fun p => by simp only [← hφ, φ.apply_symm_apply]⟩
  · filter_upwards [hχ1, hU.mem_nhdsSet.2 hcU] with z h1 hzU
    have h2 : |a z| < s₀ / 2 := (show |a z| < η from hzU.1.2).trans_le (min_le_left _ _)
    have h3 : β (a z) = 1 := hβ1 _ (by linarith [(abs_lt.1 h2).1]) (by linarith [(abs_lt.1 h2).2])
    refine Prod.ext (by simp) ?_
    simp [ρ, g, h1, h3]

end FurtherProofs.KuperbergFramed
