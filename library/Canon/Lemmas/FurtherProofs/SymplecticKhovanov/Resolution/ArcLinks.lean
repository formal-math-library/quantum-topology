/-
Links of bundles of spheres over small arcs.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.ArcTangents

/-!
# Links of bundles of spheres over small arcs

## Main results

* `SymplecticKhovanov.eventually_linkedAlong_arcFamily`: a family of small arcs that are horizontal
  at their ends links its bundles of spheres, and the gradings at the poles stay nearly the same.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Filter Function Matrix Metric Module Polynomial
open FurtherProofs.SeidelSmith SeidelSmith Set Topology
open scoped ComplexConjugate ComplexOrder ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SymplecticKhovanov

variable {n : ℕ} {c : Fin (2 * n) → ℂ} {k : Fin (2 * n)}

/-- The points of the bundles over arcs lie in the fibres. -/
theorem IsArcFamily.strandChart_mem_fibre {p r : ℝ → ℂ} {Γ : ℝ → Set ℂ} {a e q : ℝ × ℝ → ℂ}
    (h : IsArcFamily p r Γ a e q) (hn : 1 ≤ n) (hc : Injective c) (hk : c k = 0) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {c' : Fin (2 * (n + 1)) → ℂ} (hc' : ∏ l, (X - C (c' l)) =
      (X ^ 3 + C (p s) * X - C (r s)) * ∏ l ∈ Finset.univ.erase k, (X - C (c l)))
    {z : Slice n × EuclideanSpace ℝ (Fin 3)} (hz : z ∈ fibre n c ×ˢ sphere 0 1) :
    strandChart c k (z.1, arcSphere (strandProjection c k) a e q s z) ∈ fibre (n + 1) c' := by
  obtain ⟨htr, hdet⟩ := strandProjection_spec hn hc hk hz.1
  have hv := mem_sphere_zero_iff_norm.1 hz.2
  have hu := (splitEntry_spec htr hdet hv).2
  obtain ⟨h1, h2⟩ := trace_mul_crossMatrix (N := splitPauli (strandProjection c k z.1) z.2)
    (a := a (s, splitEntry (strandProjection c k z.1) z.2))
    (e := e (s, splitEntry (strandProjection c k z.1) z.2))
    (q := q (s, splitEntry (strandProjection c k z.1) z.2)) htr hdet
  refine SymplecticKhovanov.strandChart_mem_fibre hn hc hk hz.1 (p := p s) (q := r s) ?_ ?_ hc'
  · rw [arcSphere, h1, h2, h.corner_eq s hs _ hu, neg_sq]
  · rw [arcSphere, det_crossMatrix htr hdet hv, h.corner_eq s hs _ hu, h.block_eq s hs _ hu]
    ring

variable (hn : 1 ≤ n) (hc : Injective c) (hk : c k = 0)
include hn hc hk

/-- **Links of bundles of spheres over small arcs.** -/
theorem eventually_linkedAlong_arcFamily {A : Set (Slice n)} {a₀ : Slice n → ℝ}
    (hA : IsExactPath (2 * n) (fun _ => fibre n c) A fun _ => id)
    (ha : IsGrading (fibreVolume n) A a₀) {e e' : ℝ → ℂ} (he : ContinuousOn e (Icc 0 1))
    (he' : ContinuousOn e' (Icc 0 1))
    {c' : ℝ × ℝ → Fin (2 * (n + 1)) → ℂ} (hc' : ContDiff ℝ ∞ c') (hcc : ∀ s (η : ℝ),
      ∏ l, (X - C (c' (s, η) l)) = (X ^ 3 + C (η ^ 2 * e s) * X - C (η ^ 3 * e' s)) *
        ∏ l ∈ Finset.univ.erase k, (X - C (c l)))
    {α : ℝ} (hα : Circle.exp (2 * Real.pi * α) = productPhase n) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 1 / 6) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ {x y : UnorderedConfigurationSpace (Fin (2 * (n + 1))) ℂ} {p : Path x y},
      HasTrace (fun s => c' (s, η)) p → ∀ {Γ : ℝ → Set ℂ} {a d q : ℝ × ℝ → ℂ},
      IsArcFamily (fun s => η ^ 2 * e s) (fun s => η ^ 3 * e' s) Γ a d q →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ Γ s, ‖w‖ ≤ 2 * η) → ∀ {b},
      IsGrading (fibreVolume (n + 1)) (arcBundle c k (η ^ 2 * e 0) (η ^ 3 * e' 0) (Γ 0) A) b →
      ∃ b', LinkedAlong p (arcBundle c k (η ^ 2 * e 0) (η ^ 3 * e' 0) (Γ 0) A) b
          (arcBundle c k (η ^ 2 * e 1) (η ^ 3 * e' 1) (Γ 1) A) b' ∧
        ∀ Q ∈ A, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
          |b (arcPole c k (η ^ 2 * e 0) (-a (0, σ)) Q) - (a₀ Q + α)| ≤ δ →
          |b' (arcPole c k (η ^ 2 * e 1) (-a (1, σ)) Q) - (a₀ Q + α)| ≤ 3 * δ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hAc : A ⊆ fibre n c := hA.mapsTo 0 h0
  obtain ⟨R, hR⟩ := hA.isCompact.isBounded.exists_norm_le
  have hg : IsMetricFamily fun x : ℝ × (Slice n × Matrix (Fin 2) (Fin 2) ℂ) =>
      splitMetric 1 (strandProjection c k x.2.1) := by
    have h := isMetricFamily_entryMetric (V := Slice n) (κ := fun _ => 1) contDiff_const
      (fun _ => one_pos) (((contDiff_strandProjection (c := c) (k := k)).of_le
        le_top).restrict_scalars ℝ |>.comp contDiff_snd)
    exact h
  obtain ⟨δ₁, hδ₁, hchart, hΦ⟩ := (isCoreChart_strandChart hn hc hk).exists_isPotentialFamily hn
    contDiff_const hc'.continuous (fun s _ => by
      rw [hcc, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), hk]
      simp only [Complex.ofReal_zero, C_0, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul, add_zero]
      ring) hg R
  obtain ⟨δ₂, hδ₂, hph⟩ := exists_phase_arcPole hn hc hk hA.isCompact hAc hδ
  obtain ⟨M, hM, hMm⟩ := exists_norm_arcMatrices_le
    (hA.isCompact.image (contDiff_strandProjection (c := c) (k := k)).continuous)
  obtain ⟨E, hE⟩ := isCompact_Icc.exists_bound_of_continuousOn he
  obtain ⟨E', hE'⟩ := isCompact_Icc.exists_bound_of_continuousOn he'
  have hlim : Tendsto (fun η : ℝ => M * (2 * η + ((2 * η) ^ 2 + η ^ 2 * E) +
      √((2 * η) ^ 3 + η ^ 2 * E * (2 * η) + η ^ 3 * E'))) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [hΦ, hlim.eventually_lt_const (lt_min hδ₁ hδ₂), self_mem_nhdsWithin]
    with η ⟨Φ, hΦ, N, hN0, hN⟩ hη' hη x y p hp Γ a d q h hΓ b hb
  have hη : 0 < η := hη
  -- the matrices are small
  have hsmall : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ A ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ‖arcSphere (strandProjection c k) a d q s z‖ < min δ₁ δ₂ := fun s hs z hz => by
    obtain ⟨htr, hdet⟩ := strandProjection_spec hn hc hk (hAc hz.1)
    have hv := mem_sphere_zero_iff_norm.1 hz.2
    have h2 := hMm _ (mem_image_of_mem _ hz.1) htr (h.arcSphere_mem hs htr hdet hv)
    have hx := hΓ s hs _ ((h.image_eq s hs).subset
      (mem_image_of_mem _ (splitEntry_spec htr hdet hv).2))
    generalize -a (s, splitEntry (strandProjection c k z.1) z.2) = x at h2 hx
    refine (h2.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hx ?_)
      (Real.sqrt_le_sqrt ?_)) hM.le)).trans_lt hη'
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_pow]
        gcongr
      · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hη.le]
        gcongr
        exact hE s hs
    · refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [norm_pow]
        gcongr
      · rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hη.le]
        have := hE s hs
        have := (norm_nonneg _).trans this
        gcongr
      · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hη.le]
        gcongr
        exact hE' s hs
  -- the path
  obtain ⟨f, hf, hff⟩ := exists_isPotentialPath_arcSphere (V := Slice n) (E := Slice (n + 1)) hA
    contDiff_strandProjection (fun Q hQ => strandProjection_spec hn hc hk hQ) h.contDiff_entry
    h.contDiff_corner h.contDiff_block (fun s _ u _ => h.block_ne_zero _) h.exists_height
    contDiff_strandChart (T := coreTube (fun _ => c) R δ₁ 0) (hchart.injOn 0 h0)
    (hchart.injective_fderiv 0 h0) (Φ := Φ) (F := fun s => fibre (n + 1) (c' (s, η)))
    ⟨N, fun s hs z hz hzF w => hN s hs z hz hzF w⟩ fun s hs z hz =>
      ⟨⟨hAc hz.1, hR _ hz.1, (hsmall s hs z hz).trans_le (min_le_left _ _)⟩,
        h.strandChart_mem_fibre hn hc hk hs (hcc s η) ⟨hAc hz.1, hz.2⟩⟩
  have hS : ∀ s ∈ Icc (0 : ℝ) 1,
      (fun z => strandChart c k (z.1, arcSphere (strandProjection c k) a d q s z)) ''
        A ×ˢ sphere 0 1 = arcBundle c k (η ^ 2 * e s) (η ^ 3 * e' s) (Γ s) A := fun s hs =>
    h.image_arcSphere hs (fun Q hQ => strandProjection_spec hn hc hk (hAc hQ)) (strandChart c k)
  have hS' : ∀ s ∈ Icc (0 : ℝ) 1, f s '' arcBundle c k (η ^ 2 * e 0) (η ^ 3 * e' 0) (Γ 0) A =
      arcBundle c k (η ^ 2 * e s) (η ^ 3 * e' s) (Γ s) A := fun s hs => by
    rw [← hS 0 h0, ← hS s hs, image_image]
    exact image_congr fun z hz => hff s z hz
  rw [hS 0 h0] at hf
  obtain ⟨Θ, b', hΘ, hΘ0, hb', hL⟩ := hf.exists_linkedAlong (by omega)
    (hc'.comp (contDiff_id.prodMk contDiff_const)) hp hΦ hb
  rw [hS' 1 h1] at hL
  refine ⟨b', hL, fun Q hQ σ hσ hσb => ?_⟩
  obtain ⟨htr, hdet⟩ := strandProjection_spec hn hc hk (hAc hQ)
  have hv : (Q, poleVector σ (strandProjection c k Q)) ∈
      A ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨hQ, mem_sphere_zero_iff_norm.2 (norm_poleVector htr hdet hσ)⟩
  have hpole : ∀ s ∈ Icc (0 : ℝ) 1, f s (arcPole c k (η ^ 2 * e 0) (-a (0, σ)) Q) =
      arcPole c k (η ^ 2 * e s) (-a (s, σ)) Q := fun s hs => by
    have h2 := hff s _ hv
    rw [h.arcSphere_pole hn hc hk h0 hσ (hAc hQ), h.arcSphere_pole hn hc hk hs hσ (hAc hQ)] at h2
    exact h2
  have hmem : arcPole c k (η ^ 2 * e 0) (-a (0, σ)) Q ∈
      arcBundle c k (η ^ 2 * e 0) (η ^ 3 * e' 0) (Γ 0) A := by
    rw [← hS 0 h0]
    refine ⟨_, hv, ?_⟩
    beta_reduce
    rw [h.arcSphere_pole hn hc hk h0 hσ (hAc hQ)]
    rfl
  rw [← hpole 1 h1, hb' _ hmem]
  refine hΘ.abs_sub_le_of_curve (y := fun _ => arcPole c k (η ^ 2 * e 0) (-a (0, σ)) Q)
    (g := fun _ => a₀ Q + α) continuousOn_const (fun s hs => hmem) continuousOn_const hδ' ?_
    (w := 1) fun s hs => ?_
  · rw [hΘ0 _ hmem]
    exact hσb
  · obtain ⟨B, -⟩ := hΘ.hasSquaredPhase _ hmem s hs
    have h2 := hsmall s hs _ hv
    rw [h.arcSphere_pole hn hc hk hs hσ (hAc hQ)] at h2
    obtain ⟨τ, hτ, h3⟩ := hph h s hs σ hσ Q hQ (h2.trans_le (min_le_right _ _)) (hp ⟨s, hs⟩).1
      (hS' s hs) (hf.mapsTo s hs).image_subset (hpole s hs)
      ((finrank_eq_card_basis B).trans (Fintype.card_fin _)) (ha.2 Q hQ)
    have h4 : 1 * Circle.exp (2 * Real.pi * (a₀ Q + α)) =
        productPhase n * Circle.exp (2 * Real.pi * a₀ Q) := by
      rw [one_mul, mul_add, Circle.exp_add, hα, mul_comm]
    refine ⟨τ, hτ, ?_⟩
    rw [h4]
    exact h3

end SymplecticKhovanov
