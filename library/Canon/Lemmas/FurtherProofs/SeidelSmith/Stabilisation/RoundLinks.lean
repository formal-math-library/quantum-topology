import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.BundleTangents
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.RoundStage
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.SphereCurves
import Canon.Lemmas.FurtherProofs.SeidelSmith.Volume.RoundPhase

/-!
# Links to spheres that are round for other metrics

The bundles of small round spheres are linked to those of the spheres that are round for the metrics
in which the kernel and the image of a projection are orthogonal.  The grading hardly changes.

## Main results

* `SeidelSmith.isBundleAt_roundSphere`: the tangent spaces of the bundles.
* `SeidelSmith.eventually_linkedAlong_splitSphere`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Filter Function Matrix Metric Polynomial
open FurtherProofs.SeidelSmith Set SymplecticKhovanov Topology
open scoped ComplexOrder ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SeidelSmith

variable {n : ℕ} {c : Fin (2 * n) → ℂ}

/-- **The tangent spaces** of the bundles of round spheres. -/
theorem isBundleAt_roundSphere {d κ : ℂ} {P : ℝ × Slice n → Matrix (Fin 2) (Fin 2) ℂ}
    (hP : ContDiff ℝ ∞ P) {η s : ℝ} (hη : η ≠ 0) {A : Set (Slice n)} {S : Set (Slice (n + 1))}
    (hS : ∀ z ∈ A ×ˢ sphere 0 1, linearChart (place c) d κ s (z.1, roundSphere P η (s, z)) ∈ S)
    {c' : Fin (2 * (n + 1)) → ℂ} (hc' : Injective c') (hS' : S ⊆ fibre (n + 1) c')
    {z : Slice n × EuclideanSpace ℝ (Fin 3)} (hz : z ∈ A ×ˢ sphere 0 1)
    (hd : Module.finrank ℝ (tangent S (linearChart (place c) d κ s
      (z.1, roundSphere P η (s, z)))) = 2 * (n + 1)) :
    IsBundleAt (linearChart (place c) d κ s) A S {m | (roundMetric P (s, z.1) * m).IsHermitian ∧
      m.trace = 0 ∧ (roundSphere P η (s, z) * m).trace = 0} (z.1, roundSphere P η (s, z)) := by
  have h0 : Differentiable ℂ (linearChart (n := n) (place c) d κ s) :=
    (contDiff_linearChart.comp (contDiff_prodMk_right (place c, d, κ, (s : ℂ)))).differentiable
      (by simp)
  refine ⟨hS z hz, ⟨c', hc', hS'⟩, hd, fun v hv => ?_, fun m ⟨h1, h2, h3⟩ => ?_⟩
  · refine exists_fderiv_mem_tangent (M := fun Q => roundSphere P η (s, (Q, z.2)))
      (h0 _) ?_ (fun Q hQ => hS (Q, z.2) ⟨hQ, hz.2⟩) hv
    have h4 := (isSpherePath_metricPauli (contDiff_roundMetric hP) posDef_roundMetric hη
      fun _ => A).2.contDiff.comp (f := fun Q : Slice n => (s, (Q, z.2))) (by fun_prop)
    exact h4.differentiable (by simp) z.1
  · obtain ⟨γ, h4, h5, h6⟩ := exists_curve_metricPauli (M := η⁻¹ • m) (posDef_roundMetric (P := P)
      (s, z.1)) (mem_sphere_zero_iff_norm.1 hz.2) (by
        rw [Matrix.mul_smul]
        exact h1.smul (IsSelfAdjoint.all _)) (by rw [Matrix.trace_smul, h2, smul_zero]) (by
        rw [roundSphere, Matrix.smul_mul, Matrix.trace_smul, smul_eq_zero] at h3
        rw [Matrix.mul_smul, Matrix.trace_smul, h3.resolve_left hη, smul_zero])
    have h7 := h6.const_smul η
    rw [smul_inv_smul₀ hη] at h7
    have h8 := fderiv_mem_tangent_of_hasDerivAt (K := S) (Q := z.1) (h0 _) h7 fun t =>
      hS (z.1, γ t) ⟨hz.1, mem_sphere_zero_iff_norm.2 (h5 t)⟩
    rwa [Pi.smul_apply, h4] at h8

/-- **The squared phases** of the small bundles are nearly those of the base, multiplied by a
constant. -/
theorem eventually_phase_roundSphere (hn : 1 ≤ n) (hc : Injective c) (h0 : ∀ k, c k ≠ 0)
    (k₀ : Fin (2 * n)) {A : Set (Slice n)} (hA : IsCompact A) (hA' : A ⊆ fibre n c)
    {P : ℝ × Slice n → Matrix (Fin 2) (Fin 2) ℂ} (hP : ContDiff ℝ ∞ P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ {S : Set (Slice (n + 1))}
      {c' : Fin (2 * (n + 1)) → ℂ}, (∀ z ∈ A ×ˢ sphere 0 1, linearChart (place c) (c k₀)
        (rootWeight c k₀) s (z.1, roundSphere P η (s, z)) ∈ S) → Injective c' →
      S ⊆ fibre (n + 1) c' → ∀ z ∈ A ×ˢ sphere 0 1, ∀ {u t : Circle} {y : Slice (n + 1)},
        HasSquaredPhase (fibreVolume n z.1) (tangent A z.1) u → y = linearChart (place c) (c k₀)
          (rootWeight c k₀) s (z.1, roundSphere P η (s, z)) →
        HasSquaredPhase (fibreVolume (n + 1) y) (tangent S y) t → ∃ τ : ℝ, |τ| ≤ ε ∧
          t = productPhase n * u * Circle.exp (2 * Real.pi * τ) := by
  have hK : IsCompact ((fun z : ℝ × Slice n => ((c, (z.1 : ℂ)), z.2,
      (0 : Matrix (Fin 2) (Fin 2) ℂ))) '' Icc 0 1 ×ˢ A) :=
    (isCompact_Icc.prod hA).image (by fun_prop)
  obtain ⟨r, hr, hV⟩ := (hasBasis_nhdsSet_thickening hK).eventually_iff.1
    (eventually_nhdsSet_iff_forall.2 (by
      rintro _ ⟨z, hz, rfl⟩
      exact eventually_phase_linearChart hn hc h0 k₀ z.1 (hA' hz.2) hε))
  filter_upwards [eventually_norm_roundSphere_lt hP hA hr, self_mem_nhdsWithin] with η hm hη s hs S
    c' hS hc' hS' z hz u t y hu hy ht
  have hη' : η ≠ 0 := ne_of_gt hη
  have h1 := ht
  obtain ⟨B, -⟩ := h1
  have h2 := (Module.finrank_eq_card_basis B).trans (Fintype.card_fin _)
  have h3 := posDef_roundMetric (P := P) (s, z.1)
  obtain ⟨τ, hτ, h4⟩ := hV (x := ((c, (s : ℂ)), z.1, roundSphere P η (s, z)))
    (mem_thickening_iff.2 ⟨_, mem_image_of_mem _ (⟨hs, hz.1⟩ : (s, z.1) ∈ Icc 0 1 ×ˢ A), by
      simpa [Prod.dist_eq, hr] using hm s hs z hz⟩) hc hA' hz.1 h3 (by
    rw [roundSphere, Matrix.mul_smul]
    exact (isHermitian_mul_metricPauli h3 z.2).smul (IsSelfAdjoint.all η)) (by
    rw [roundSphere, Matrix.trace_smul, trace_metricPauli h3, smul_zero]) (fun h => by
    rw [roundSphere, smul_eq_zero, or_iff_right hη'] at h
    have h5 := det_metricPauli h3 z.2
    rw [h, mem_sphere_zero_iff_norm.1 hz.2] at h5
    simp at h5) (isBundleAt_roundSphere hP hη' hS hc' hS' hz (hy ▸ h2)) hu hy
  exact ⟨τ, hτ, phase_unique ht h4⟩

/-- **Links to spheres that are round for other metrics.** -/
theorem eventually_linkedAlong_splitSphere (hn : 1 ≤ n) (hc : Injective c) (h0 : ∀ k, c k ≠ 0)
    (k₀ : Fin (2 * n)) {A : Set (Slice n)}
    (hA : IsExactPath (2 * n) (fun _ => fibre n c) A fun _ => id) {a : Slice n → ℝ}
    (ha : IsGrading (fibreVolume n) A a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ {x : UnorderedConfigurationSpace (Fin (2 * (n + 1))) ℂ},
      IsConfigurationOf (insertPair c (-η : ℂ) η) x → ∀ {b : Slice (n + 1) → ℝ} {α : ℝ},
        IsSumGrading c η A a α b → ∃ b' : Slice (n + 1) → ℝ,
          LinkedAlong (Path.refl x) (productSphere c η A) b (splitSphere c k₀ η A) b' ∧
          ∀ Q ∈ A, ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            |b' (linearChart (place c) (c k₀) (rootWeight c k₀) 1
              (Q, η • splitPauli (rootProjection (place c) (c k₀) (rootWeight c k₀) Q) v)) -
                (a Q + α)| ≤ ε := by
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ > 0, δ + δ ≤ ε ∧ δ + δ < 1 / 2 :=
    ⟨min (ε / 2) (1 / 8), by positivity, by linarith [min_le_left (ε / 2) (1 / 8)],
      by linarith [min_le_right (ε / 2) (1 / 8)]⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ × Slice n → Matrix (Fin 2) (Fin 2) ℂ,
    P = fun x => rootProjection (place c) (c k₀) (rootWeight c k₀) x.2 := ⟨_, rfl⟩
  have hP' : ContDiff ℝ ∞ P := hP ▸ contDiff_of_parameters (P := ℝ) (E := Slice n)
    contDiff_rootProjection (contDiff_const (c := (place c, c k₀, rootWeight c k₀)))
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hA' : A ⊆ fibre n c := fun Q hQ => hA.mapsTo 0 h01 hQ
  filter_upwards [eventually_exists_roundPath hn hc h0 k₀ hA hP,
    eventually_injOn_bundlePoint (ρ := fun _ => 1) (φ := fun _ => 0) (c := fun _ => c)
      contDiff_const contDiff_const (fun _ _ => one_ne_zero) hn contDiff_const (fun _ _ => h0) hA,
    eventually_phase_roundSphere hn hc h0 k₀ hA.isCompact hA' hP' hδ] with η
      ⟨Φ, e, hΦ, he, hee⟩ hinj hph x hx b α hb
  obtain ⟨φ, hφ⟩ : ∃ φ : Slice n × EuclideanSpace ℝ (Fin 3) → Slice (n + 1),
    φ = fun z => linearChart (place c) 0 0 0 (z.1, (η : ℂ) • pauli z.2) := ⟨_, rfl⟩
  have hφ' : bundlePoint (fun _ => c) (fun _ => 1) (fun _ => 0) η 0 = φ := by
    rw [hφ]
    funext z
    simp [bundlePoint, pairMatrix, pairVector]
  have hi := hinj 0 h01
  have hφc := continuous_bundlePoint (fun _ => c) (fun _ => 1) (fun _ => 0) η 0
  rw [image_id, hφ'] at hi
  rw [hφ'] at hφc
  have hφA : productSphere c η A = φ '' A ×ˢ sphere 0 1 := hφ ▸ productSphere_eq_image c η A
  obtain ⟨Θ, b', hΘ, hΘ0, hb', hL⟩ := he.exists_linkedAlong (by omega) contDiff_const
    (p := Path.refl x) (fun _ => hx) hΦ hb.1
  replace hee : ∀ s : ℝ, ∀ z ∈ A ×ˢ sphere 0 1, e s (φ z) = linearChart (place c) (c k₀)
      (rootWeight c k₀) s (z.1, roundSphere P η (s, z)) := by simpa only [hφ] using hee
  have hb0 : ∀ z ∈ A ×ˢ sphere 0 1, b (φ z) = a z.1 + α := fun z hz => by
    simpa only [hφ] using hb.2 z.1 hz.1 (pauli z.2) (conjTranspose_pauli z.2) (trace_pauli z.2)
      (pauli_mul_self hz.2)
  clear hφ hφ' hb hinj
  rw [hφA] at hΘ hΘ0 hb' hL ⊢
  have hg : ContinuousOn (uncurry fun (z : Slice n × EuclideanSpace ℝ (Fin 3)) (_ : ℝ) =>
      a z.1 + α) ((A ×ˢ sphere 0 1) ×ˢ Icc 0 1) :=
    (ha.1.comp (f := fun q : (Slice n × EuclideanSpace ℝ (Fin 3)) × ℝ => q.1.1) (by fun_prop)
      fun q hq => hq.1.1).add continuousOn_const
  have hd := hΘ.abs_sub_le_of_image (hA.isCompact.prod (isCompact_sphere _ _)) hφc.continuousOn hi
    hg hδ2 (fun z hz => ((hΘ0 _ (mem_image_of_mem _ hz)).trans (hb0 z hz)).symm) fun z hz s hs => by
      have h1 : ∀ s ∈ Icc (0 : ℝ) 1, ∃ τ : ℝ, |τ| ≤ δ ∧ Circle.exp (2 * Real.pi * Θ (φ z) s) =
          productPhase n * Circle.exp (2 * Real.pi * a z.1) * Circle.exp (2 * Real.pi * τ) :=
        fun s hs => hph s hs (fun z hz => hee s z hz ▸ mem_image_of_mem _ (mem_image_of_mem _ hz))
          hx.1 (hΘ.mapsTo s hs).image_subset z hz (ha.2 z.1 hz.1) (hee s z hz)
          (hΘ.hasSquaredPhase _ (mem_image_of_mem _ hz) s hs)
      obtain ⟨τ₀, hτ₀, h2⟩ := h1 0 h01
      obtain ⟨τ, hτ, h3⟩ := h1 s hs
      refine ⟨τ - τ₀, (abs_sub _ _).trans (add_le_add hτ hτ₀), ?_⟩
      have h4 := hΘ.hasSquaredPhase _ (mem_image_of_mem _ hz) s hs
      rw [hΘ0 _ (mem_image_of_mem _ hz), hb0 z hz] at h2
      have h5 : Circle.exp (2 * Real.pi * (a z.1 + α + (τ - τ₀))) =
          Circle.exp (2 * Real.pi * Θ (φ z) s) := by
        have h6 : 2 * Real.pi * (a z.1 + α + (τ - τ₀)) =
            2 * Real.pi * (a z.1 + α) + 2 * Real.pi * τ - 2 * Real.pi * τ₀ := by ring
        rw [h3, h6, Circle.exp_sub, Circle.exp_add, h2, mul_right_comm, mul_div_cancel_right]
      rwa [h5]
  have he1 : ∀ z ∈ A ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, e 1 (φ z) =
      linearChart (place c) (c k₀) (rootWeight c k₀) 1 (z.1, η • splitPauli (P (1, z.1)) z.2) :=
    fun z hz => by
      rw [hee 1 z hz, roundSphere, roundMetric, Real.smoothTransition.one]
      simp [splitPauli]
  rw [hP] at he1
  refine ⟨b', ?_, fun Q hQ v hv => ?_⟩
  · rwa [image_image, image_congr he1] at hL
  · have hz : (Q, v) ∈ A ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨hQ, hv⟩
    have h1 := hd (Q, v) hz 1 (right_mem_Icc.2 zero_le_one)
    rw [← hb' _ (mem_image_of_mem _ hz), he1 _ hz] at h1
    exact h1.trans hδ1

end SeidelSmith
