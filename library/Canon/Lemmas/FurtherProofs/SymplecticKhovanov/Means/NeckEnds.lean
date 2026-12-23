/-
Signed ends where a disc moves off.
-/
import Canon.Lemmas.FloerAnalysis.TRI.VertexGluing
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SignedEnds

/-!
# Signed ends where a disc moves off

A one-manifold of maps of the strip has an end where the maps are close to one map followed by
another one at a late time.  A function that tells the time of the second map gives the length of
this end, and its order gives the direction.

## Main results

* `SeidelSmith.isCentre_of_strictMonoOn`: functions that tell the time.
* `SeidelSmith.exists_isSignedEnd_of_isCentre`: the signed end.
-/

open Set Filter Topology
open FloerAnalysis FloerAnalysis.GLUB

noncomputable section

namespace SeidelSmith

variable {S X A : Type*} [MetricSpace X] [TopologicalSpace A] {f₁ f₂ : S → ℝ → X} {Φ : A → ℝ → ℝ}

/-- On a part of the strip a map spliced at a late time is close to the second piece. -/
theorem forall_dist_le_of_isSplicedAt {u : S → ℝ → X} {ε a b R : ℝ} (h : IsSplicedAt f₁ f₂ ε a b u)
    (hR : 2 * R ≤ ε⁻¹) (s : S) {t : ℝ} (ht : |t| ≤ R) : dist (u s (b + t)) (f₂ s t) ≤ ε := by
  have h1 := h.2 s (b + t)
  rwa [splice_add_right f₁ f₂ (by linarith [h.1, (abs_le.1 ht).1])] at h1

/-- **A function that grows with the time** of the maps near the second piece, and changes its sign
there, is a centre functional. -/
theorem isCentre_of_strictMonoOn {U : A → S → ℝ → X} (hc : Continuous fun p : A × ℝ => Φ p.1 p.2)
    (hs : ∀ u v c, (∀ s t, U v s t = U u s (t + c)) → ∀ r, Φ v r = Φ u (r + c)) {δ R : ℝ}
    (hδ : 0 < δ) (hmono : ∃ ε > 0, ∀ u b, (∀ s t, |t| ≤ R → dist (U u s (b + t)) (f₂ s t) ≤ ε) →
      StrictMonoOn (fun r => Φ u (b + r)) (Icc (-δ) δ))
    (hsign : ∀ η ∈ Ioc 0 δ, ∃ ε > 0, ∀ u b,
      (∀ s t, |t| ≤ R → dist (U u s (b + t)) (f₂ s t) ≤ ε) →
        Φ u (b - η) < 0 ∧ 0 < Φ u (b + η)) :
    IsCentre U f₁ f₂ (fun _ b => b) Φ := by
  obtain ⟨ε₀, hε₀, hmono⟩ := hmono
  refine ⟨hc, hs, δ, hδ, fun η hη => ?_⟩
  obtain ⟨ε₁, hε₁, hsign⟩ := hsign (min η δ) ⟨lt_min hη hδ, min_le_right _ _⟩
  set ε := min (min ε₀ ε₁) (2 * (|R| + 1))⁻¹
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, fun u a b h => ?_⟩
  have hR : 2 * R ≤ ε⁻¹ := by
    have h1 := inv_anti₀ hε (min_le_right (min ε₀ ε₁) (2 * (|R| + 1))⁻¹)
    rw [inv_inv] at h1
    linarith [le_abs_self R]
  have hle : ε ≤ ε₀ ∧ ε ≤ ε₁ := le_min_iff.1 (min_le_left _ _)
  have hnear := fun s t (ht : |t| ≤ R) => forall_dist_le_of_isSplicedAt h hR s ht
  have hm := hmono u b fun s t ht => (hnear s t ht).trans hle.1
  obtain ⟨h1, h2⟩ := hsign u b fun s t ht => (hnear s t ht).trans hle.2
  have hcu : Continuous (Φ u) := hc.comp (continuous_const.prodMk continuous_id)
  have hm0 : 0 ≤ min η δ := (lt_min hη hδ).le
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc (by linarith : b - min η δ ≤ b + min η δ)
    hcu.continuousOn ⟨h1.le, h2.le⟩
  have hr' : |r - b| ≤ min η δ := abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
  refine ⟨r, hr'.trans (min_le_left _ _), hr0, fun r' hr'' h0 => ?_⟩
  have h3 := hm.injOn (x₁ := r' - b) (x₂ := r - b) (abs_le.1 hr'')
    (abs_le.1 (hr'.trans (min_le_right _ _))) (by simp [h0, hr0])
  linarith

/-- **The signed end** where the maps of a one-manifold are close to one map followed by another one
at a late time.  For every late time exactly one of the maps is close to the two with the second one
centred at this time, and the order of the times gives the direction. -/
theorem exists_isSignedEnd_of_isCentre {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace S] [CompactSpace S] {ev : A → C(K, X)} (hev : Continuous ev) {π : S → ℝ → K}
    {x y z : X} (h₁ : HasLimits f₁ x y) (h₂ : HasLimits f₂ y z)
    (hlim : ∀ a, HasLimits (fun s t => ev a (π s t)) x z) (hne₁ : ∃ s t, f₁ s t ≠ x)
    (hne₂ : ∃ s t, f₂ s t ≠ z) (hc₁ : Continuous fun p : S × ℝ => f₁ p.1 p.2)
    (hc₂ : Continuous fun p : S × ℝ => f₂ p.1 p.2)
    (hΦ : IsCentre (fun a s t => ev a (π s t)) f₁ f₂ (fun _ b => b) Φ) {δ R : ℝ} (hδ : 0 < δ)
    (hmono : ∃ ε > 0, ∀ a b, (∀ s t, |t| ≤ R → dist (ev a (π s (b + t))) (f₂ s t) ≤ ε) →
      StrictMonoOn (fun r => Φ a (b + r)) (Icc (-δ) δ))
    (hex : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ a,
      IsSplicedAt f₁ f₂ ε 0 T (fun s t => ev a (π s t)) ∧ Φ a T = 0)
    (huniq : ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ a a',
      IsSplicedAt f₁ f₂ ε 0 T (fun s t => ev a (π s t)) → Φ a T = 0 →
      IsSplicedAt f₁ f₂ ε 0 T (fun s t => ev a' (π s t)) → Φ a' T = 0 → a = a')
    {C : Set (Set A × (A → ℝ))} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hdir : ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ a, IsSplicedAt f₁ f₂ ε 0 T (fun s t => ev a (π s t)) →
      Φ a T = 0 → ∃ c ∈ C, a ∈ c.1 ∧ ∀ᶠ a' in 𝓝 a, Φ a' T < 0 → (σ : ℝ) * c.2 a < σ * c.2 a') :
    ∃ L, IsSignedEnd C (fun ε => {a | IsNearVertex f₁ f₂ ε fun s t => ev a (π s t)}) L σ := by
  obtain ⟨L, e, he, hcont, heq, hnear⟩ := exists_centred_length hev h₁ h₂ hne₁ hne₂ hc₁ hc₂ hΦ
  refine ⟨L, ⟨fun ε => isOpen_isNearVertex hev _ _ _ ε,
    fun hε hle a ha => IsNearVertex.mono ha hε hle, ⟨e, he, hcont⟩, ?_,
    fun T => (hnear 1 one_pos T).imp fun ε h => ⟨h.1, fun a ha => (h.2 a ha).1⟩,
    fun ε hε => ?_, fun p => exists_eventually_not_isNearVertex hev (hlim p) hne₁ hne₂, hσ, ?_⟩⟩
  · obtain ⟨ε₀, hε₀, T₀, hU⟩ := huniq
    obtain ⟨ε, hε, h⟩ := hnear ε₀ hε₀ T₀
    refine ⟨ε, hε, fun a ha a' ha' hL => ?_⟩
    obtain ⟨hT, hs, h0⟩ := h a ha
    obtain ⟨-, hs', h0'⟩ := h a' ha'
    rw [← hL] at hs' h0'
    exact hU _ hT a a' hs h0 hs' h0'
  · have hε' : 0 < min (ε / 2) (e / 2) := by positivity
    obtain ⟨T₀, hT₀⟩ := hex _ hε'
    refine ⟨T₀, fun T hT => ?_⟩
    obtain ⟨a, ha, ha0⟩ := hT₀ T hT
    exact ⟨a, isNearVertex_of_isSplicedAt ha hε' (by linarith [min_le_left (ε / 2) (e / 2)]),
      heq _ a T hε' (by linarith [min_le_right (ε / 2) (e / 2)]) ha ha0⟩
  · obtain ⟨ε₀, hε₀, T₀, hdir⟩ := hdir
    obtain ⟨ε₁, hε₁, hmono⟩ := hmono
    set ε₂ := min (min ε₀ (ε₁ / 2)) (2 * (|R| + 1))⁻¹
    have hε₂ : 0 < ε₂ := by positivity
    have hR : 2 * R ≤ ε₂⁻¹ := by
      have h1 := inv_anti₀ hε₂ (min_le_right (min ε₀ (ε₁ / 2)) (2 * (|R| + 1))⁻¹)
      rw [inv_inv] at h1
      linarith [le_abs_self R]
    have hle : ε₂ ≤ ε₀ ∧ ε₂ ≤ ε₁ / 2 := le_min_iff.1 (min_le_left _ _)
    obtain ⟨ε₃, hε₃, h⟩ := hnear ε₂ hε₂ T₀
    set ε := min ε₃ e
    have hε : 0 < ε := lt_min hε₃ he
    have hO := isOpen_isNearVertex hev π f₁ f₂ ε
    refine ⟨ε, hε, fun a ha => ?_⟩
    obtain ⟨hT, hs, h0⟩ := h a (IsNearVertex.mono ha hε (min_le_left _ _))
    obtain ⟨c, hcC, hac, hc⟩ := hdir _ hT a (hs.mono hε₂ hle.1) h0
    refine ⟨c, hcC, hac, ?_⟩
    have hLa : ContinuousAt L a := hcont.continuousAt ((isOpen_isNearVertex hev π f₁ f₂ e).mem_nhds
      (IsNearVertex.mono ha hε (min_le_right _ _)))
    filter_upwards [hc, hO.mem_nhds ha, hLa.eventually_lt continuousAt_const
      (show L a < L a + δ by linarith), (hev.tendsto a).eventually
        (Metric.ball_mem_nhds _ (half_pos hε₁))] with a' hc' ha' hLa' hclose hlt
    refine hc' ?_
    have h1 := hmono a' (L a) fun s t ht => by
      have h2 := forall_dist_le_of_isSplicedAt hs hR s ht
      have h3 := (ContinuousMap.dist_apply_le_dist (f := ev a') (g := ev a)
        (π s (L a + t))).trans_lt hclose
      linarith [dist_triangle (ev a' (π s (L a + t))) (ev a (π s (L a + t))) (f₂ s t)]
    have h2 := h1 (a := 0) (b := L a' - L a) ⟨by linarith, hδ.le⟩ ⟨by linarith, by linarith⟩
      (by linarith)
    simpa [(h a' (IsNearVertex.mono ha' hε (min_le_left _ _))).2.2] using h2

end SeidelSmith
