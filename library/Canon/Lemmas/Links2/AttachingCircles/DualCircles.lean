/-
Circles that cross one of several disjoint circles, and maps to the circle with given degrees.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.BandDualCircle
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.IntersectionForm
import Canon.Lemmas.FloerAnalysis.SURG.BandVelocity

/-!
# Dual circles

On a compact Riemann surface let finitely many disjoint embedded circles not separate the surface
together.  Then each of them is crossed once by an embedded circle off the others, and so there are
maps of the surface to the circle with the degrees of the identity matrix along them.

## Main results

* `Published2.Links.AttachingCircles.exists_dualCircle`: the dual circles.
* `Published2.Links.AttachingCircles.exists_degree_eq_ite`: the maps to the circle.
-/

open Set Function Filter Bruschlinsky HeegaardFloer FloerAnalysis FloerTheory.AbsoluteGrading
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Published2.Links.AttachingCircles

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A circle that meets the middle of a band in one fibre crosses the core transversally. -/
theorem crossingSign_ne_zero_of_fibre {G : ℝ × ℝ → S} (hG : Isotopy.IsBand G) {γ δ : Circle → S}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
    (hδ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ)
    (hG0 : ∀ s, G (s, 0) = γ (Circle.exp s)) {a : ℝ}
    (hδG : range δ ∩ G '' {p | |p.2| ≤ 1 / 2} ⊆ G '' ({a} ×ˢ Icc (-(1 / 2)) (1 / 2)))
    {s t : Circle} (h : γ s = δ t) : crossingSign γ δ s t ≠ 0 := by
  have := SmoothEmbedding.isManifold_real S
  obtain ⟨σ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
  have hγs := hγ.contMDiff.comp contMDiff_circleExp
  have hδs := hδ.contMDiff.comp contMDiff_circleExp
  have hσ : |((σ, 0) : ℝ × ℝ).2| < 1 := by simp
  have hloc := hG.isLocalDiffeomorphAt (σ, 0) hσ
  -- the coordinates of `δ` in the band
  set L : ℝ → ℝ × ℝ := fun φ => hloc.localInverse (δ (Circle.exp φ)) with hLdef
  have hθ : δ (Circle.exp θ) = G (σ, 0) := by rw [← h, hG0]
  have hsrc : δ (Circle.exp θ) ∈ hloc.localInverse.source := hθ ▸ hloc.localInverse_mem_source
  have hd : HasDerivAt L (deriv L θ) θ :=
    ((contMDiffAt_iff_contDiffAt.1 ((hloc.contmdiffOn_localInverse.contMDiffAt
      (hloc.localInverse_open_source.mem_nhds hsrc)).comp θ (hδs θ))).differentiableAt
        (by simp)).hasDerivAt
  have hL : L θ = (σ, 0) := by
    simp only [hLdef, hθ]
    exact hloc.localInverse_eqOn_left hloc.localInverse_mem_target
  have hnear : ∀ᶠ φ in 𝓝 θ, δ (Circle.exp φ) = G (L φ) := by
    filter_upwards [hδs.continuous.continuousAt.preimage_mem_nhds
      (hloc.localInverse_open_source.mem_nhds hsrc)] with φ hφ
    exact (hloc.localInverse_right_inv hφ).symm
  -- the first coordinate is constant
  have hmem : ∀ φ, δ (Circle.exp φ) = G (L φ) → |(L φ).2| ≤ 1 / 2 →
      ∃ k : ℤ, (L φ).1 - a = k * (2 * π) := fun φ e hφ => by
    obtain ⟨⟨_, y⟩, ⟨rfl, hy⟩, e'⟩ := hδG ⟨⟨_, e⟩, L φ, hφ, rfl⟩
    exact (hG.injective (L φ) _ (hφ.trans_lt (by norm_num))
      ((abs_le.2 hy).trans_lt (by norm_num)) e'.symm).2
  obtain ⟨k₀, hk₀⟩ := hmem θ (by rw [hL, hθ]) (by simp [hL])
  have hfst : ∀ᶠ φ in 𝓝 θ, (L φ).1 = σ := by
    have hc : ContinuousAt L θ := hd.continuousAt
    filter_upwards [hnear, (continuous_abs.comp continuous_snd).continuousAt.comp hc
      |>.eventually_le_const (show _ < (1 / 2 : ℝ) by simp [hL]),
      ((continuous_fst.continuousAt.comp hc).sub continuousAt_const).abs.eventually_lt_const
        (show |(L θ).1 - σ| < 1 by simp [hL])] with φ h1 h2 h3
    obtain ⟨k, hk⟩ := hmem φ h1 h2
    rw [hL] at hk₀
    have h4 : (L φ).1 - σ = ((k - k₀ : ℤ) : ℝ) * (2 * π) := by push_cast; linarith
    have h5 : k - k₀ = 0 := by
      by_contra hne
      have : (1 : ℝ) ≤ |((k - k₀ : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      replace h3 : |(L φ).1 - σ| < 1 := h3
      rw [h4, abs_mul, abs_of_pos Real.two_pi_pos] at h3
      nlinarith [Real.pi_gt_three]
    rw [h5] at h4
    simpa [sub_eq_zero] using h4
  have hv1 : (deriv L θ).1 = 0 := by
    have h1 : HasDerivAt (fun φ => (L φ).1) (deriv L θ).1 θ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt θ hd
    exact h1.unique ((hasDerivAt_const θ σ).congr_of_eventuallyEq hfst)
  have hvδ := hG.velocity_eq (hδs.of_le (by simp)) hd hnear
  have hvγ := hG.velocity_eq (c := γ) (hγs.of_le (by simp)) (q := fun φ => (φ, 0)) (v := (1, 0))
    (θ := σ) ((hasDerivAt_id σ).prodMk (hasDerivAt_const σ (0 : ℝ)))
    (Eventually.of_forall fun φ => (hG0 φ).symm)
  have hne : (deriv L θ).2 ≠ 0 := fun h0 => by
    refine (Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => δ) (fun _ => hδ)
      Subsingleton.pairwise).velocity_ne_zero 0 (Circle.exp θ) ?_
    rw [hvδ, show deriv L θ = 0 from Prod.ext hv1 h0, map_zero]
  have key := hG.im_conj_mul_ne_zero hσ (v := (1, 0)) (w := deriv L θ) (by simpa using hne)
  rw [hL] at hvδ
  rw [← hvγ, ← hvδ] at key
  rw [crossingSign]
  rcases lt_or_gt_of_ne key with h' | h'
  · rw [sign_neg h']; decide
  · rw [sign_pos h']; decide

variable [CompactSpace S] {ι : Type*} [Finite ι] {γ : ι → Circle → S}

/-- **Dual circles.**  Of disjoint circles that together do not separate the surface, each is
crossed once by an embedded circle off the others. -/
theorem exists_dualCircle (hγ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i))
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hconn : IsPreconnected (⋃ i, range (γ i))ᶜ) (j : ι) :
    ∃ δ : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ ∧
      (∀ i, i ≠ j → Disjoint (range (γ i)) (range δ)) ∧ (∃ p, range (γ j) ∩ range δ = {p}) ∧
      ∀ s t, γ j s = δ t → crossingSign (γ j) δ s t ≠ 0 := by
  set K : Set S := ⋃ i ∈ ({j}ᶜ : Set ι), range (γ i) with hKdef
  have hK : IsClosed K := (toFinite _).isClosed_biUnion fun i _ =>
    (isCompact_range (hγ i).isEmbedding.continuous).isClosed
  have hjK : Disjoint (range (γ j)) K := by
    simp only [hKdef, disjoint_iUnion_right]
    exact fun i hi => hd (Ne.symm hi)
  have hjf := Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => γ j) (fun _ => hγ j)
    Subsingleton.pairwise
  obtain ⟨G, hG, hG0, hGK, -⟩ := Isotopy.exists_isBand (n := Unit)
    (γ := fun _ θ => γ j (Circle.exp θ)) (fun _ => (hγ j).contMDiff.comp contMDiff_circleExp)
    (fun _ θ => by simp only [Circle.periodic_exp θ])
    (fun _ s => by
      rw [RegionIndex.curveVelocity_comp_exp (hjf.contMDiff 0)]
      exact hjf.velocity_ne_zero 0 _)
    (fun _ s t e => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hjf.injective 0 e)
      exact ⟨m, by linarith⟩)
    (fun x y e => absurd (Subsingleton.elim x y) e) hK
    (fun _ => hjK.mono_left (range_comp_subset_range Circle.exp (γ j)))
  have hcore : range (fun s => G () (s, (0 : ℝ))) = range (γ j) := by
    simp only [hG0]
    exact Circle.exp_surjective.range_comp (γ j)
  obtain ⟨δ, hδ, hδK, hδG⟩ := exists_circle_through_band (hG ()) hK.isOpen_compl
    (fun p hp => hGK () p hp) (by
      convert hconn using 1
      rw [hcore]
      ext x
      simp only [hKdef, Set.mem_sdiff, mem_compl_iff, mem_iUnion, mem_singleton_iff]
      exact ⟨fun h ⟨i, hi⟩ => (eq_or_ne i j).elim (fun e => h.2 (e ▸ hi)) fun e => h.1 ⟨i, e, hi⟩,
        fun h => ⟨fun ⟨i, _, hi⟩ => h ⟨i, hi⟩, fun hi => h ⟨j, hi⟩⟩⟩)
  refine ⟨δ, hδ, fun i hi => ?_, ⟨G () (π / 2, 0), ?_⟩, fun s t h =>
    crossingSign_ne_zero_of_fibre (hG ()) (hγ j) hδ (hG0 ()) hδG.subset h⟩
  · exact disjoint_left.2 fun x hx hx' => hδK hx' (mem_iUnion₂.2 ⟨i, hi, hx⟩)
  · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hcore ▸ mem_range_self _, ?_⟩)
    · rintro x ⟨hx, hx'⟩
      obtain ⟨s, rfl⟩ := hcore ▸ hx
      obtain ⟨⟨_, y⟩, ⟨rfl, hy⟩, e⟩ := hδG.subset ⟨hx', (s, 0), by simp, rfl⟩
      have h0 : y = 0 := ((hG ()).injective _ (s, 0) ((abs_le.2 hy).trans_lt (by norm_num))
        (by simp) e).1
      rw [mem_singleton_iff]
      exact e.symm.trans (by rw [h0])
    · exact (hδG.symm.subset ⟨(π / 2, 0), ⟨rfl, by norm_num⟩, rfl⟩).1

/-- **Maps with given degrees.**  If disjoint circles together do not separate the surface, then
there are maps to the circle whose degrees along them form the identity matrix. -/
theorem exists_degree_eq_ite [DecidableEq ι]
    (hγ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i))
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hconn : IsPreconnected (⋃ i, range (γ i))ᶜ) : ∃ u : ι → C(S, Circle),
      ∀ i j, Circle.degree ((u j).comp (circleMap (hγ i))) = if i = j then 1 else 0 := by
  have key (j : ι) : ∃ u : C(S, Circle),
      ∀ i, Circle.degree (u.comp (circleMap (hγ i))) = if i = j then 1 else 0 := by
    obtain ⟨δ, hδ, hδd, ⟨p, hp⟩, htr⟩ := exists_dualCircle hγ hd hconn j
    obtain ⟨v, hv, -⟩ := exists_isDualClass hδ
    have htr' : ∀ i s t, δ s = γ i t → crossingSign δ (γ i) s t ≠ 0 := fun i s t h => by
      obtain rfl | hij := eq_or_ne i j
      · rw [Reflection.crossingSign_swap, neg_ne_zero]
        exact htr t s h.symm
      · exact absurd ⟨t, h.symm⟩ (disjoint_right.1 (hδd i hij) (mem_range_self s))
    set a := algebraicIntersection δ (γ j) with ha
    have h1 : a * a = 1 := algebraicIntersection_mul_self_of_meet_once hδ.isEmbedding.injective
      (hγ j).isEmbedding.injective (by rwa [inter_comm]) (htr' j)
    obtain ⟨u, hu⟩ := cls_surjective (a • v)
    refine ⟨u, fun i => ?_⟩
    rw [← degree_cls, hu, map_smul, hv _ (hγ i) (htr' i), smul_eq_mul]
    split_ifs with hij
    · rw [hij, h1]
    · rw [algebraicIntersection_eq_zero_of_disjoint (hδd i hij).symm, mul_zero]
  choose u hu using key
  exact ⟨u, fun i j => hu j i⟩

end Published2.Links.AttachingCircles
