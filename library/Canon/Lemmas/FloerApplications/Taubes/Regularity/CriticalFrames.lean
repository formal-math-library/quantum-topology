/-
Frames along holomorphic curves with critical points.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.SurfaceField
import Canon.Lemmas.FloerApplications.Taubes.Regularity.FramedCurves
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Potential
import Canon.Lemmas.Manifold.VectorBundle.SmoothExtension

/-!
# Transverse frames

Every holomorphic curve has a section that is nowhere tangent to it, comes from vector fields on the
manifold near the critical points, and is adapted to the orbits at the punctures.

## Main results

* `FarFloer.Taubes.exists_isPullbackAt`: sections that come from vector fields near given points.
* `FarFloer.Taubes.exists_isTransverseFrame`: every curve has a transverse frame.
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold3 Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M}

/-- A section without zeros can be changed near finitely many points so that it comes from vector
fields on the manifold there. -/
theorem exists_isPullbackAt [CompactSpace v.Domain] [T2Space v.Domain]
    [IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain] [T2Space M] (hα : IsContactForm o α)
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior)
    {Q : v.Domain → ℝ × Space →L[ℝ] ℝ × Space} (hQ : IsLineField α J.1 v Q)
    {e : v.Domain → ℝ × Space} (he : IsSmoothAlong v e v.interior)
    (he' : ∀ z ∈ v.interior, Q z (e z) = e z ∧ e z ≠ 0) {Z : Set v.Domain} (hZ : Z.Finite)
    (hZv : Z ⊆ v.interior) :
    ∃ e' : v.Domain → ℝ × Space, IsSmoothAlong v e' v.interior ∧
      (∀ z ∈ v.interior, Q z (e' z) ≠ 0) ∧ (∀ z ∈ Z, IsPullbackAt v e' z) ∧
      ∀ p ∈ v.punctures, ∀ᶠ z in 𝓝 p, e' z = e z := by
  classical
  have hJ := J.2
  have ho : IsOpen v.interior := v.punctures.finite_toSet.isClosed.isOpen_compl
  -- the vector fields
  choose V hV hVe using fun z₀ : v.Domain =>
    exists_contMDiff_vectorField_eq (𝓡 3) (x := (v.map z₀).2) (e z₀).2
  let η (z₀ z : v.Domain) : ℝ × Space := ((e z₀).1, V z₀ (v.map z).2)
  have hη (z₀ : v.Domain) : IsSmoothAlong v (η z₀) v.interior :=
    ⟨contMDiffOn_const, (hV z₀).comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hv)⟩
  let g (z₀ z : v.Domain) : ℂ := quotientMap α J.1 (v.map z).2 (e z) (Q z (η z₀ z))
  have hg (z₀ : v.Domain) : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (g z₀) v.interior :=
    he.contMDiffOn_quotientMap hα hJ ho (fun z hz => (he' z hz).2)
      (hQ.isSmoothAlong ho subset_rfl (hη z₀))
  have hg1 (z₀ : v.Domain) (hz : z₀ ∈ v.interior) : g z₀ z₀ = 1 := by
    have h1 : η z₀ z₀ = e z₀ := Prod.ext rfl (hVe z₀)
    simp only [g]
    rw [h1, (he' z₀ hz).1, quotientMap_self hα hJ _ (he' z₀ hz).2]
  -- small discs
  obtain ⟨U, hU, hUd⟩ := hZ.t2_separation
  have hO (z₀ : v.Domain) : ∃ O : Set v.Domain, z₀ ∈ v.interior →
      IsOpen O ∧ z₀ ∈ O ∧ O ⊆ U z₀ ∩ v.interior ∧ ∀ z ∈ O, ‖g z₀ z - 1‖ < 1 := by
    by_cases hz : z₀ ∈ v.interior
    · have h1 : ∀ᶠ z in 𝓝 z₀, z ∈ U z₀ ∩ v.interior ∧ ‖g z₀ z - 1‖ < 1 := by
        refine Filter.Eventually.and (((hU z₀).2.inter ho).mem_nhds ⟨(hU z₀).1, hz⟩) ?_
        refine (((hg z₀).continuousOn.continuousAt (ho.mem_nhds hz)).sub
          continuousAt_const).norm.eventually_lt continuousAt_const ?_
        simp [hg1 z₀ hz]
      obtain ⟨O, hO, hOo, hzO⟩ := mem_nhds_iff.1 h1
      exact ⟨O, fun _ => ⟨hOo, hzO, fun z hz => (hO hz).1, fun z hz => (hO hz).2⟩⟩
    · exact ⟨∅, fun h => (hz h).elim⟩
  choose O hO using hO
  have hOo : IsOpen (⋃ z₀ ∈ Z, O z₀) := isOpen_biUnion fun z₀ hz => (hO z₀ (hZv hz)).1
  obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℂ) (n := (⊤ : ℕ∞))
    hOo.isClosed_compl hZ.isClosed (disjoint_left.2 fun z hz hzZ =>
      hz (mem_biUnion hzZ (hO z (hZv hzZ)).2.1))
  have hi (z : v.Domain) : ∃ z₀, ∀ z₁ ∈ Z, z ∈ O z₁ → z₁ = z₀ := by
    by_cases hz : ∃ z₀ ∈ Z, z ∈ O z₀
    · obtain ⟨z₀, hz₀, hz⟩ := hz
      refine ⟨z₀, fun z₁ hz₁ h => hUd.elim_set hz₁ hz₀ z ((hO z₁ (hZv hz₁)).2.2.1 h).1
        ((hO z₀ (hZv hz₀)).2.2.1 hz).1⟩
    · exact ⟨z, fun z₁ hz₁ h => (hz ⟨z₁, hz₁, h⟩).elim⟩
  choose i hi using hi
  let e' (z : v.Domain) : ℝ × Space := e z + f z • (η (i z) z - e z)
  have h0 {z : v.Domain} (hz : z ∉ ⋃ z₀ ∈ Z, O z₀) : ∀ᶠ z in 𝓝 z, e' z = e z := by
    filter_upwards [(eventually_nhdsSet_iff_forall.1 hf0) z hz] with y hy
    simp [e', hy]
  refine ⟨e', isSmoothAlong_of_forall_exists fun z hz => ?_, fun z hz => ?_, fun z hz => ?_,
    fun p hp => h0 fun hpO => ?_⟩
  · by_cases hzO : z ∈ ⋃ z₀ ∈ Z, O z₀
    · obtain ⟨z₀, hz₀, hzO⟩ := mem_iUnion₂.1 hzO
      obtain ⟨h1, -, h2, -⟩ := hO z₀ (hZv hz₀)
      have h3 : O z₀ ⊆ v.interior := h2.trans inter_subset_right
      refine ⟨O z₀, h1, hzO, ((he.mono h3).add h1 ((((hη z₀).mono h3).add h1 ((he.mono h3).smul h1
        (contMDiffOn_const (c := (-1 : ℝ))))).smul h1 f.contMDiff.contMDiffOn)).congr
          fun y hy => ?_⟩
      simp only [e']
      rw [← hi y z₀ hz₀ hy, neg_one_smul, sub_eq_add_neg]
    · obtain ⟨W, hW, hWo, hzW⟩ := mem_nhds_iff.1 ((h0 hzO).and (ho.mem_nhds hz))
      exact ⟨W, hWo, hzW, (he.mono fun y hy => (hW hy).2).congr fun y hy => (hW hy).1⟩
  · by_cases hzO : z ∈ ⋃ z₀ ∈ Z, O z₀
    · obtain ⟨z₀, hz₀, hzO⟩ := mem_iUnion₂.1 hzO
      obtain ⟨h1, -, h2, h3⟩ := hO z₀ (hZv hz₀)
      intro h4
      have h5 := congrArg (quotientMap α J.1 (v.map z).2 (e z)) h4
      simp only [e'] at h5
      rw [← hi z z₀ hz₀ hzO, map_add, map_smul, map_sub, (he' z hz).1, map_add, map_smul, map_sub,
        quotientMap_self hα hJ _ (he' z hz).2, map_zero] at h5
      have h6 : ‖f z • (g z₀ z - 1)‖ < 1 := by
        rw [norm_smul, Real.norm_of_nonneg (hf z).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hf z).2).trans_lt (h3 z hzO)
      have h7 : f z • (g z₀ z - 1) = -1 := eq_neg_of_add_eq_zero_right h5
      rw [h7, norm_neg, norm_one] at h6
      exact lt_irrefl _ h6
    · rw [(h0 hzO).self_of_nhds, (he' z hz).1]
      exact (he' z hz).2
  · refine ⟨(e z).1, V z, hV z, ?_⟩
    filter_upwards [(eventually_nhdsSet_iff_forall.1 hf1) z hz,
      (hO z (hZv hz)).1.mem_nhds (hO z (hZv hz)).2.1] with y hy hyO
    simp only [e']
    rw [hy, one_smul, ← hi y z hz hyO, add_sub_cancel]
    rfl
  · obtain ⟨z₀, hz₀, hpO⟩ := mem_iUnion₂.1 hpO
    exact ((hO z₀ (hZv hz₀)).2.2.1 hpO).2 hp

/-- **Every curve has a transverse frame.** -/
theorem exists_isTransverseFrame [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hv : v.IsCurve α J.1) :
    ∃ σ l e X T A, IsTransverseFrame α J.1 v σ l e X T A := by
  have hJ := J.2
  have : CompactSpace v.Domain := hv.1
  have : T2Space v.Domain := hv.2.1
  have : ConnectedSpace v.Domain := hv.2.2.1
  have : IsManifold 𝓘(ℂ) ω v.Domain := hv.2.2.2.1
  have : IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain :=
    HeegaardFloer.SmoothEmbedding.isManifold_real v.Domain
  have ho : IsOpen v.interior := v.punctures.finite_toSet.isClosed.isOpen_compl
  obtain ⟨σ, ψ, h⟩ := exists_isEndFrame hα hn hJ hv
  obtain ⟨C, m, hC⟩ := h.exists_isFrameOn
  obtain ⟨φ, x, τ, θ, i, hφ, hx, hA⟩ := h.exists_flow hα hn hJ hC
  have hZ := finite_diff_immersedPart hα hn hv
  obtain ⟨Q, hQ, hQn⟩ := exists_isLineField hα hv
  have hP := punctures_nonempty hα hJ hv
  have hi := eventually_nhdsNE_mem_immersedPart hα hn hv
  have h0 (p) (hp : p ∈ v.punctures) : ∀ᶠ z in 𝓝[≠] p, Q z (0, ψ (v.map z).2) ≠ 0 := by
    filter_upwards [hi p, eventually_parts_ne_zero hα hn hJ hv h.contMDiff h.contact_apply hp
      (hC p hp).1 (hC p hp).2.1] with z hz h
    rw [hQn z hz]
    exact h.1
  obtain ⟨n, hd⟩ := exists_hasLineDegree hα hJ hv hQ h.contMDiff h0
  obtain ⟨k, e', he', -⟩ := hd.exists_isLineFrame hα hJ hv hP hQ σ
  obtain ⟨e, he, he0, heZ, hep⟩ := exists_isPullbackAt hα hv.2.2.2.2.1 hQ he'.isSmoothAlong
    (fun z hz => ⟨he'.apply_eq z hz, he'.ne_zero z hz⟩) hZ sdiff_subset
  obtain ⟨l, X, hX⟩ := EmbeddedContact.exists_isSurfaceField hP σ
  have h1 (z) (hz : z ∈ immersedPart v) : normalPart α J.1 v z (e z) ≠ 0 :=
    hQn z hz ▸ he0 z hz.1
  have h2 (z₀) (hz₀ : z₀ ∈ v.interior \ immersedPart v) : IsPullbackAt v e z₀ ∧ ∃ c > 0,
      ∀ᶠ z in 𝓝[≠] z₀, c ≤ metricLength α J.1 (v.map z).2 (normalPart α J.1 v z (e z)) := by
    have h4 := hQ.isSmoothAlong ho subset_rfl he
    have h5 := Real.continuous_sqrt.continuousAt.comp
      ((h4.contMDiffOn_metricForm hα hJ ho h4).continuousOn.continuousAt (ho.mem_nhds hz₀.1))
    have h6 := Real.sqrt_pos.2 (metricForm_self_pos hα hJ (v.map z₀).2 (he0 z₀ hz₀.1))
    refine ⟨heZ z₀ hz₀, _, half_pos h6, ?_⟩
    filter_upwards [hi z₀, nhdsWithin_le_nhds (h5.eventually_const_lt (half_lt_self h6))]
      with z hz h7
    rw [← hQn z hz]
    exact h7.le
  have h3 (p) (hp : p ∈ v.punctures) : ∀ᶠ z in 𝓝[≠] p, e z = complexLine α J.1 (v.map z).2
      (normalPart α J.1 v z (0, ψ (v.map z).2)) (endTurn v p (σ p) (k p) z) := by
    filter_upwards [hi p, he'.eventually_eq p hp, nhdsWithin_le_nhds (hep p hp)] with z hz h1 h2
    rw [h2, h1, hQn z hz]
  obtain ⟨T, hT, hTf⟩ := exists_isSurfacePotential_of_section hα hn hv he h1 h2 h.contMDiff
    h.contact_apply hC h3 hX hφ hx
  exact ⟨σ, l, e, X, T, _, hv, he, h1, h2, ⟨ψ, k, h, h3⟩, hX, hT, fun p hp =>
    (hasLoopIndex_turnedLoop (hA p hp).2 (k p) (θ p)).2.1, hTf⟩

end FarFloer.Taubes
