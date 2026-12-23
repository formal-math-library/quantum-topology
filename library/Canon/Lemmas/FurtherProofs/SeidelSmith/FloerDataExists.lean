import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.FloerData
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Continuation
import Canon.Lemmas.FurtherProofs.SeidelSmith.GradedImages
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.FlowExact
import Canon.Lemmas.FurtherProofs.SeidelSmith.LagrangianVolume

/-!
# Data for Floer cohomology exist

Two compact graded Lagrangian submanifolds of a regular fibre become transverse after a Hamiltonian
isotopy with compact support, along which the grading continues.  So they have data for Floer
cohomology, if regular paths of almost complex structures exist for transverse submanifolds.

## Main results

* `SeidelSmith.nonempty_floerData`.
-/

open EmbeddedKahler Function HigherBord Module Set Topology FurtherTheory.SymplecticKhovanov
open scoped ContDiff InnerProductSpace Manifold

namespace SeidelSmith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {G : E → W} {Y : Set E} {d : ℕ}

/-- **Data for Floer cohomology.**  Compact graded Lagrangian submanifolds of a regular fibre have
data for their Floer cohomology, if the transverse ones have regular paths of almost complex
structures. -/
theorem nonempty_floerData (h : IsRegularFibre G Y) (hd : finrank ℂ E = d + finrank ℂ W) {M : Type}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E}
    (hι : IsKahlerEmbedding (d := d) ι) (hr : range ι = Y) {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}
    (hη : IsVolumeFormOn Y η) {L₀ L₁ : Set E} {θ₀ θ₁ : E → ℝ} (h₀ : IsGradedLagrangian Y η L₀ θ₀)
    (h₁ : IsGradedLagrangian Y η L₁ θ₁) (hc₀ : IsCompact L₀) (hc₁ : IsCompact L₁)
    (hJ : ∀ (L : Set E) (θ : E → ℝ), IsGradedLagrangian Y η L θ → IsCompact L →
      (∀ y ∈ L₀ ∩ L, tangent L₀ y ⊓ tangent L y = ⊥) → ∃ J, IsRegularPath (d := d) ι J L₀ L) :
    Nonempty (FloerData Y η L₀ θ₀ L₁ θ₁) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨H, Φ, hΦ, hs, h0, ha, ht, -⟩ :=
    h.exists_transverse_isotopy hd h₀.2.1 h₁.2.1 hc₀ hc₁ h₀.1
  have hs1 : ∀ r, ContDiff ℝ ∞ (Φ r) := fun r => hs.comp (contDiff_const.prodMk contDiff_id)
  have hi : ∀ r, LeftInverse (Φ (-r)) (Φ r) := fun r y => by rw [← ha, neg_add_cancel, h0]
  -- the flow is exact along the second submanifold
  obtain ⟨k, hk, hkL⟩ := exists_contDiff_primitive h₁ hc₁.isClosed
  have he : ∀ r ∈ Icc (0 : ℝ) 1, ∃ k : E → ℝ, ContDiff ℝ ∞ k ∧ ∀ y ∈ L₁, ∀ v ∈ tangent L₁ y,
      liouvilleForm (Φ r y) (fderiv ℝ (Φ r) y v) = fderiv ℝ k y v := fun r hr => by
    obtain ⟨k', hk', hkY⟩ :=
      (h.isExactSymplectomorphism_flow hΦ.toIsExactHamiltonianIsotopy hr).exists_primitive
    obtain ⟨F, hF, hFk⟩ := h.exists_extension (P := ℝ) (f := fun p : ℝ × E => k' p.2)
      (hk'.comp contDiffOn_snd fun p hp => hp.2)
    have hF0 : ContDiff ℝ ∞ fun y => F (0, y) := hF.comp (contDiff_const.prodMk contDiff_id)
    refine ⟨fun y => k y + F (0, y), hk.add hF0, fun y hy v hv => ?_⟩
    have hv₀ : v ∈ tangent Y y := Submodule.span_mono (tangentConeAt_mono h₁.1) hv
    have h2 := hkY y (h₁.1 hy) v hv₀
    have hv' := (h.mem_tangent_iff (h₁.1 hy)).1 hv₀
    rw [h.fderivWithin_apply ((hs1 r).differentiable (by simp) y)
      (Filter.Eventually.of_forall fun _ => rfl) (h₁.1 hy) hv',
      h.fderivWithin_apply (hF0.differentiable (by simp) y)
        (eventually_mem_nhdsWithin.mono fun z hz => hFk 0 z hz) (h₁.1 hy) hv'] at h2
    rw [fderiv_fun_add (hk.differentiable (by simp) y) (hF0.differentiable (by simp) y)]
    have h3 := hkL y hy v hv
    simp only [add_apply]
    linarith
  have hinj : ∀ r y v, fderiv ℝ (Φ r) y v = 0 → v = 0 := fun r y v hv => by
    have h2 := (((hs1 (-r)).differentiable (by simp) _).hasFDerivAt.comp y
      ((hs1 r).differentiable (by simp) y).hasFDerivAt).unique
        ((hasFDerivAt_id y).congr_of_eventuallyEq (Filter.Eventually.of_forall (hi r)))
    have h3 := congrArg (fun A : E →L[ℝ] E => A v) h2
    rw [ContinuousLinearMap.comp_apply, hv, map_zero] at h3
    exact h3.symm
  have hY : ∀ r ∈ Icc (0 : ℝ) 1, MapsTo (Φ r) L₁ Y := fun r hr y hy =>
    (hΦ.bijOn r hr).mapsTo (h₁.1 hy)
  have hLag : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ L₁, ∀ v : Fin d → E, LinearIndependent ℝ v →
      (∀ i, v i ∈ tangent (Φ r '' L₁) (Φ r y)) →
        (Φ r y, v) ∈ {p : E × (Fin d → E) | p.1 ∈ Y ∧ ∀ i, p.2 i ∈ tangent Y p.1} ∧
          η (Φ r y) v ≠ 0 := fun r hr y hy v hv hvT => by
    obtain ⟨k', hk', hkL'⟩ := he r hr
    have hz := hY r hr hy
    have hle : tangent (Φ r '' L₁) (Φ r y) ≤ tangent Y (Φ r y) :=
      Submodule.span_mono (tangentConeAt_mono (image_subset_iff.2 (hY r hr)))
    have ht1 := (isSubmanifold_image hc₁ h₁.2.1 (hs1 r) (hi r).injective.injOn
      fun y _ v _ => hinj r y v).2 y hy
    refine ⟨⟨hz, fun i => hle (hvT i)⟩, h.apply_ne_zero hd hη hz hv (fun i => hle (hvT i))
      fun i j => ?_⟩
    rw [ht1] at hvT
    obtain ⟨a, ha, hai⟩ := hvT i
    obtain ⟨b, hb, hbj⟩ := hvT j
    rw [← hai, ← hbj]
    exact symplecticForm_eq_zero_of_exact h₁.2.1 (hs1 r) hk' hkL' hy ha hb
  have hsd : ContDiff ℝ ∞ fun p : ℝ × E => fderiv ℝ (Φ p.1) p.2 :=
    ContDiff.fderiv (f := fun p : ℝ × E => Φ p.1) (n := ∞)
      (hs.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd (by simp)
  obtain ⟨Θ, hΘ, hΘ0, hΘp⟩ := exists_continued_grading hc₁ h₁.2.1 zero_le_one (f := Φ)
    (fun r _ => hs1 r) (fun r _ => (hi r).injective.injOn) (fun r _ y _ v _ => hinj r y v)
    hs.continuous.continuousOn hsd.continuous.continuousOn hη.1 hLag h₁.2.2.2.2.1 (by
      have h2 : Φ 0 = id := funext h0
      simpa [h2] using h₁.2.2.2.2.2)
  obtain ⟨k₁, hk₁, hk₁L⟩ := he 1 (right_mem_Icc.2 zero_le_one)
  have hL := isGradedLagrangian_image (Y := Y) (η := η) (θ := fun y => Θ y 1) hc₁ h₁.2.1 (hs1 1)
    (hs1 (-1)) (fun y _ => hi 1 y)
    (hY 1 (right_mem_Icc.2 zero_le_one)) hk₁ hk₁L
    (hΘ.comp (f := fun y => (y, (1 : ℝ))) (by fun_prop)
      fun y hy => ⟨hy, right_mem_Icc.2 zero_le_one⟩)
    fun y hy => hΘp y hy 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨J, hJ⟩ := hJ _ _ hL (hc₁.image (hs1 1).continuous) ht
  exact ⟨{
    M := M
    ι := ι
    isKahlerEmbedding := hι
    range_eq := hr
    isVolumeFormOn := hη
    isGradedLagrangian_fst := h₀
    isGradedLagrangian_snd := h₁
    isCompact_fst := hc₀
    isCompact_snd := hc₁
    hamiltonian := fun _ => H
    flow := Φ
    isHamiltonianFlow := hΦ
    grading := Θ
    continuousOn_grading := hΘ
    grading_zero := hΘ0
    hasSquaredPhase := hΘp
    J := J
    isRegularPath := hJ }⟩

end SeidelSmith
