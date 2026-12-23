/-
Diffeomorphisms of Riemann surfaces with given germs.
-/
import Canon.Lemmas.Manifold.DiscPush
import Canon.Lemmas.FurtherProofs.StackVerlinde.Bridge.ComplexOrientation

/-!
# Diffeomorphisms with given germs

An oriented diffeomorphism of Riemann surfaces can be changed into one with given images of finitely
many points and with given complex linear germs there.

## Main result

* `FarFloer.Taubes.exists_diffeomorph_germs`: the diffeomorphism.
-/

open Filter Function Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']

open StackVerlinde.Bridge (complexOrientation)

/-- The standard orientation of the plane. -/
private abbrev planeFrame : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ)) :=
  (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation

/-- Holomorphic germs with a derivative preserve the orientation. -/
theorem preservesAt_of_mfderiv_ne_zero {f : ℂ → S} {x : ℂ}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) (h0 : mfderiv 𝓘(ℂ) 𝓘(ℂ) f x (1 : ℂ) ≠ 0) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) planeFrame).PreservesAt (complexOrientation S) f x := by
  have hd := hf.hasMFDerivAt
  set D : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) f x
  have hR : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x (D.restrictScalars ℝ) :=
    ⟨hd.1, HasFDerivWithinAt.restrictScalars ℝ hd.2⟩
  refine Manifold.Orientation.preservesAt_of_basis_det_pos Complex.finrank_real_complex
    Complex.finrank_real_complex Complex.basisOneI Complex.basisOneI rfl
    ((FloerAnalysis.Diag.exists_complexPositive_orientation S).choose_spec (f x)) ?_
  rw [hR.mfderiv]
  refine lt_of_lt_of_eq ?_ (Basis.det_comp Complex.basisOneI
    (D.toLinearMap.restrictScalars ℝ) Complex.basisOneI).symm
  rw [Basis.det_self, mul_one, LinearMap.det_restrictScalars, LinearMap.det_ring,
    Algebra.norm_complex_apply, Complex.normSq_pos]
  exact h0

/-- A complex linear germ in a chart is that of a smooth map of the plane. -/
theorem exists_contMDiff_germ (p : S) {a : ℂ} (ha : a ≠ 0) : ∃ f : ℂ → S,
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f ∧
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) planeFrame).PreservesAt (complexOrientation S) f 0 ∧
    ∀ᶠ w in 𝓝 0, f w = (chartAt ℂ p).symm (chartAt ℂ p p + a * w) := by
  have hp := mem_chart_target ℂ p
  have hT : (fun w => chartAt ℂ p p + a * w) ⁻¹' (chartAt ℂ p).target ∈ 𝓝 0 :=
    ((chartAt ℂ p).open_target.preimage (by fun_prop)).mem_nhds (by simp)
  obtain ⟨r, hr, hrT⟩ := Metric.mem_nhds_iff.1 hT
  let χ : ContDiffBump (0 : ℂ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hχ : ∀ w, χ w • w ∈ Metric.ball (0 : ℂ) r := fun w => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg χ.nonneg]
    rcases lt_or_ge ‖w‖ r with h | h
    · exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans_lt h
    · rwa [χ.zero_of_le_dist (by rwa [dist_zero_right]), zero_mul]
  have hχ1 : ∀ᶠ w in 𝓝 (0 : ℂ), χ w • w = w := χ.eventuallyEq_one.mono fun w h => by
    rw [h]
    exact one_smul ℝ w
  let f : ℂ → S := fun w => (chartAt ℂ p).symm (chartAt ℂ p p + a * χ w • w)
  have hf : f =ᶠ[𝓝 0] fun w => (chartAt ℂ p).symm (chartAt ℂ p p + a * w) :=
    hχ1.mono fun w h => by simp only [f, h]
  have h0 : chartAt ℂ p p + a * 0 = chartAt ℂ p p := by simp
  have hl : HasFDerivAt (fun w => chartAt ℂ p p + a * w) (a • ContinuousLinearMap.id ℂ ℂ) 0 := by
    simpa using ((hasFDerivAt_id (𝕜 := ℂ) (0 : ℂ)).const_mul a).const_add (chartAt ℂ p p)
  have hs : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ p).symm (chartAt ℂ p p + a * 0) := by
    rw [h0]
    exact mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ p) hp
  refine ⟨f, ?_, (preservesAt_of_mfderiv_ne_zero (f := fun w => (chartAt ℂ p).symm
    (chartAt ℂ p p + a * w)) (hs.comp 0 hl.differentiableAt.mdifferentiableAt)
    ?_).congr_of_eventuallyEq hf.symm, hf⟩
  · exact contMDiffOn_chart_symm.comp_contMDiff (contDiff_const.add (contDiff_const.mul
      (χ.contDiff.smul contDiff_id))).contMDiff fun w => hrT (hχ w)
  · intro h
    have hm : chartAt ℂ p p + a * 0 ∈ (chartAt ℂ p).symm.source := by rwa [h0]
    have e := (mfderiv_comp_apply (0 : ℂ) hs hl.differentiableAt.mdifferentiableAt
      (1 : ℂ)).symm.trans h
    have h1 := (mdifferentiable_of_mem_atlas (I := 𝓘(ℂ))
      (chart_mem_atlas ℂ p)).symm.mfderiv_injective hm (e.trans (map_zero _).symm)
    rw [hl.hasMFDerivAt.mfderiv] at h1
    exact ha ((mul_one a).symm.trans h1)

/-- **Oriented diffeomorphisms have given germs** after a change. -/
theorem exists_diffeomorph_germs [CompactSpace S'] [ConnectedSpace S']
    {φ₀ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S'}
    (hφ₀ : (complexOrientation S).Preserves (complexOrientation S') φ₀) {P : Finset S}
    {b : S → S'} (hb : InjOn b P) {a : S → ℂ} (ha : ∀ p ∈ P, a p ≠ 0) :
    ∃ φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S', ∀ p ∈ P, φ p = b p ∧ ∀ᶠ z in 𝓝 p,
      chartAt ℂ (b p) (φ z) - chartAt ℂ (b p) (b p) = a p * (chartAt ℂ p z - chartAt ℂ p p) := by
  choose f hf hfo hfe using fun p : P => exists_contMDiff_germ p.1 one_ne_zero
  choose g hg hgo hge using fun p : P => exists_contMDiff_germ (b p) (ha p p.2)
  have hf0 : ∀ p, f p 0 = p := fun p => by simpa using (hfe p).self_of_nhds
  have hg0 : ∀ p, g p 0 = b p := fun p => by simpa using (hge p).self_of_nhds
  obtain ⟨Ψ, -, hΨ⟩ := Manifold.exists_isPush_forall_comp_eventuallyEq
    (o := complexOrientation S') (by simp [Complex.finrank_real_complex]) isOpen_univ
    isPreconnected_univ finite_empty (f := fun p => φ₀ ∘ f p) (fun p => φ₀.contMDiff.comp (hf p)) hg
    (fun p => (hφ₀ (f p 0)).comp (hfo p) (φ₀.contMDiff.mdifferentiableAt (by simp))
      ((hf p).mdifferentiableAt (by simp))) hgo
    (fun p q h => Subtype.ext (by simpa [hf0] using h))
    (fun p q h => Subtype.ext (hb p.2 q.2 (by simpa [hg0] using h))) (by simp) (by simp)
  refine ⟨φ₀.trans Ψ, fun p hp => ⟨?_, ?_⟩⟩
  · simpa [hf0, hg0] using (hΨ ⟨p, hp⟩).self_of_nhds
  have ht : Tendsto (fun z => chartAt ℂ p z - chartAt ℂ p p) (𝓝 p) (𝓝 0) := by
    rw [← sub_self (chartAt ℂ p p)]
    exact ((chartAt ℂ p).continuousAt (mem_chart_source ℂ p)).tendsto.sub_const _
  have hT : ∀ᶠ w in 𝓝 0, chartAt ℂ (b p) (b p) + a p * w ∈ (chartAt ℂ (b p)).target :=
    ((chartAt ℂ (b p)).open_target.preimage (by fun_prop)).mem_nhds (by simp)
  filter_upwards [ht.eventually (((hΨ ⟨p, hp⟩).and (hfe ⟨p, hp⟩)).and ((hge ⟨p, hp⟩).and hT)),
    (chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p)] with z ⟨⟨h1, h2⟩, h3, h4⟩ hz
  rw [one_mul, add_sub_cancel, (chartAt ℂ p).left_inv hz] at h2
  rw [comp_apply, h2, h3] at h1
  rw [Diffeomorph.coe_trans, comp_apply, h1, (chartAt ℂ (b p)).right_inv h4, add_sub_cancel_left]

end FarFloer.Taubes

end
