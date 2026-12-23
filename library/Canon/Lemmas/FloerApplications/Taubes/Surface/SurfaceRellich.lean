/-
Functions on a punctured surface with bounded derivative are compact away from the punctures.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.TubeTransfer

/-!
# Compactness on a punctured surface

Every point of a punctured surface lies in a tube.  So the fields on the surface are equicontinuous
off the punctures, and the space of fields is a Rellich space.

## Main results

* `FarFloer.Taubes.exists_isTube`: tubes.
* `FarFloer.Taubes.isRellich_testSpace`: compactness.
-/

universe u

open Complex EmbeddedContact Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} [CompactSpace v.Domain] [T2Space v.Domain]

/-- **Every point lies in a tube.** -/
theorem exists_isTube (z : v.Domain) : ∃ w K, IsTube v z w K ∧ K ∈ 𝓝 z ∧
    ∀ p ∈ K, p ∈ v.punctures → p = z ∧ w = chartAt ℂ z z := by
  have h1 : ((v.punctures : Set v.Domain) \ {z})ᶜ ∩ (chartAt ℂ z).source ∈ 𝓝 z :=
    inter_mem ((v.punctures.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
      fun h => h.2 rfl) ((chartAt ℂ z).open_source.mem_nhds (mem_chart_source ℂ z))
  obtain ⟨K, hK, hKc, hKs⟩ := exists_mem_nhds_isClosed_subset h1
  have h2 : ∀ p ∈ K, p ∈ v.punctures → p = z := fun p hp hp' =>
    by_contra fun h => (hKs hp).1 ⟨hp', h⟩
  by_cases hz : z ∈ v.punctures
  · refine ⟨chartAt ℂ z z, K, ⟨hKc, fun y hy => (hKs hy).2, fun {y} hy => ⟨fun h => ?_,
      fun h => ?_⟩, fun {y} => h2 y⟩, hK, fun p hp hp' => ⟨h2 p hp hp', rfl⟩⟩
    · rwa [(chartAt ℂ z).injOn (hKs hy).2 (mem_chart_source ℂ z) h]
    · rw [h2 y hy h]
  · obtain ⟨w, hw⟩ : ∃ w, w ∉ chartAt ℂ z '' K := by
      have h3 : IsCompact (chartAt ℂ z '' K) := hKc.isCompact.image_of_continuousOn
        ((chartAt ℂ z).continuousOn.mono fun y hy => (hKs hy).2)
      by_contra! h
      exact noncompact_univ ℂ (eq_univ_of_forall h ▸ h3)
    have h3 : ∀ y ∈ K, y ∉ v.punctures := fun y hy h => hz (h2 y hy h ▸ h)
    exact ⟨w, K, ⟨hKc, fun y hy => (hKs hy).2, fun {y} hy => ⟨fun h => (hw ⟨y, hy, h⟩).elim,
      fun h => (h3 y hy h).elim⟩, fun {y} => h2 y⟩, hK, fun p hp hp' => (h3 p hp hp').elim⟩

variable [IsManifold 𝓘(ℂ) ω v.Domain]

/-- Cut-offs with support in a neighbourhood. -/
theorem exists_cutoff_eq_one {C K : Set v.Domain} (hC : IsClosed C) (hK : C ⊆ interior K) :
    ∃ ρ : v.Domain → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ z ∉ K, ρ z = 0) ∧
      ∀ᶠ z in 𝓝ˢ C, ρ z = 1 := by
  obtain ⟨ρ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, ℂ) hC hK
  exact ⟨ρ, ρ.contMDiff, h0, h1⟩

/-- **Compactness** on a punctured surface. -/
theorem isRellich_testSpace (hX : IsSurfaceField v σ l X) :
    (testSpace hX).IsRellich (𝓝ˢ (v.punctures : Set v.Domain)) := by
  refine TestSpace.isRellich_of_equicontinuous 𝓘(ℝ, ℂ) (π := id) (V := v.interior) isOpen_punctured
    (fun ρ hρ _ hs c => ⟨?_, fun p hp => ?_⟩) (fun z hz ε hε => ?_) fun K hK => ?_
  · exact (contDiff_id.mul contDiff_const).comp_contMDiff
      (ofRealCLM.contDiff.comp_contMDiff hρ) |>.contMDiffOn
  · filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hs h hp] with y hy
    have h : (ρ y : ℂ) * c = 0 := by rw [hy, Pi.zero_apply, ofReal_zero, zero_mul]
    exact h
  · obtain ⟨w, K, hK, hKz, -⟩ := exists_isTube z
    obtain ⟨ρ, hρ, hs, h1⟩ := exists_cutoff_eq_one (isClosed_singleton (x := z))
      (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 hKz))
    rw [nhdsSet_singleton] at h1
    have hzK := mem_of_mem_nhds hKz
    have hw := (hK.eq_iff hzK).not.2 hz
    set T := hK.cut hX hρ hs
    have h2 := tubePoint_tubeCoordinate (hK.subset hzK) hw
    have h3 := annulus_tubeCoordinate hw
    set q := tubeCoordinate z w z
    have h4 : annulus w (q.1 + q.2 * I) ∈ (chartAt ℂ z).target :=
      h3.symm ▸ (chartAt ℂ z).map_source (hK.subset hzK)
    have hi : tubePoint z w q ∈ v.interior := h2.symm ▸ hz
    obtain ⟨Φ, hΦ, hΦc, hΦi⟩ := (isCoordinate_tube hX z w).exists_inverse ⟨h4, hi⟩
    rw [show ((chartAt ℂ z).symm ∘ annulus w) (q.1 + q.2 * I) = z from h2] at hΦ hΦc hΦi
    obtain ⟨δ, hδ, h5⟩ := exists_forall_dist_lt_cylinderSpace q
      (show 0 < ε / (‖T.onFields‖ + 1) by positivity)
    have h6 (W : (testSpace hX).fields) (q' : ℝ × ℝ)
        (h : annulus w (q'.1 + q'.2 * I) ∈ (chartAt ℂ z).target) (h' : ρ (tubePoint z w q') = 1) :
        (T.onFields W).1.1 q' = W.1.1 (tubePoint z w q') := by
      have h7 : tubeLift z w (fun z => ρ z) q' = 1 :=
        (tubeLift_of_mem h).trans (by rw [h', ofReal_one])
      exact (congrArg (· * _) h7).trans (one_mul _)
    refine ⟨z, ?_⟩
    have h7 : Tendsto Φ (𝓝 z) (𝓝 (q.1 + q.2 * I)) := by
      have h8 := hΦc.continuousAt.tendsto
      rwa [hΦ] at h8
    have h8 : ∀ᶠ y in 𝓝 z, tubePoint z w (equivRealProdCLM (Φ y)) = y := by
      filter_upwards [hΦi] with y hy
      have h9 : ((equivRealProdCLM (Φ y)).1 + (equivRealProdCLM (Φ y)).2 * I : ℂ) = Φ y :=
        re_add_im _
      rw [tubePoint, h9]
      exact hy
    have h9 : Tendsto (fun y => equivRealProdCLM (Φ y)) (𝓝 z) (𝓝 q) := by
      have h9 : equivRealProdCLM (q.1 + q.2 * I : ℂ) = q := Prod.ext (by simp) (by simp)
      exact h9 ▸ (equivRealProdCLM.continuous.tendsto _).comp h7
    filter_upwards [h1, h8, h9.eventually (Metric.ball_mem_nhds q hδ), h9.eventually
      ((tendsto_annulus w q).eventually ((chartAt ℂ z).open_target.mem_nhds h4))]
      with y hy1 hy2 hy3 hy4 y' hy' W
    obtain rfl : y' = y := hy'
    have h10 := h5 _ hy3 (T.onFields W)
    rw [h6 W _ hy4 (hy2.symm ▸ hy1), h6 W q h4 (h2.symm ▸ h1.self_of_nhds), hy2, h2] at h10
    refine h10.trans ((mul_le_mul_of_nonneg_left (T.onFields.le_opNorm W) (by positivity)).trans ?_)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg W)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg T.onFields]
  · obtain ⟨U, hU, hpU, hUK⟩ := mem_nhdsSet_iff_exists.1 hK
    exact ⟨Uᶜ, hU.isClosed_compl.isCompact, compl_subset_compl.2 hpU, fun x hx h => hUK h hx⟩

end FarFloer.Taubes
