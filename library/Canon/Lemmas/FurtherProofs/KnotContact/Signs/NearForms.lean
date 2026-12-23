/-
Equations that read values along maps near a marked disc.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Normalise
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Building
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.SignedDisc

/-!
# Equations along near maps

The equations of a marked disc read fields along all near maps, in its charts.  When maps converge
to the disc, so do these equations.

## Main results

* `KnotContact.Gluing.MarkedDisc.exists_readForm`: the equations as sums over points.
* `KnotContact.Gluing.MarkedDisc.eventually_isNearForm`,
  `KnotContact.Gluing.MarkedDisc.tendsto_value`: those along near maps, and their values.

Role: lemma.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact.Gluing.MarkedDisc

open Compactness (Target IsFamily)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {k n : ℕ} {D : MarkedDisc k n}
  {G : FramedTarget} {α : Type*} {l : Filter α}

/-- The equations of a marked disc as sums over points. -/
theorem exists_readForm (D : MarkedDisc k n) (G : FramedTarget) :
    ∃ f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ), (∀ j z, f j z = (D.form j z).comp
      ((complexFrame D.target.acs (D.map z)).inverse.comp (G.frame (D.map z)))) ∧
        ∀ j ξ, D.read G j ξ = (f j).sum fun z ℓ => ℓ (ξ z) := by
  refine ⟨fun j => .onFinset (D.form j).support (fun z => (D.form j z).comp
    ((complexFrame D.target.acs (D.map z)).inverse.comp (G.frame (D.map z)))) fun z hz =>
      Finsupp.mem_support_iff.2 fun h => hz (by rw [h, ContinuousLinearMap.zero_comp]),
    fun j z => rfl, fun j ξ => Eq.symm ?_⟩
  exact Finsupp.onFinset_sum _ fun z => rfl

/-- Vectors in the charts along a marked disc are small when they give near points. -/
theorem exists_norm_le_mul (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N) (hD : D.target ∈ 𝒯)
    (h0 : ∀ z ∈ D.readPoints, (D.map z).2 ≠ 0) : ∃ ρ > 0, ∃ M : ℝ, ∀ z ∈ D.readPoints, ∀ v,
      ‖v‖ ≤ ρ → ‖v‖ ≤ M * ‖nearby N D.target.acs (D.map z) v - D.map z‖ := by
  have h1 : ∀ᶠ M in atTop, ∀ z ∈ D.readPoints, ∀ᶠ v in 𝓝 (0 : Vec),
      ‖v‖ ≤ M * ‖nearby N D.target.acs (D.map z) v - D.map z‖ :=
    (eventually_all_finset _).2 fun z hz => by
      obtain ⟨M, -, hM⟩ := exists_eventually_nearby h𝒯 hN hD (h0 z hz) one_pos
      filter_upwards [eventually_ge_atTop M] with M' hM'
      filter_upwards [hM] with v hv
      exact hv.2.2.2.trans (by gcongr)
  obtain ⟨M, hM⟩ := h1.exists
  obtain ⟨ρ, hρ, h2⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((eventually_all_finset _).2 hM)
  exact ⟨ρ, hρ, M, fun z hz v hv => h2 (mem_closedBall_zero_iff.2 hv) z hz⟩

section Near

variable (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N) (hD : D.target ∈ 𝒯) (hG : G.IsComplex)
  (h0 : ∀ z ∈ D.readPoints, (D.map z).2 ≠ 0) {v : α → ℂ → Vec} {w : α → ℂ → Phase}
  (hv : ∀ z ∈ D.readPoints, Tendsto (fun a => v a z) l (𝓝 0))
  (hw : ∀ z ∈ D.readPoints, Tendsto (fun a => w a z) l (𝓝 (D.map z)))

include h𝒯 hN hD hG h0 hv hw

/-- The coefficients of the equations along near maps. -/
theorem tendsto_form_comp {z : ℂ} (hz : z ∈ D.readPoints) (ℓ : Vec →L[ℝ] ℝ) :
    Tendsto (fun a => ℓ.comp ((fderiv ℝ (nearby N D.target.acs (D.map z)) (v a z)).inverse.comp
      (G.frame (w a z)))) l
        (𝓝 (ℓ.comp ((complexFrame D.target.acs (D.map z)).inverse.comp (G.frame (D.map z))))) := by
  have h2 := (contDiffAt_nearby_zero h𝒯 hN hD (h0 z hz)).continuousAt_fderiv (by simp)
  have h3 := hasFDerivAt_nearby_zero (J := D.target.acs) hN.contDiffOn (h0 z hz)
  have h4 : Tendsto (fun a => (fderiv ℝ (nearby N D.target.acs (D.map z)) (v a z)).inverse) l
      (𝓝 (complexFrame D.target.acs (D.map z)).inverse) :=
    (isInvertible_complexFrame h𝒯 hD (h0 z hz)).contDiffAt_map_inverse (n := 0)
      |>.continuousAt.tendsto.comp (h3.fderiv ▸ h2.tendsto.comp (hv z hz))
  have h5 := (hG.contDiffOn_frame.continuousOn.continuousAt
    ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds (h0 z hz))).tendsto.comp (hw z hz)
  have h6 := (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := Vec) (F := Phase)
    (G := Vec)).continuous.continuousAt.tendsto.comp (h4.prodMk_nhds h5)
  exact (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := Vec) (F := Vec)
    (G := ℝ)).continuous.continuousAt.tendsto.comp ((tendsto_const_nhds (x := ℓ)).prodMk_nhds h6)

/-- The values of the equations on convergent fields along near maps. -/
theorem tendsto_value {ξ : α → ℂ → Vec} {ξ₀ : ℂ → Vec}
    (hξ : ∀ z ∈ D.readPoints, Tendsto (fun a => ξ a z) l (𝓝 (ξ₀ z))) (j : Fin n) :
    Tendsto (fun a => D.value N (v a) (fun z => G.frame (w a z) (ξ a z)) j) l
      (𝓝 (D.read G j ξ₀)) :=
  tendsto_finsetSum _ fun z hz => by
    have hz' := mem_readPoints.2 ⟨j, hz⟩
    exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Vec)
      (F := ℝ)).continuous.continuousAt.tendsto.comp
        ((tendsto_form_comp h𝒯 hN hD hG h0 hv hw hz' (D.form j z)).prodMk_nhds (hξ z hz'))

/-- **The equations along near maps** are near those of the disc. -/
theorem eventually_isNearForm {f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)}
    (hf : ∀ j z, f j z = (D.form j z).comp
      ((complexFrame D.target.acs (D.map z)).inverse.comp (G.frame (D.map z)))) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ a in l, ∀ j (y lam : ℝ), IsNearForm η (f j) y lam fun ξ =>
      D.value N (v a) (fun z => G.frame (w a z) (ξ (y + lam * z))) j := by
  have h2 : ∀ᶠ a in l, ∀ j, ∀ z ∈ (D.form j).support, ‖(D.form j z).comp
      ((fderiv ℝ (nearby N D.target.acs (D.map z)) (v a z)).inverse.comp (G.frame (w a z))) -
        f j z‖ ≤ η := eventually_all.2 fun j => (eventually_all_finset _).2 fun z hz => by
    have h1 := tendsto_form_comp h𝒯 hN hD hG h0 hv hw (mem_readPoints.2 ⟨j, hz⟩) (D.form j z)
    rw [← hf] at h1
    exact (h1.eventually (Metric.ball_mem_nhds _ hη)).mono fun a ha => (mem_ball_iff_norm.1 ha).le
  filter_upwards [h2] with a ha j y lam
  have h3 : ∀ z, (D.form j z).comp ((fderiv ℝ (nearby N D.target.acs (D.map z))
      (v a z)).inverse.comp (G.frame (w a z))) ≠ 0 → z ∈ (D.form j).support := fun z hz =>
    Finsupp.mem_support_iff.2 fun h => hz (by rw [h, ContinuousLinearMap.zero_comp])
  refine ⟨.onFinset (D.form j).support (fun z => (D.form j z).comp
    ((fderiv ℝ (nearby N D.target.acs (D.map z)) (v a z)).inverse.comp (G.frame (w a z)))) h3,
      fun z hz => ?_, fun z => ?_, fun ξ => Eq.symm ?_⟩
  · have hz := h3 z (Finsupp.mem_support_iff.1 hz)
    have h4 := h0 z (mem_readPoints.2 ⟨j, hz⟩)
    refine Finsupp.mem_support_iff.2 fun h5 => Finsupp.mem_support_iff.1 hz ?_
    rw [hf] at h5
    ext y
    obtain ⟨e, he⟩ := (isInvertible_complexFrame h𝒯 hD h4).inverse
    obtain ⟨ζ, hζ⟩ := (hG.bijective _ h4).2 (e.symm y)
    have h6 := DFunLike.congr_fun h5 ζ
    simpa [← he, hζ] using h6
  · by_cases hz : z ∈ (D.form j).support
    · exact ha j z hz
    · have h4 : D.form j z = 0 := Finsupp.notMem_support_iff.1 hz
      simpa [hf, h4] using hη.le
  · exact Finsupp.onFinset_sum _ fun z => rfl

end Near

end KnotContact.Gluing.MarkedDisc

end
