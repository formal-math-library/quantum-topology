/-
Charts of quasidiscs.
-/
import Canon.Lemmas.Kleinian.Deformation.Reversing
import Canon.Lemmas.Kleinian.Teichmueller.Quasidisc
import Canon.Lemmas.Kleinian.Uniformisation.Uniformised.Symmetric
import Canon.Lemmas.MeasurableRiemannMapping.Orientation

/-!
# Existence of charts of quasidiscs

A Möbius image of the image of the upper half plane under a normalised quasiconformal map has a
chart: the solution `w` of the coefficient on the upper half plane reflected in the real line
preserves that half plane, and composed with its inverse the map becomes conformal there.  So
quasidiscs go to quasidiscs under normalised quasiconformal maps and Möbius transformations.

## Main results

* `Kleinian.Teichmueller.exists_symmetric_straightening`: the symmetric straightening.
* `Kleinian.Teichmueller.exists_straightened`: the straightened map.
* `Kleinian.Teichmueller.nonempty_quasidiscChart`: the chart.
* `Kleinian.Teichmueller.QuasidiscChart.nonempty_image`: images under quasiconformal maps.
* `Kleinian.Teichmueller.QuasidiscChart.nonempty_moebiusMap_image`: Möbius images.
-/

open Complex Filter Function Hyperbolic MeasureTheory Metric Set Topology
open StableMappingClass.Moduli MeasurableRiemann Kleinian.Deformation
open scoped ComplexConjugate MatrixGroups OnePoint

noncomputable section

namespace Kleinian.Teichmueller

variable {k : ℝ} {F R : ℂ ≃ₜ ℂ} {U : Set ℂ}

/-- A normalised quasiconformal map has local degree one everywhere. -/
theorem isOrientationPreservingAt_of_isNormalisedQC (h₀ : 0 ≤ k) (h₁ : k < 1)
    (hF : IsNormalisedQC k F) (x : ℂ) : IsOrientationPreservingAt F x := by
  choose e he hne using fun n : ℕ =>
    hF.exists_isNormalised_near h₀ h₁ n (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  refine isOrientationPreservingAt_of_tendstoUniformlyOn_closedBall (F := fun n => ⇑(e n))
    (l := atTop) F.continuous F.injective (Eventually.of_forall fun n =>
      ⟨(he n).contDiff.differentiable one_ne_zero, (e n).injective, fun z => ?_⟩)
    (fun T => Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_) x
  · have := (he n).det_pos h₁ z
    rw [det_fderiv] at this
    linarith
  · filter_upwards [eventually_ge_atTop ⌈T⌉₊,
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)]
      with n hn hn' z hz
    rw [dist_comm, dist_eq_norm]
    exact (hne n z ((mem_closedBall_zero_iff.1 hz).trans
      ((Nat.le_ceil T).trans (Nat.cast_le.2 hn)))).1.trans_lt hn'

/-- A normalised solution of a coefficient symmetric in the real line commutes with
conjugation. -/
theorem commute_conj_of_symmetric_coefficient (h₀ : 0 ≤ k) (h₁ : k < 1) {σ p : ℂ → ℂ}
    (hm : AEStronglyMeasurable σ volume) (hb : ∀ᵐ z, ‖σ z‖ ≤ k)
    (hsymm : ∀ᵐ z, conj (σ (conj z)) = σ z) (h0 : F 0 = 0) (h1 : F 1 = 1)
    (hp : HasWeakWirtinger F p fun z => σ z * p z) (z : ℂ) : F (conj z) = conj (F z) := by
  set F' := conjLIE.toHomeomorph.trans (F.trans conjLIE.toHomeomorph)
  have hF' : ∀ w, F' w = conj (F (conj w)) := fun w => rfl
  have he : F' = F := eq_of_coefficient h₀ h₁ hm hb (by simp [hF', h0]) (by simp [hF', h1])
    (hasWeakWirtinger_conj_conj hp)
    (hsymm.mono fun w hw => show conj (σ (conj w) * p (conj w)) = σ w * conj (p (conj w)) by
      rw [map_mul, hw])
    h0 h1 hp (ae_of_all _ fun _ => rfl)
  have h := hF' z
  rw [he] at h
  rw [h, conj_conj]

/-- **Symmetric straightening.**  A normalised quasiconformal map is conformal on the upper half
plane after one that commutes with conjugation and preserves that half plane. -/
theorem exists_symmetric_straightening (h₀ : 0 ≤ k) (h₁ : k < 1) (hR : IsNormalisedQC k R) :
    ∃ w : ℂ ≃ₜ ℂ, IsNormalisedQC k w ∧ (∀ z, w (conj z) = conj (w z)) ∧
      w '' {z | 0 < z.im} = {z | 0 < z.im} ∧
      DifferentiableOn ℂ (fun z => R (w.symm z)) {z | 0 < z.im} := by
  obtain ⟨ρ, p, hρm, hρb, hp⟩ := hR.exists_coefficient
  have hH : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  set σ := Uniformisation.symmetricExtension ρ
  have hq := measurePreserving_conj.quasiMeasurePreserving
  have hσm : AEStronglyMeasurable σ volume :=
    hρm.restrict.piecewise (s := {z : ℂ | 0 < z.im}) hH.measurableSet
      (continuous_conj.comp_aestronglyMeasurable
        (hρm.comp_quasiMeasurePreserving hq)).restrict
  have hσb : ∀ᵐ z, ‖σ z‖ ≤ k := by
    filter_upwards [hρb, hq.ae hρb] with z hz hz'
    simp only [σ, Uniformisation.symmetricExtension]
    split_ifs
    · exact hz
    · rwa [norm_conj]
  have hsymm : ∀ᵐ z, conj (σ (conj z)) = σ z := by
    filter_upwards [Uniformisation.ae_mem_offLine] with z hz
    rw [show σ (conj z) = Uniformisation.symmetricExtension ρ (conj z) from rfl,
      Uniformisation.symmetricExtension_conj ρ hz, conj_conj]
  obtain ⟨w, a, w0, w1, hw⟩ := exists_solution h₀ h₁ hσm hσb
  have hwqc : IsNormalisedQC k w := ⟨w0, w1, σ, a, hσm, hσb, hw⟩
  have hc := commute_conj_of_symmetric_coefficient h₀ h₁ hσm hσb hsymm w0 w1 hw
  have hiff := Uniformisation.im_pos_iff_of_commute_conj hc w0 w1
    (isOrientationPreservingAt_of_isNormalisedQC h₀ h₁ hwqc 0)
  have him : w '' {z | 0 < z.im} = {z | 0 < z.im} := by
    ext z
    refine ⟨?_, fun hz => ⟨w.symm z, ?_, w.apply_symm_apply z⟩⟩
    · rintro ⟨u, hu, rfl⟩
      exact (hiff u).2 hu
    · exact (hiff _).1 (by rwa [w.apply_symm_apply])
  refine ⟨w, hwqc, hc, him, ?_⟩
  have h := differentiableOn_symm_trans h₀ h₁ hσm hσb hρm hρb w0 w1 hw hR.map_zero hR.map_one hp
    hH (ae_of_all _ fun z (hz : 0 < z.im) => by
      simp [σ, Uniformisation.symmetricExtension, hz])
  rwa [him] at h

/-- **Straightening.**  A normalised quasiconformal map has the same image of the upper half
plane as one that is conformal there. -/
theorem exists_straightened (h₀ : 0 ≤ k) (h₁ : k < 1) (hR : IsNormalisedQC k R) :
    ∃ (K : ℝ) (Q : ℂ ≃ₜ ℂ), 0 ≤ K ∧ K < 1 ∧ IsNormalisedQC K Q ∧
      DifferentiableOn ℂ Q {z | 0 < z.im} ∧ Q '' {z | 0 < z.im} = R '' {z | 0 < z.im} := by
  obtain ⟨w, hwqc, -, him, hd⟩ := exists_symmetric_straightening h₀ h₁ hR
  obtain ⟨hK0, hK1⟩ := composedBound_nonneg_lt_one h₀ h₁ h₀ h₁
  refine ⟨_, w.symm.trans R, hK0, hK1, (hwqc.symm h₀ h₁).trans hR h₀ h₁ h₀ h₁, hd, ?_⟩
  conv_lhs => rw [← him]
  simp [Set.image_image]

/-- **Charts exist**: a Möbius image of the image of the upper half plane under a normalised
quasiconformal map has a chart, if it lies in the plane. -/
theorem nonempty_quasidiscChart (h₀ : 0 ≤ k) (h₁ : k < 1) (hR : IsNormalisedQC k R)
    (m : SL(2, ℂ))
    (hU : (fun z : ℂ => moebiusAtInfinity m (R z : OnePoint ℂ)) '' {z | 0 < z.im} = (↑) '' U) :
    Nonempty (QuasidiscChart U) := by
  obtain ⟨K, Q, hK0, hK1, hQ, hQd, hQi⟩ := exists_straightened h₀ h₁ hR
  have hU' : (fun z : ℂ => moebiusAtInfinity m (Q z : OnePoint ℂ)) '' {z | 0 < z.im} = (↑) '' U := by
    rw [← hU, ← Set.image_image (fun u : ℂ => moebiusAtInfinity m (u : OnePoint ℂ)) Q, hQi,
      Set.image_image]
  have key : ∀ z : ℂ, 0 < z.im → m 1 0 * Q z + m 1 1 ≠ 0 ∧ moebiusMap m (Q z) ∈ U := fun z hz => by
    obtain ⟨u, hu, he⟩ := hU'.subset (mem_image_of_mem _ hz)
    have hd := denom_ne_zero_of_ne_infty (g := m) (z := Q z) (by rw [← he]; simp)
    refine ⟨hd, ?_⟩
    rw [moebiusAtInfinity_coe_of_ne hd, OnePoint.coe_eq_coe] at he
    rwa [← he]
  refine ⟨⟨K, Q, m, hK0, hK1, hQ, hQd, fun z hz => (key z hz).1, subset_antisymm ?_ fun u hu => ?_⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (key z hz).2
  · obtain ⟨z, hz, he⟩ := hU'.superset (mem_image_of_mem _ hu)
    simp only [moebiusAtInfinity_coe_of_ne (key z hz).1, OnePoint.coe_eq_coe] at he
    exact ⟨z, hz, he⟩

namespace QuasidiscChart

/-- The chart on the sphere. -/
theorem image_moebiusAtInfinity (c : QuasidiscChart U) :
    (fun z : ℂ => moebiusAtInfinity c.moebius (c.map z : OnePoint ℂ)) '' {z | 0 < z.im} =
      (↑) '' U := by
  conv_rhs => rw [← c.image_eq, Set.image_image]
  exact Set.image_congr fun z hz => moebiusAtInfinity_coe_of_ne (c.denom_ne_zero z hz)

/-- **The image of a quasidisc under a normalised quasiconformal map is one.** -/
theorem nonempty_image (c : QuasidiscChart U) (h₀ : 0 ≤ k) (h₁ : k < 1)
    (hF : IsNormalisedQC k F) : Nonempty (QuasidiscChart (F '' U)) := by
  obtain ⟨μ, p, hμm, hμb, hp⟩ := hF.exists_coefficient
  obtain ⟨G, a, G0, G1, hG⟩ := exists_solution h₀ h₁
    (aestronglyMeasurable_beltramiPullback c.moebius hμm)
    ((ae_comp_moebiusMap c.moebius hμb).mono fun z hz => norm_beltramiPullback_le z h₀ hz)
  obtain ⟨M, hM⟩ := exists_moebius_of_weakSolutions h₀ h₁ hμm hμb c.moebius (ae_eq_refl _)
    (aestronglyMeasurable_beltramiPullback c.moebius hμm) hF.map_zero hF.map_one hp
    (ae_of_all _ fun _ => rfl) G0 G1 hG (ae_of_all _ fun _ => rfl)
  obtain ⟨hK0, hK1⟩ := composedBound_nonneg_lt_one c.bound_nonneg c.bound_lt_one h₀ h₁
  have hGqc : IsNormalisedQC k G := ⟨G0, G1, _, a,
    aestronglyMeasurable_beltramiPullback c.moebius hμm,
    (ae_comp_moebiusMap c.moebius hμb).mono fun z hz => norm_beltramiPullback_le z h₀ hz, hG⟩
  refine nonempty_quasidiscChart hK0 hK1
    (c.isNormalisedQC.trans hGqc c.bound_nonneg c.bound_lt_one h₀ h₁) M⁻¹ ?_
  have h := c.image_moebiusAtInfinity
  rw [show ((↑) '' (F '' U) : Set (OnePoint ℂ)) = F.onePointCongr '' ((↑) '' U) by
    simp only [Set.image_image, onePointCongr_coe], ← h, Set.image_image]
  refine Set.image_congr fun z _ => ?_
  have hz := hM ((c.map z : ℂ) : OnePoint ℂ)
  rw [onePointCongr_coe] at hz
  show moebiusAtInfinity M⁻¹ ((G (c.map z) : ℂ) : OnePoint ℂ) = _
  rw [hz, moebiusAtInfinity_inv_apply]

/-- **The Möbius image of a quasidisc in the plane is one.** -/
theorem nonempty_moebiusMap_image (c : QuasidiscChart U) {g : SL(2, ℂ)}
    (hg : ∀ u ∈ U, g 1 0 * u + g 1 1 ≠ 0) : Nonempty (QuasidiscChart (moebiusMap g '' U)) := by
  refine nonempty_quasidiscChart c.bound_nonneg c.bound_lt_one c.isNormalisedQC (g * c.moebius) ?_
  simp only [moebiusAtInfinity_mul]
  rw [← Set.image_image (fun x => moebiusAtInfinity g x), c.image_moebiusAtInfinity,
    Set.image_image, Set.image_image]
  exact Set.image_congr fun u hu => moebiusAtInfinity_coe_of_ne (hg u hu)

end QuasidiscChart

end Kleinian.Teichmueller
