/-
The deformed representation of a group of Möbius transformations.
-/
import Canon.Lemmas.Hyperbolic.SphereMoebiusAction
import Canon.Lemmas.Kleinian.Deformation.Invariance

/-!
# Quasiconformal deformation of a group

If a coefficient is invariant under a group `G ≤ PSL(2, ℂ)`, its normalised solution `f` conjugates
`G` to a group of Möbius transformations: an injective homomorphism, with discrete image when `G`
is discrete, because the images of `0`, `1`, `∞` control the distance from the identity.

## Main results

* `Kleinian.Deformation.sphereMoebius_injective`: the action on the sphere is faithful.
* `Kleinian.Deformation.tendsto_one_of_three`: convergence to the identity from three points.
* `Kleinian.Deformation.exists_deformedRepresentation`: the representation.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups
open StableMappingClass.Moduli MeasurableRiemann

namespace Kleinian.Deformation

/-- A matrix and its negative have the same class. -/
theorem coe_neg_eq (g : SL(2, ℂ)) :
    ((-g : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := by
  refine QuotientGroup.eq.2 (Matrix.SpecialLinearGroup.mem_center_iff.2 ⟨-1, by simp, ?_⟩)
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Matrices with the same action have the same class. -/
theorem coe_eq_of_moebiusAtInfinity_eq {g h : SL(2, ℂ)}
    (e : ∀ p, moebiusAtInfinity g p = moebiusAtInfinity h p) :
    (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = h := by
  rcases eq_or_eq_neg_of_moebiusAtInfinity_eq e with rfl | rfl
  · rfl
  · exact coe_neg_eq h

/-- `PSL(2, ℂ)` acts faithfully on the sphere. -/
theorem sphereMoebius_injective : Injective Hyperbolic.sphereMoebius := fun a b hab => by
  induction a using QuotientGroup.induction_on with | _ g => ?_
  induction b using QuotientGroup.induction_on with | _ h => ?_
  exact coe_eq_of_moebiusAtInfinity_eq fun p => by rw [← sphereMoebius_mk, hab, sphereMoebius_mk]

/-- The orbit maps of `PSL(2, ℂ)` on the sphere are continuous. -/
theorem continuous_sphereMoebius_apply (x : OnePoint ℂ) :
    Continuous fun a => Hyperbolic.sphereMoebius a x :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (OnePoint.continuous_sl_smul_left x)

/-- **Three points control the identity.** -/
theorem tendsto_one_of_three {α : Type*} {l : Filter α}
    {q : α → Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h0 : Tendsto (fun i => Hyperbolic.sphereMoebius (q i) ((0 : ℂ) : OnePoint ℂ)) l
      (𝓝 ((0 : ℂ) : OnePoint ℂ)))
    (h1 : Tendsto (fun i => Hyperbolic.sphereMoebius (q i) ((1 : ℂ) : OnePoint ℂ)) l
      (𝓝 ((1 : ℂ) : OnePoint ℂ)))
    (hinf : Tendsto (fun i => Hyperbolic.sphereMoebius (q i) OnePoint.infty) l
      (𝓝 OnePoint.infty)) :
    Tendsto q l (𝓝 1) := by
  classical
  set g : α → SL(2, ℂ) := fun i => if 0 ≤ ((q i).out 1 1).re then (q i).out else -(q i).out
  have hgq : ∀ i, (g i : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = q i := fun i => by
    simp only [g]
    split_ifs
    · exact QuotientGroup.out_eq' _
    · rw [coe_neg_eq]
      exact QuotientGroup.out_eq' _
  have hre : ∀ i, 0 ≤ (g i 1 1).re := fun i => by
    simp only [g]
    split_ifs with h
    · exact h
    · simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, neg_re]
      linarith [not_le.1 h]
  simp only [← hgq, sphereMoebius_mk] at h0 h1 hinf
  have key : ∀ (z : ℂ), Tendsto (fun i => moebiusAtInfinity (g i) (z : OnePoint ℂ)) l
      (𝓝 (z : OnePoint ℂ)) →
      (∀ᶠ i in l, g i 1 0 * z + g i 1 1 ≠ 0) ∧
        Tendsto (fun i => moebiusMap (g i) z) l (𝓝 z) := fun z hz => by
    have hne := (hz.eventually_ne (OnePoint.coe_ne_infty z)).mono
      fun i hi => denom_ne_zero_of_ne_infty hi
    exact ⟨hne, OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff.2
      (hz.congr' (hne.mono fun i hi => moebiusAtInfinity_coe_of_ne hi))⟩
  obtain ⟨hd0, hβ⟩ := key 0 h0
  obtain ⟨hd1, hv⟩ := key 1 h1
  simp only [mul_zero, zero_add, mul_one] at hd0 hd1
  simp only [moebiusMap, mul_zero, zero_add, mul_one] at hβ hv
  have hγ : (∀ᶠ i in l, g i 0 0 ≠ 0) ∧ Tendsto (fun i => g i 1 0 / g i 0 0) l (𝓝 0) := by
    have hbig : ∀ R : ℝ, 0 < R → ∀ᶠ i in l,
        g i 0 0 ≠ 0 ∧ ‖g i 1 0 / g i 0 0‖ ≤ R⁻¹ := fun R hR => by
      filter_upwards [hinf.eventually_mem (insert_infty_mem_nhds R)] with i hi
      change moebiusAtInfinity (g i) _ ∈ _ at hi
      rw [moebiusAtInfinity_infty] at hi
      by_cases hc : g i 1 0 = 0
      · refine ⟨fun ha => ?_, by simp [hc, hR.le]⟩
        have hdet := det_entries (g i)
        simp [ha, hc] at hdet
      · rw [if_neg hc] at hi
        obtain ⟨w, hw, he⟩ := hi.resolve_left (OnePoint.coe_ne_infty _)
        rw [OnePoint.coe_injective he, mem_ofPred_eq, norm_div] at hw
        have hpos : 0 < ‖g i 0 0‖ / ‖g i 1 0‖ := hR.trans hw
        refine ⟨fun ha => by simp [ha] at hpos, ?_⟩
        rw [norm_div, ← inv_div]
        exact inv_anti₀ hR hw.le
    refine ⟨(hbig 1 one_pos).mono fun i hi => hi.1,
      Metric.tendsto_nhds.2 fun ε hε => ?_⟩
    filter_upwards [hbig (2 / ε) (by positivity)] with i hi
    rw [dist_zero_right]
    refine hi.2.trans_lt ?_
    rw [inv_div]
    linarith
  have hr : Tendsto (fun i => g i 0 0 / g i 1 1) l (𝓝 1) := by
    have h : Tendsto (fun i => ((g i 0 0 + g i 0 1) / (g i 1 0 + g i 1 1) - g i 0 1 / g i 1 1) /
        (1 - (g i 0 0 + g i 0 1) / (g i 1 0 + g i 1 1) * (g i 1 0 / g i 0 0))) l (𝓝 1) := by
      have := (hv.sub hβ).div ((hv.mul hγ.2).const_sub 1) (by simp)
      simpa [Pi.div_def, Pi.sub_def] using this
    refine h.congr' ?_
    filter_upwards [hd0, hd1, hγ.1] with i h0' h1' ha
    rw [div_eq_iff]
    · field_simp
      ring
    · intro hz
      have hdet := det_entries (g i)
      field_simp at hz
      refine one_ne_zero (hdet.symm.trans ?_)
      linear_combination hz
  have hd : Tendsto (fun i => g i 1 1) l (𝓝 1) := by
    have hsq : Tendsto (fun i => g i 1 1 ^ 2) l (𝓝 1) := by
      have h : Tendsto (fun i => (g i 0 0 / g i 1 1 *
          (1 - g i 0 1 / g i 1 1 * (g i 1 0 / g i 0 0)))⁻¹) l (𝓝 1) := by
        simpa using (hr.mul ((hβ.mul hγ.2).const_sub 1)).inv₀ (by simp)
      refine h.congr' ?_
      filter_upwards [hd0, hγ.1] with i h0' ha
      refine inv_eq_of_mul_eq_one_right ?_
      field_simp
      linear_combination det_entries (g i)
    rw [tendsto_iff_norm_sub_tendsto_zero] at hsq ⊢
    refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) hsq
    rw [show g i 1 1 ^ 2 - 1 = (g i 1 1 - 1) * (g i 1 1 + 1) by ring, norm_mul]
    refine le_mul_of_one_le_right (norm_nonneg _) ((le_trans ?_ (re_le_norm _)))
    simp only [add_re, one_re]
    linarith [hre i]
  have ha : Tendsto (fun i => g i 0 0) l (𝓝 1) := by
    refine (show Tendsto (fun i => g i 0 0 / g i 1 1 * g i 1 1) l (𝓝 1) by
      simpa using hr.mul hd).congr'
      (hd0.mono fun i h => div_mul_cancel₀ _ h)
  have hb : Tendsto (fun i => g i 0 1) l (𝓝 0) :=
    (show Tendsto (fun i => g i 0 1 / g i 1 1 * g i 1 1) l (𝓝 0) by
      simpa using hβ.mul hd).congr'
      (hd0.mono fun i h => div_mul_cancel₀ _ h)
  have hc : Tendsto (fun i => g i 1 0) l (𝓝 0) :=
    (show Tendsto (fun i => g i 1 0 / g i 0 0 * g i 0 0) l (𝓝 0) by
      simpa using hγ.2.mul ha).congr'
      (hγ.1.mono fun i h => div_mul_cancel₀ _ h)
  have hg : Tendsto g l (𝓝 1) := by
    refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_)
    fin_cases i <;> fin_cases j <;> simpa
  exact ((QuotientGroup.continuous_mk.tendsto (1 : SL(2, ℂ))).comp hg).congr hgq

/-- **The deformed representation.** -/
theorem exists_deformedRepresentation {k : ℝ} (h₀ : 0 ≤ k) (h₁ : k < 1) {μ p q : ℂ → ℂ}
    (hμ : AEStronglyMeasurable μ) (hb : ∀ᵐ z, ‖μ z‖ ≤ k)
    (G : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ))
    (hinv : ∀ g : SL(2, ℂ), (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ G →
      μ =ᵐ[volume] beltramiPullback g μ)
    {f : ℂ ≃ₜ ℂ} (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hf : HasWeakWirtinger f p q)
    (hq : ∀ᵐ z, q z = μ z * p z) :
    ∃ ρ : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ, Injective ρ ∧
      (∀ (a : G) (x : OnePoint ℂ), f.onePointCongr (Hyperbolic.sphereMoebius a x) =
        Hyperbolic.sphereMoebius (ρ a) (f.onePointCongr x)) ∧
      (DiscreteTopology G → DiscreteTopology ρ.range) := by
  have hex : ∀ a : G, ∃ b, ∀ x, f.onePointCongr (Hyperbolic.sphereMoebius a x) =
      Hyperbolic.sphereMoebius b (f.onePointCongr x) := by
    rintro ⟨a, ha⟩
    induction a using QuotientGroup.induction_on with | _ g => ?_
    obtain ⟨M, hM⟩ := exists_moebius_conj_of_invariant h₀ h₁ hμ hb g (hinv g ha) hf0 hf1 hf hq
    exact ⟨M, fun x => by simpa only [sphereMoebius_mk] using hM x⟩
  choose ρ hρ using hex
  have hmul : ∀ a b, ρ (a * b) = ρ a * ρ b := fun a b => by
    refine sphereMoebius_injective (Equiv.ext fun y => ?_)
    obtain ⟨x, rfl⟩ := f.onePointCongr.surjective y
    rw [← hρ, map_mul, Subgroup.coe_mul, map_mul, Equiv.Perm.mul_apply, hρ, hρ,
      Equiv.Perm.mul_apply]
  let R : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ := MonoidHom.mk' ρ hmul
  have hR : Injective R := fun a b hab => by
    refine Subtype.ext (sphereMoebius_injective (Equiv.ext fun x => ?_))
    exact f.onePointCongr.injective (by rw [hρ, hρ]; exact congrArg (fun c =>
      Hyperbolic.sphereMoebius c (f.onePointCongr x)) hab)
  refine ⟨R, hR, hρ, fun hdisc => ?_⟩
  have hlim : Tendsto (fun a : G => (a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ))
      (comap R (𝓝 1)) (𝓝 1) := by
    have key : ∀ x, Tendsto (fun a : G => Hyperbolic.sphereMoebius a x) (comap R (𝓝 1))
        (𝓝 x) := fun x => by
      have h := ((continuous_sphereMoebius_apply (f.onePointCongr x)).tendsto 1).comp
        (tendsto_comap (f := R))
      rw [map_one, Equiv.Perm.one_apply] at h
      have h2 := (f.onePointCongr.symm.continuous.tendsto _).comp h
      rw [f.onePointCongr.symm_apply_apply] at h2
      refine h2.congr fun a => ?_
      simp only [comp_apply]
      rw [show R a = ρ a from rfl, ← hρ, f.onePointCongr.symm_apply_apply]
    exact tendsto_one_of_three (key _) (key _) (key _)
  obtain ⟨U, hU, hUG⟩ := (discreteTopology_iff_isOpen_singleton_one.1 hdisc) |>
    isOpen_induced_iff.1
  have h1U : (1 : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ U := by
    have : (1 : G) ∈ Subtype.val ⁻¹' U := hUG.symm ▸ mem_singleton 1
    exact this
  obtain ⟨W, hW, hWU⟩ := mem_comap.1 (hlim (hU.mem_nhds h1U))
  obtain ⟨W', hW'W, hW'o, h1W'⟩ := mem_nhds_iff.1 hW
  refine discreteTopology_iff_isOpen_singleton_one.2 (isOpen_induced_iff.2 ⟨W', hW'o, ?_⟩)
  refine Subset.antisymm ?_ (by rintro _ rfl; exact h1W')
  rintro ⟨_, a, rfl⟩ ha
  have haU : a ∈ Subtype.val ⁻¹' U := hWU (hW'W ha)
  rw [hUG, mem_singleton_iff] at haU
  subst haU
  exact Subtype.ext (map_one R)

end Kleinian.Deformation
