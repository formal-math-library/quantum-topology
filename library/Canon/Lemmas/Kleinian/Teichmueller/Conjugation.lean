/-
Quasiconformal maps conjugating Möbius transformations into Möbius transformations.
-/
import Canon.Lemmas.Kleinian.Deformation.Representation
import Canon.Lemmas.Kleinian.Teichmueller.Solution
import Canon.Lemmas.MeasurableRiemannMapping.AreaFormula

/-!
# Quasiconformal conjugacies between Möbius transformations

A normalised quasiconformal map conjugates a Möbius transformation `a` into a Möbius
transformation exactly when its coefficient is invariant under `a`.  Such conjugacies compose,
invert, and pass to limits.

## Main definitions

* `Kleinian.Teichmueller.Conjugates F a b`: `F ∘ a = b ∘ F` on the sphere.

## Main results

* `Kleinian.Teichmueller.Conjugates.coefficient_invariant`: the coefficient of a conjugacy is
  invariant.
* `Kleinian.Teichmueller.exists_conjugates_of_invariant`: the converse.
* `Kleinian.Teichmueller.exists_conjugates_of_tendsto`: limits of conjugacies are conjugacies.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Metric Set Topology
open scoped MatrixGroups OnePoint ComplexConjugate
open StableMappingClass.Moduli MeasurableRiemann Kleinian.Deformation

namespace Kleinian.Teichmueller

variable {a b b' c : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} {F F' H : ℂ ≃ₜ ℂ} {k : ℝ}
  {μ p : ℂ → ℂ}

/-- Three points determine a transformation. -/
theorem eq_of_three (h0 : sphereMoebius a ((0 : ℂ) : OnePoint ℂ) = sphereMoebius b (0 : ℂ))
    (h1 : sphereMoebius a ((1 : ℂ) : OnePoint ℂ) = sphereMoebius b (1 : ℂ))
    (hinf : sphereMoebius a ∞ = sphereMoebius b ∞) : a = b := by
  suffices b⁻¹ * a = 1 by rwa [inv_mul_eq_one, eq_comm] at this
  have key : ∀ x, sphereMoebius a x = sphereMoebius b x → sphereMoebius (b⁻¹ * a) x = x :=
    fun x hx => by rw [map_mul, Equiv.Perm.mul_apply, hx, map_inv, Equiv.Perm.coe_inv,
      Equiv.symm_apply_apply]
  have k0 := key _ h0
  have k1 := key _ h1
  have ki := key _ hinf
  revert k0 k1 ki
  induction b⁻¹ * a using QuotientGroup.induction_on with | _ g => ?_
  intro k0 k1 ki
  rcases eq_or_eq_neg_one_of_fixed k0 k1 ki with rfl | rfl
  · rfl
  · rw [coe_neg_eq, QuotientGroup.mk_one]

/-- `F` carries the transformation `a` to `b`: `F ∘ a = b ∘ F` on the sphere. -/
def Conjugates (F : ℂ ≃ₜ ℂ) (a b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) : Prop :=
  ∀ x : OnePoint ℂ, F.onePointCongr (sphereMoebius a x) = sphereMoebius b (F.onePointCongr x)

/-- The identity carries a transformation to itself. -/
theorem conjugates_refl (a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    Conjugates (Homeomorph.refl ℂ) a a := fun x => by
  have e : ∀ y, (Homeomorph.refl ℂ).onePointCongr y = y := fun y => by
    induction y using OnePoint.rec <;> rfl
  rw [e, e]

/-- The target is determined. -/
theorem Conjugates.unique (h : Conjugates F a b) (h' : Conjugates F a b') : b = b' :=
  sphereMoebius_injective <| Equiv.ext fun y => by
    obtain ⟨x, rfl⟩ := F.onePointCongr.surjective y
    rw [← h, ← h']

/-- Conjugacies compose. -/
theorem Conjugates.trans (h : Conjugates F a b) (h' : Conjugates H b c) :
    Conjugates (F.trans H) a c := fun x => by
  have e : ∀ y, (F.trans H).onePointCongr y = H.onePointCongr (F.onePointCongr y) := fun y => by
    induction y using OnePoint.rec <;> rfl
  rw [e, e, h, h']

/-- The inverse conjugacy. -/
theorem Conjugates.symm (h : Conjugates F a b) : Conjugates F.symm b a := fun y => by
  obtain ⟨x, rfl⟩ := F.onePointCongr.surjective y
  have e : ∀ z, F.symm.onePointCongr (F.onePointCongr z) = z := fun z => by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z => simp
  rw [← h, e, e]

/-- The pullback of a measurable coefficient is measurable. -/
theorem aestronglyMeasurable_beltramiPullback (g : SL(2, ℂ)) {μ : ℂ → ℂ}
    (hμ : AEStronglyMeasurable μ volume) :
    AEStronglyMeasurable (beltramiPullback g μ) volume := by
  refine AEStronglyMeasurable.mul ?_ (Measurable.aestronglyMeasurable ?_)
  · obtain ⟨ν, hν, hae⟩ := hμ
    refine ⟨fun z => ν (moebiusMap g z), hν.comp_measurable ?_, ae_comp_moebiusMap g hae⟩
    unfold moebiusMap
    fun_prop
  · unfold moebiusDeriv
    fun_prop

/-- **The coefficient of a conjugacy is invariant.** -/
theorem Conjugates.coefficient_invariant (h₀ : 0 ≤ k) (h₁ : k < 1)
    (hμ : AEStronglyMeasurable μ volume) (hb : ∀ᵐ z, ‖μ z‖ ≤ k) (h0 : F 0 = 0) (h1 : F 1 = 1)
    (hp : HasWeakWirtinger F p fun z => μ z * p z) {g : SL(2, ℂ)}
    (h : Conjugates F (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) b) :
    μ =ᵐ[volume] beltramiPullback g μ := by
  induction b using QuotientGroup.induction_on with | _ B => ?_
  have hm := aestronglyMeasurable_beltramiPullback g hμ
  have hb' : ∀ᵐ z, ‖beltramiPullback g μ z‖ ≤ k :=
    (ae_comp_moebiusMap g hb).mono fun z hz => norm_beltramiPullback_le z h₀ hz
  obtain ⟨f, r, f0, f1, hr⟩ := exists_solution h₀ h₁ hm hb'
  obtain ⟨M, hM⟩ := exists_moebius_of_weakSolutions h₀ h₁ hμ hb g (ae_eq_refl _) hm h0 h1 hp
    (ae_of_all _ fun _ => rfl) f0 f1 hr (ae_of_all _ fun _ => rfl)
  have key : ∀ x, f.onePointCongr x = sphereMoebius
      ((M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) * B) (F.onePointCongr x) := fun x => by
    rw [hM x, map_mul, Equiv.Perm.mul_apply, ← h, sphereMoebius_mk, sphereMoebius_mk]
  have hMB : (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) * B = 1 := by
    refine eq_of_three ?_ ?_ ?_ <;> rw [map_one, Equiv.Perm.one_apply]
    · simpa [onePointCongr_coe, h0, f0] using (key ((0 : ℂ) : OnePoint ℂ)).symm
    · simpa [onePointCongr_coe, h1, f1] using (key ((1 : ℂ) : OnePoint ℂ)).symm
    · exact (key ∞).symm
  obtain rfl : f = F := Homeomorph.ext fun z => OnePoint.coe_injective <| by
    simpa [hMB, onePointCongr_coe] using key z
  exact coefficient_ae_eq h₀ h₁ hμ hb h0 h1 hp hr

/-- The solution of an invariant coefficient conjugates. -/
theorem exists_conjugates_of_invariant (h₀ : 0 ≤ k) (h₁ : k < 1)
    (hμ : AEStronglyMeasurable μ volume) (hb : ∀ᵐ z, ‖μ z‖ ≤ k) (h0 : F 0 = 0) (h1 : F 1 = 1)
    (hp : HasWeakWirtinger F p fun z => μ z * p z) {g : SL(2, ℂ)}
    (hg : μ =ᵐ[volume] beltramiPullback g μ) :
    ∃ b, Conjugates F (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) b := by
  obtain ⟨M, hM⟩ := exists_moebius_conj_of_invariant h₀ h₁ hμ hb g hg h0 h1 hp
    (ae_of_all _ fun _ => rfl)
  exact ⟨M, fun x => by simpa only [sphereMoebius_mk] using hM x⟩

/-- **Limits of conjugacies are conjugacies.** -/
theorem exists_conjugates_of_tendsto (h₀ : 0 ≤ k) (h₁ : k < 1) {H : ℕ → ℂ ≃ₜ ℂ}
    (hH : ∀ n, IsNormalisedQC k (H n))
    (hlim : ∀ z, Tendsto (fun n => H n z) atTop (𝓝 (F z)) ∧
      Tendsto (fun n => (H n).symm z) atTop (𝓝 (F.symm z)))
    {b : ℕ → Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hb : ∀ n, Conjugates (H n) a (b n)) : ∃ B, Conjugates F a B := by
  have hlim' : ∀ x, Tendsto (fun n => (H n).onePointCongr x) atTop (𝓝 (F.onePointCongr x)) :=
    fun x => by
      induction x using OnePoint.rec with
      | infty => exact tendsto_const_nhds
      | coe z => exact (OnePoint.continuous_coe.tendsto _).comp (hlim z).1
  have hF0 : F 0 = 0 := tendsto_nhds_unique (hlim 0).1 (by simp [(hH _).map_zero])
  have hF1 : F 1 = 1 := tendsto_nhds_unique (hlim 1).1 (by simp [(hH _).map_one])
  set P : OnePoint ℂ → OnePoint ℂ := fun x => F.onePointCongr (sphereMoebius a x)
  have hP : Injective P := F.onePointCongr.injective.comp (sphereMoebius a).injective
  obtain ⟨M, hM0, hM1, hMi⟩ := exists_moebiusAtInfinity_three
    (hP.ne (show ((0 : ℂ) : OnePoint ℂ) ≠ (1 : ℂ) by simp))
    (hP.ne (OnePoint.coe_ne_infty (0 : ℂ))) (hP.ne (OnePoint.coe_ne_infty (1 : ℂ)))
  set N : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ := QuotientGroup.mk M
  have hev : ∀ x : OnePoint ℂ, (∀ n, (H n).onePointCongr x = x) →
      Tendsto (fun n => sphereMoebius (N * b n) x) atTop (𝓝 (sphereMoebius N (P x))) := fun x hx => by
    have : ∀ n, sphereMoebius (N * b n) x =
        sphereMoebius N ((H n).onePointCongr (sphereMoebius a x)) := fun n => by
      rw [hb n, hx, map_mul, Equiv.Perm.mul_apply]
    simp only [this]
    simp only [N, sphereMoebius_mk]
    exact ((moebiusHomeomorph M).continuous.tendsto _).comp (hlim' _)
  have hq : Tendsto (fun n => N * b n) atTop (𝓝 1) := by
    refine tendsto_one_of_three ?_ ?_ ?_
    · simpa only [N, sphereMoebius_mk, hM0] using
        hev ((0 : ℂ) : OnePoint ℂ) fun n => by rw [onePointCongr_coe, (hH n).map_zero]
    · simpa only [N, sphereMoebius_mk, hM1] using
        hev ((1 : ℂ) : OnePoint ℂ) fun n => by rw [onePointCongr_coe, (hH n).map_one]
    · simpa only [N, sphereMoebius_mk, hMi] using hev ∞ fun n => rfl
  have hbN : Tendsto b atTop (𝓝 N⁻¹) := by
    simpa [← mul_assoc] using hq.const_mul N⁻¹
  refine ⟨N⁻¹, ?_⟩
  have hconj : Conjugates F.symm N⁻¹ a := by
    induction a using QuotientGroup.induction_on with | _ g => ?_
    rw [show N⁻¹ = ((M⁻¹ : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) from rfl]
      at hbN ⊢
    refine fun y => congrFun (Continuous.ext_on
      (OnePoint.denseRange_coe.dense_image OnePoint.continuous_coe
        (Measure.dense_of_ae (μ := (volume : Measure ℂ)) (ae_denom_ne_zero M⁻¹)))
      (F.symm.onePointCongr.continuous.comp (moebiusHomeomorph M⁻¹).continuous)
      ((moebiusHomeomorph g).continuous.comp F.symm.onePointCongr.continuous) ?_) y
    rintro _ ⟨z, hz, rfl⟩
    change F.symm.onePointCongr (moebiusAtInfinity M⁻¹ z) =
      moebiusAtInfinity g (F.symm.onePointCongr z)
    rw [moebiusAtInfinity_coe_of_ne hz, onePointCongr_coe, onePointCongr_coe]
    set w := moebiusMap M⁻¹ z
    have hbz : Tendsto (fun n => sphereMoebius (b n) z) atTop (𝓝 (w : OnePoint ℂ)) := by
      have := ((continuous_sphereMoebius_apply (z : OnePoint ℂ)).tendsto _).comp hbN
      rwa [sphereMoebius_mk, moebiusAtInfinity_coe_of_ne hz] at this
    have hfin : ∀ᶠ n in atTop, sphereMoebius (b n) z ≠ ∞ :=
      hbz.eventually_ne (OnePoint.coe_ne_infty w)
    choose wn hwn using fun n => show ∃ u : ℂ, sphereMoebius (b n) z ≠ ∞ →
        sphereMoebius (b n) z = (u : OnePoint ℂ) by
      by_cases h : sphereMoebius (b n) z = ∞
      · exact ⟨0, fun h' => (h' h).elim⟩
      · obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 h
        exact ⟨u, fun _ => hu.symm⟩
    have hw : Tendsto wn atTop (𝓝 w) := OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff.2
      (hbz.congr' (hfin.mono fun n hn => hwn n hn))
    have h1 : Tendsto (fun n => (H n).symm (wn n)) atTop (𝓝 (F.symm w)) := by
      have h3 : Tendsto (fun n => (H n).symm (wn n) - (H n).symm w) atTop (𝓝 0) := by
        refine NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_
        obtain ⟨δ, hδ, hδe⟩ := exists_forall_norm_sub_le_of_isNormalisedQC h₀ h₁ ‖w‖ (half_pos hε)
        filter_upwards [Metric.tendsto_nhds.1 hw δ hδ] with n hn
        rw [norm_sub_rev]
        rw [dist_eq_norm, norm_sub_rev] at hn
        linarith [hδe _ ((hH n).symm h₀ h₁) w (wn n) le_rfl hn.le]
      simpa using h3.add (hlim w).2
    refine tendsto_nhds_unique ((OnePoint.continuous_coe.tendsto _).comp h1) ?_
    have h2 : Tendsto (fun n => moebiusAtInfinity g ((H n).symm z : ℂ)) atTop
        (𝓝 (moebiusAtInfinity g (F.symm z : ℂ))) :=
      ((moebiusHomeomorph g).continuous.tendsto _).comp
        ((OnePoint.continuous_coe.tendsto _).comp (hlim z).2)
    refine h2.congr' (hfin.mono fun n hn => ?_)
    have := (hb n).symm (z : OnePoint ℂ)
    rw [hwn n hn, onePointCongr_coe, onePointCongr_coe, sphereMoebius_mk] at this
    exact this.symm
  simpa using hconj.symm

end Kleinian.Teichmueller
