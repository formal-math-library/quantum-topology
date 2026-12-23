/-
Functionals that annihilate an operator of the strip over a part of it.
-/
import Canon.Lemmas.FloerAnalysis.TR.CokernelVanishing

/-!
# Vanishing of the cokernel over a part of the strip

Let `Ω` be a connected open part of the strip.  A functional on `L^p` of the strip that annihilates
`ξ_s + a ξ_t + B ξ` for the maps `ξ` with compact support in `Ω`, and bumps of every field near the
points of an open set, annihilates all maps with compact support in `Ω`.  An open set remains
connected when a ball is removed, if it was connected without the centre of this ball.

## Main results

* `SeidelSmith.isPreconnected_sdiff_closedBall`: removal of a ball.
* `SeidelSmith.eq_zero_on_part`: the vanishing.
-/

open MeasureTheory Set Filter Metric ContinuousLinearMap HeegaardFloer FloerAnalysis
open scoped ENNReal NNReal Topology

noncomputable section

namespace SeidelSmith

/-- **Removal of a ball.**  A connected set without the point `a` remains connected when a ball
about `a` is removed, if it contains a larger ball but for the centre. -/
theorem isPreconnected_sdiff_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Set E} {a : E} {r R : ℝ} (hr : 0 < r) (hR : r < R) (hT : IsPreconnected T) (ha : a ∉ T)
    (hsub : closedBall a R \ {a} ⊆ T) : IsPreconnected (T \ closedBall a r) := by
  set c : ℝ := 1 - r / R with hc
  have hR0 : 0 < R := hr.trans hR
  have hc0 : 0 < c := sub_pos.2 ((div_lt_one hR0).2 hR)
  have hcR : r + c * R = R := by
    rw [hc]
    field_simp
    ring
  set g : ℝ → ℝ := fun t => max (r + c * t) t with hg
  set π : E → E := fun z => a + (g ‖z - a‖ / ‖z - a‖) • (z - a) with hπ
  have hne : ∀ z ∈ T, ‖z - a‖ ≠ 0 := fun z hz h =>
    ha (sub_eq_zero.1 (norm_eq_zero.1 h) ▸ hz)
  have hcont : ContinuousOn π T := continuousOn_const.add
    (ContinuousOn.smul (ContinuousOn.div (by fun_prop) (by fun_prop) hne) (by fun_prop))
  have hnorm : ∀ z ∈ T, ‖π z - a‖ = g ‖z - a‖ := fun z hz => by
    have h0 : 0 ≤ g ‖z - a‖ := (norm_nonneg _).trans (le_max_right _ _)
    rw [hπ]
    simp only [add_sub_cancel_left, norm_smul, norm_div, norm_norm, Real.norm_of_nonneg h0]
    exact div_mul_cancel₀ _ (hne z hz)
  have hfar : ∀ z ∈ T, R ≤ ‖z - a‖ → π z = z := fun z hz h => by
    have h1 : g ‖z - a‖ = ‖z - a‖ := max_eq_right (by nlinarith)
    rw [hπ]
    simp only [h1, div_self (hne z hz), one_smul, add_sub_cancel]
  have hnear : ∀ t, t ≤ R → g t = r + c * t := fun t ht => max_eq_left (by nlinarith)
  convert hT.image π hcont using 1
  refine Subset.antisymm (fun w hw => ?_) ?_
  · obtain ⟨hwT, hwr⟩ := hw
    rw [mem_closedBall, dist_eq_norm, not_le] at hwr
    rcases le_total R ‖w - a‖ with h | h
    · exact ⟨w, hwT, hfar w hwT h⟩
    · set t : ℝ := (‖w - a‖ - r) / c with ht
      have ht0 : 0 < t := div_pos (sub_pos.2 hwr) hc0
      have htR : t ≤ R := (div_le_iff₀ hc0).2 (by nlinarith)
      set z : E := a + (t / ‖w - a‖) • (w - a) with hz
      have hza : ‖z - a‖ = t := by
        rw [hz, add_sub_cancel_left, norm_smul, norm_div, norm_norm, Real.norm_of_nonneg ht0.le]
        exact div_mul_cancel₀ _ (hne w hwT)
      have hzT : z ∈ T := hsub ⟨by rwa [mem_closedBall, dist_eq_norm, hza], fun h => by
        rw [mem_singleton_iff.1 h, sub_self, norm_zero] at hza
        exact ht0.ne hza⟩
      refine ⟨z, hzT, ?_⟩
      have h1 : g t = ‖w - a‖ := by
        rw [hnear t htR, ht]
        field_simp
        ring
      rw [hπ]
      simp only [hza, h1]
      rw [hz, add_sub_cancel_left, smul_smul, div_mul_div_cancel₀ ht0.ne', div_self (hne w hwT),
        one_smul, add_sub_cancel]
  · rintro _ ⟨z, hz, rfl⟩
    have h1 := hnorm z hz
    have hz0 : 0 < ‖z - a‖ := lt_of_le_of_ne (norm_nonneg _) (hne z hz).symm
    have h2 : r < ‖π z - a‖ := by
      rw [h1]
      exact (lt_add_of_pos_right r (by positivity)).trans_le (le_max_left _ _)
    refine ⟨?_, by rwa [mem_closedBall, dist_eq_norm, not_le]⟩
    rcases le_total R ‖z - a‖ with h | h
    · rwa [hfar z hz h]
    · refine hsub ⟨?_, fun h' => ?_⟩
      · rw [mem_closedBall, dist_eq_norm, h1, hnear _ h]
        nlinarith
      · rw [mem_singleton_iff.1 h', sub_self, norm_zero] at h2
        exact hr.not_gt h2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Vanishing over a part of the strip.**  A functional on `L^p` of the strip that annihilates
`ξ_s + a ξ_t + B ξ` for the `C¹` maps with compact support in a connected open part, and at each
point of an open set bumps of every field supported as near to it as wished, annihilates all
continuous maps with compact support in this part. -/
theorem eq_zero_on_part {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hp' : p ≠ ∞) {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) {a B : ℝ × ℝ → E →L[ℝ] E} (ha : ContDiffOn ℝ 1 a Ω)
    (ha2 : ∀ z ∈ Ω, ∀ x, a z (a z x) = -x) (hB : ContinuousOn B Ω)
    {l : Lp E p (volume.restrict strip) →L[ℝ] ℝ}
    (hker : ∀ ξ : ℝ × ℝ → E, ContDiff ℝ 1 ξ → HasCompactSupport ξ → tsupport ξ ⊆ Ω →
      ∀ h : MemLp (fun z => fderiv ℝ ξ z (1, 0) + a z (fderiv ℝ ξ z (0, 1)) + B z (ξ z)) p
          (volume.restrict strip), l (h.toLp _) = 0)
    (hpert : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ U.Nonempty ∧ U ⊆ Ω ∧ ∀ z ∈ U, ∀ v : E,
      ∃ w : ℝ × ℝ → E, ContinuousAt w z ∧ w z = v ∧ ∀ W ∈ 𝓝 z, ∃ ρ : ℝ × ℝ → ℝ,
        (∀ q, 0 ≤ ρ q) ∧ 0 < ρ z ∧ Continuous (fun q => ρ q • w q) ∧
        HasCompactSupport (fun q => ρ q • w q) ∧ tsupport (fun q => ρ q • w q) ⊆ W ∧
        ∀ hm : MemLp (fun q => ρ q • w q) p (volume.restrict strip), l (hm.toLp _) = 0)
    {g : ℝ × ℝ → E} (hg : Continuous g) (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ Ω)
    (hgm : MemLp g p (volume.restrict strip)) : l (hgm.toLp g) = 0 := by
  obtain ⟨q, rfl⟩ : ∃ q : ℝ≥0, (q : ℝ≥0∞) = p := ⟨_, ENNReal.coe_toNNReal hp'⟩
  set e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM with he
  have hmp : MeasurePreserving e.symm (volume : Measure (ℝ × ℝ)) volume :=
    Complex.volume_preserving_equiv_real_prod.symm _
  have hmem : ∀ f : continuousTests E (e ⁻¹' Ω), MemLp (fun z => (f : ℂ → E) (e.symm z)) q
      (volume.restrict strip) := fun f =>
    ((f.2.1.memLp_of_hasCompactSupport f.2.2.1).comp_measurePreserving hmp).restrict _
  let l' : continuousTests E (e ⁻¹' Ω) →ₗ[ℝ] ℝ :=
    { toFun := fun f => l ((hmem f).toLp _)
      map_add' := fun f g => by rw [← map_add, ← MemLp.toLp_add]; rfl
      map_smul' := fun c f => by rw [RingHom.id_apply, ← map_smul, ← MemLp.toLp_const_smul]; rfl }
  have hl' : ∀ f, |l' f| ≤ ‖l‖ * (eLpNorm (f : ℂ → E) q volume).toReal := fun f => by
    refine (l.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [Lp.norm_toLp]
    refine ENNReal.toReal_mono (f.2.1.memLp_of_hasCompactSupport f.2.2.1).2.ne ?_
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (le_of_eq (eLpNorm_comp_measurePreserving f.2.1.aestronglyMeasurable hmp))
  have hsupp : ∀ {g : ℝ × ℝ → E} {T : Set (ℝ × ℝ)}, tsupport g ⊆ T →
      tsupport (fun y => g (e y)) ⊆ e ⁻¹' T := fun {g T} hg =>
    (closure_minimal (t := e ⁻¹' tsupport g) (fun y hy => subset_tsupport g hy)
      ((isClosed_tsupport g).preimage e.continuous)).trans (preimage_mono hg)
  have hzero : l' = 0 := by
    refine eq_zero_on_continuousTests (a := fun z => a (e z)) (B := fun z => B (e z))
      (hΩ.preimage e.continuous)
      (e.toHomeomorph.isPreconnected_preimage.2 hconn)
      (ha.comp e.contDiff.contDiffOn fun z hz => hz) (fun z hz => ha2 _ hz)
      (hB.comp e.continuous.continuousOn fun z hz => hz) (by exact_mod_cast hp) (norm_nonneg l)
      hl' (fun ξ hξ hξc hξs f hf => ?_) ?_
    · set ξ' : ℝ × ℝ → E := fun z => ξ (e.symm z) with hξ'
      have hd : ∀ z v, fderiv ℝ ξ' z v = fderiv ℝ ξ (e.symm z) (e.symm v) := fun z v => by
        have h : HasFDerivAt ξ' ((fderiv ℝ ξ (e.symm z)).comp (e.symm : ℝ × ℝ →L[ℝ] ℂ)) z :=
          ((hξ.differentiable one_ne_zero) _).hasFDerivAt.comp z e.symm.hasFDerivAt
        simp [h.fderiv]
      have hs : tsupport ξ' ⊆ Ω := fun z hz => by
        have hz' : e.symm z ∈ tsupport ξ := closure_minimal (t := e.symm ⁻¹' tsupport ξ)
          (fun y hy => subset_tsupport ξ hy) ((isClosed_tsupport ξ).preimage e.symm.continuous) hz
        simpa using hξs hz'
      have hfe : (fun z => (f : ℂ → E) (e.symm z)) = fun z => fderiv ℝ ξ' z (1, 0) +
          a z (fderiv ℝ ξ' z (0, 1)) + B z (ξ' z) := funext fun z => by
        have h1 : e.symm ((1, 0) : ℝ × ℝ) = 1 := by
          simp [he, Complex.equivRealProdCLM_symm_apply]
        have h2 : e.symm ((0, 1) : ℝ × ℝ) = Complex.I := by
          simp [he, Complex.equivRealProdCLM_symm_apply]
        rw [hd, hd, h1, h2, hf]
        simp [hξ']
      change l ((hmem f).toLp _) = 0
      rw [MemLp.toLp_congr (hmem f) (hfe ▸ hmem f) (Eventually.of_forall fun z => congrFun hfe z)]
      exact hker ξ' (hξ.comp e.symm.contDiff) (hξc.comp_homeomorph e.symm.toHomeomorph) hs _
    · obtain ⟨U, hU, hUne, hUs, hUb⟩ := hpert
      refine ⟨e ⁻¹' U, hU.preimage e.continuous, hUne.preimage e.surjective, preimage_mono hUs,
        fun z hz v => ?_⟩
      obtain ⟨w, hw, hwz, hW⟩ := hUb (e z) hz v
      refine ⟨fun y => w (e y), hw.comp e.continuous.continuousAt, hwz, fun W hWn => ?_⟩
      obtain ⟨ρ, hρ, hρz, hc, hcs, hts, h0⟩ := hW (e.symm ⁻¹' W)
        (e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hWn))
      refine ⟨fun y => ρ (e y), fun y => hρ _, hρz, hc.comp e.continuous,
        hcs.comp_homeomorph e.toHomeomorph, (hsupp hts).trans fun y hy => by simpa using hy,
        fun f hf => ?_⟩
      have hfe : (fun z => (f : ℂ → E) (e.symm z)) = fun z => ρ z • w z := funext fun z => by
        simp [hf]
      change l ((hmem f).toLp _) = 0
      rw [MemLp.toLp_congr (hmem f) (hfe ▸ hmem f) (Eventually.of_forall fun z => congrFun hfe z)]
      exact h0 _
  have hmemg : (fun y => g (e y)) ∈ continuousTests E (e ⁻¹' Ω) :=
    ⟨hg.comp e.continuous, hgc.comp_homeomorph e.toHomeomorph, hsupp hgs⟩
  have h := LinearMap.congr_fun hzero ⟨_, hmemg⟩
  rw [MemLp.toLp_congr hgm (hmem ⟨_, hmemg⟩) (Eventually.of_forall fun z => by simp)]
  exact h

end SeidelSmith
