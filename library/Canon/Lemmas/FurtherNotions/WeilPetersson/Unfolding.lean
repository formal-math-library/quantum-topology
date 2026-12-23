/-
The Petersson product with the series of a closed geodesic.
-/
import Canon.Lemmas.FurtherNotions.WeilPetersson.Period
import Canon.Lemmas.FurtherNotions.WeilPetersson.PoincareSeries
import Canon.Lemmas.FurtherNotions.WeilPetersson.Sheet
import Canon.Lemmas.FurtherNotions.WeilPetersson.Shell

/-!
# Unfolding the series of a closed geodesic

The series `Θ(z) = ∑ 1 / ξ(z)²` of a closed geodesic is the sum over the translates of its axis in
the upper half-plane, where `ξ` is the velocity of the translations along the translate.  The
product of a quadratic differential `φ` with `Θ` is an integral over the surface of a sum over the
cosets of the translations `⟨g⟩` in the deck group.  It is equal to the integral of one term over a
set with one point on each orbit of `⟨g⟩`, and this is `π / 2` times the period of `φ` along `g`.

## Main statements

* `FurtherNotions.WeilPetersson.setIntegral_eq_setIntegral_tsum`: unfolding for a group and a subgroup.
* `FurtherNotions.WeilPetersson.setIntegral_eq_setIntegral_sheet_tsum`: unfolding over the surface.
* `FurtherNotions.WeilPetersson.exists_axisDomain`: the integral of one term.
* `FurtherNotions.WeilPetersson.coMetric_eq_period`: the product with the series.
-/

open MeasureTheory UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace FurtherNotions.WeilPetersson

open Teichmuller Teichmuller.Penner

section Unfold

variable {G α : Type*} [Group G] [MulAction G α] {H : Subgroup G} {T : Set α}
  (hT : ∀ x, ∃! h : H, h • x ∈ T) {F : α → ℂ} (hF : ∀ h : H, ∀ x, F (h • x) = F x)

include hT hF

/-- The sum of an `H`-invariant function over the cosets of `H`, read off a set with one point on
every orbit of `H`. -/
theorem tsum_indicator_smul (x : α) :
    ∑' a : G, T.indicator F (a • x) = ∑' k : G ⧸ H, F (k.out⁻¹ • x) := by
  choose h hh huniq using fun k : G ⧸ H => hT (k.out⁻¹ • x)
  have hinj : Function.Injective fun k : G ⧸ H => (h k : G) * k.out⁻¹ := fun k k' e => by
    have e' : k.out * (h k : G)⁻¹ = k'.out * (h k' : G)⁻¹ := by
      simpa using congrArg (·⁻¹) e
    rw [← QuotientGroup.out_eq' k, ← QuotientGroup.out_eq' k',
      ← QuotientGroup.mk_mul_of_mem k.out (inv_mem (h k).2), e',
      QuotientGroup.mk_mul_of_mem k'.out (inv_mem (h k').2)]
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun k => ?_
    have hk : ((h k : G) * k.out⁻¹) • x ∈ T := by
      rw [mul_smul]
      exact hh k
    rw [Set.indicator_of_mem hk, mul_smul]
    exact hF (h k) _
  · intro a ha
    have haT : a • x ∈ T := Set.mem_of_indicator_ne_zero ha
    obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul H a⁻¹
    have hout : (z : G) * ((a⁻¹ : G) : G ⧸ H).out⁻¹ = a := by simp [hz]
    refine ⟨(a⁻¹ : G), ?_⟩
    have := huniq (a⁻¹ : G) z (by
      change (z : G) • _ ∈ T
      rwa [← mul_smul, hout])
    simp only [← this, hout]

/-- **Unfolding**: the integral of an `H`-invariant function over a set with one point on every
orbit of `H` is the integral of its sum over the cosets over a fundamental domain of the group. -/
theorem setIntegral_eq_setIntegral_tsum [Countable G] [MeasurableSpace α]
    [MeasurableConstSMul G α] {μ : Measure α} [SMulInvariantMeasure G α μ] {D : Set α}
    (hD : IsFundamentalDomain G D μ) (hTm : MeasurableSet T) (hint : IntegrableOn F T μ) :
    ∫ x in T, F x ∂μ = ∫ x in D, ∑' k : G ⧸ H, F (k.out⁻¹ • x) ∂μ := by
  have hi : Integrable (T.indicator F) μ := (integrable_indicator_iff hTm).2 hint
  rw [← integral_indicator hTm, hD.integral_eq_tsum'' _ hi, ← integral_tsum]
  · exact integral_congr_ae (.of_forall fun x => tsum_indicator_smul hT hF x)
  · exact fun a => (hi.aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_smul a μ)).restrict
  · rw [← hD.lintegral_eq_tsum'' fun x => ‖T.indicator F x‖ₑ]
    exact hi.hasFiniteIntegral.ne

end Unfold

/-- A positive number has one multiple by a power of `R` between `1` and `R`. -/
theorem existsUnique_zpow_mul_mem_Ico {R t : ℝ} (hR : 1 < R) (ht : 0 < t) :
    ∃! n : ℤ, R ^ n * t ∈ Set.Ico 1 R := by
  have hR0 : 0 < R := one_pos.trans hR
  obtain ⟨n, h1, h2⟩ := exists_mem_Ico_zpow ht hR
  have hpos : 0 < R ^ n := zpow_pos hR0 n
  have h3 : R ^ (-n) * t ∈ Set.Ico 1 R := by
    rw [zpow_neg, inv_mul_eq_div, Set.mem_Ico, one_le_div hpos, div_lt_iff₀ hpos]
    rw [zpow_add_one₀ hR0.ne', mul_comm] at h2
    exact ⟨h1, h2⟩
  have key : ∀ m k : ℤ, m < k → 1 ≤ R ^ m * t → ¬ R ^ k * t < R := fun m k hmk hm hk => by
    have h : R ^ m * R ≤ R ^ k := by
      rw [← zpow_add_one₀ hR0.ne']
      exact zpow_le_zpow_right₀ hR.le hmk
    nlinarith [mul_le_mul_of_nonneg_right h ht.le]
  refine ⟨-n, h3, fun m hm => ?_⟩
  rcases lt_trichotomy m (-n) with h | h | h
  · exact absurd h3.2 (key _ _ h hm.1)
  · exact h
  · exact absurd hm.2 (key _ _ h h3.1)

/-- The product with the quadratic differential of an axis, moved by an isometry. -/
theorem petersson_killing_smul (h : SL(2, ℝ)) (A : Matrix (Fin 2) (Fin 2) ℝ) (φ : ℍ → ℂ) (z : ℍ) :
    petersson 4 (fun z => 1 / killing (h * A * (h⁻¹ : SL(2, ℝ))) z ^ 2) φ (h • z) =
      petersson 4 (fun z => 1 / killing A z ^ 2) (φ ∣[(4 : ℤ)] (h : GL (Fin 2) ℝ)) z := by
  have hd : denom h z ≠ 0 := denom_ne_zero _ _
  have him : (h • z).im = z.im / Complex.normSq (denom h z) := by
    simpa using! UpperHalfPlane.im_smul_eq_div_normSq (h : GL (Fin 2) ℝ) z
  have hn : ((Complex.normSq (denom h z) : ℝ) : ℂ) = denom h z * (starRingEnd ℂ) (denom h z) :=
    (Complex.mul_conj _).symm
  have hd' : (starRingEnd ℂ) (denom h z) ≠ 0 := (map_ne_zero _).2 hd
  rw [petersson, petersson, killing_conj, slash_coe_apply, him]
  simp only [map_div₀, map_pow, map_one]
  push_cast
  rw [hn]
  by_cases hk : (starRingEnd ℂ) (killing A z) = 0
  · simp [hk]
  · field_simp

/-- The powers of a translation in the coordinate of its axis. -/
theorem coe_inv_smul_zpow_smul {γ m : SL(2, ℝ)} {t : ℝ} (h : ∀ w : ℍ, γ • m • w = m • dil t • w)
    (n : ℤ) (z : ℍ) : ((m⁻¹ • γ ^ n • z : ℍ) : ℂ) =
      (Real.exp (2 * t) ^ n : ℝ) * (m⁻¹ • z : ℍ) := by
  have e : MulAction.toPermHom SL(2, ℝ) ℍ γ =
      MulAction.toPermHom SL(2, ℝ) ℍ (m * dil t * m⁻¹) := Equiv.ext fun w => by
    have h' := h (m⁻¹ • w)
    rwa [smul_inv_smul, ← mul_smul, ← mul_smul] at h'
  have e' := congrArg (· ^ n) e
  simp only [← map_zpow, conj_zpow, dil_zpow] at e'
  have h : γ ^ n • z = (m * dil (n * t) * m⁻¹) • z := congrArg (fun f => f z) e'
  rw [h, mul_smul, mul_smul, inv_smul_smul, dil_smul_coe, ← Real.rpow_intCast, ← Real.exp_mul]
  congr 3
  ring

/-- Every orbit of a translation has one point in a half-shell of its axis. -/
theorem existsUnique_zpow_smul_mem {γ m : SL(2, ℝ)} {t : ℝ} (ht : 0 < t)
    (h : ∀ w : ℍ, γ • m • w = m • dil t • w) (z : ℍ) : ∃! n : ℤ, γ ^ n • z ∈
      (fun z : ℍ => ‖((m⁻¹ • z : ℍ) : ℂ)‖) ⁻¹' Set.Ico 1 (Real.exp (2 * t)) := by
  convert existsUnique_zpow_mul_mem_Ico (Real.one_lt_exp_iff.2 (by linarith : 0 < 2 * t))
    (norm_pos_iff.2 (m⁻¹ • z).ne_zero) using 2 with n
  rw [Set.mem_preimage, coe_inv_smul_zpow_smul h, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (zpow_pos (Real.exp_pos _) _).le]

/-- **The product with the quadratic differential of an axis**, over a set with one point on every
orbit of the translations along the axis. -/
theorem exists_axisDomain {γ : SL(2, ℝ)} (hγ : 2 < |γ 0 0 + γ 1 1|) {φ : ℍ → ℂ} {C : ℝ}
    (hφ : DifferentiableOn ℂ (φ ∘ ofComplex) {z | 0 < z.im}) (hC : ∀ z, ‖φ z‖ * z.im ^ 2 ≤ C)
    (hinv : φ ∣[(4 : ℤ)] (γ : GL (Fin 2) ℝ) = φ) :
    ∃ T : Set ℍ, MeasurableSet T ∧ (∀ z, ∃! n : ℤ, γ ^ n • z ∈ T) ∧
      IntegrableOn (petersson 4 (fun z => 1 / killing (axisMat γ) z ^ 2) φ) T ∧
      ∫ z in T, petersson 4 (fun z => 1 / killing (axisMat γ) z ^ 2) φ z =
        Real.pi / 2 * period γ φ := by
  obtain ⟨m, t, ht, hm, hM⟩ := exists_frame hγ
  have hR : 1 < Real.exp (2 * t) := Real.one_lt_exp_iff.2 (by linarith)
  obtain ⟨P, hP⟩ := exists_isPotential hφ
  obtain ⟨F, hF⟩ := hP.exists_primitive (axisMat γ)
  have hpull : ∀ w, petersson 4 (fun z => 1 / killing (axisMat γ) z ^ 2) φ (m • w) =
      petersson 4 (fun w : ℍ => 1 / (w : ℂ) ^ 2) (φ ∣[(4 : ℤ)] (m : GL (Fin 2) ℝ)) w := fun w => by
    rw [hm, petersson_killing_smul m dilation φ w]
    simp only [killing_dilation]
  have hf : Continuous (φ ∣[(4 : ℤ)] (m : GL (Fin 2) ℝ)) := (hP.slash m).continuous
  have hfC : ∀ w : ℍ, ‖(φ ∣[(4 : ℤ)] (m : GL (Fin 2) ℝ)) w‖ * w.im ^ 2 ≤ C := fun w =>
    (norm_slash_mul φ m w).trans_le (hC _)
  have hact (w : ℍ) : γ • m • w = m • dil t • w := by
    have e : (m * dil t * m⁻¹) • m • w = m • dil t • w := by
      rw [mul_smul, inv_smul_smul, mul_smul]
    rcases hM with hM | hM <;> rw [hM]
    · exact e
    · rw [neg_smul_eq, e]
  have hpre : (fun w : ℍ => m • w) ⁻¹'
      ((fun z : ℍ => ‖((m⁻¹ • z : ℍ) : ℂ)‖) ⁻¹' Set.Ico 1 (Real.exp (2 * t))) =
      (fun w : ℍ => ‖(w : ℂ)‖) ⁻¹' Set.Ico 1 (Real.exp (2 * t)) := by
    ext w
    simp
  have hmp := measurePreserving_smul m (volume : Measure ℍ)
  have hemb := measurableEmbedding_const_smul (α := ℍ) m
  refine ⟨(fun z : ℍ => ‖((m⁻¹ • z : ℍ) : ℂ)‖) ⁻¹' Set.Ico 1 (Real.exp (2 * t)),
    ?_, existsUnique_zpow_smul_mem ht hact, ?_, ?_⟩
  · exact measurableSet_Ico.preimage
      (continuous_coe.comp (continuous_const_smul m⁻¹)).norm.measurable
  · rw [← hmp.integrableOn_comp_preimage hemb, hpre]
    exact (integrableOn_shell hf hfC).congr_fun (fun w _ => (hpull w).symm)
      (measurableSet_Ico.preimage continuous_coe.norm.measurable)
  · rw [← hmp.setIntegral_preimage_emb hemb, hpre]
    simp only [hpull]
    refine setIntegral_shell hf hfC (Φ := fun w => F (m • ofComplex w : ℍ)) hR (fun w => ?_)
      fun w => ?_
    · simpa only [killing_dilation] using hasDerivAt_comp_smul hF m hm w
    · have h := coe_inv_smul_zpow_smul hact 1 (m • w)
      rw [zpow_one, zpow_one, inv_smul_smul] at h
      rw [period_eq_sub hinv hF (m • w), ← h, ofComplex_apply, ofComplex_apply, smul_inv_smul]

/-- **Unfolding over the surface**: the integral of a function that is invariant under the powers of
`g`, over a set with one point on each of their orbits, is the integral of its sum over the cosets
of these powers over the surface. -/
theorem setIntegral_eq_setIntegral_sheet_tsum {S : Type*} [TopologicalSpace S] {p : ℍ → S}
    (hp : IsFiniteAreaUniformization p) {G : Type*} [Group G] {N : G → SL(2, ℝ)}
    (h : IsMatrixSystem N (deckGroup p)) {g : G} {T : Set ℍ} (hTm : MeasurableSet T)
    (hT : ∀ z, ∃! n : ℤ, N g ^ n • z ∈ T) {F : ℍ → ℂ}
    (hF : ∀ (n : ℤ) (z : ℍ), F (N (g ^ n) • z) = F z) (hint : IntegrableOn F T) :
    ∫ z in T, F z = ∫ z in sheet p, ∑' k : G ⧸ Subgroup.zpowers g, F ((N k.out)⁻¹ • z) := by
  obtain ⟨Δ, hΔ⟩ := hp.1
  have hu := isUniformization_deckGroup hΔ
  obtain ⟨hsm, hsb⟩ := sheet_spec hΔ
  let : MulAction G ℍ := .compHom ℍ h.toPerm
  have hsmul : ∀ (a : G) (z : ℍ), a • z = N a • z := fun _ _ => rfl
  have hfix : ∀ (a : G) (z : ℍ), a • z = z → a = 1 := fun a z e =>
    h.eq_one a (hu.eq_one_or_eq_neg_one (h.mem a) e)
  have := hu.countable
  have : Countable G := Function.Injective.countable (f := fun a => (⟨N a, h.mem a⟩ : deckGroup p))
    fun a b e => h.injective (congrArg Subtype.val e)
  have : MeasurableConstSMul G ℍ := ⟨fun a => measurable_const_smul (N a)⟩
  have : SMulInvariantMeasure G ℍ volume :=
    ⟨fun a s hs => SMulInvariantMeasure.measure_preimage_smul (N a) hs⟩
  have hD : IsFundamentalDomain G (sheet p) := by
    refine .mk' hsm.nullMeasurableSet fun z => ?_
    obtain ⟨d, hd, hdz⟩ := hsb.surjOn (Set.mem_univ (p z))
    obtain ⟨γ, hγ, rfl⟩ := (hu.2.2.2 z d).1 hdz.symm
    obtain ⟨a, ha⟩ := h.exists_eq γ hγ
    have haz : a • z = γ • z := by
      rcases ha with rfl | rfl
      · rfl
      · exact (neg_smul_eq _ z).symm
    refine ⟨a, by simpa only [haz] using hd, fun b hb => ?_⟩
    have e : b • z = a • z := by
      rw [haz]
      exact hsb.injOn hb hd ((hu.apply_smul (h.mem b) z).trans hdz.symm)
    exact (inv_mul_eq_one.1 (hfix (a⁻¹ * b) z (by rw [mul_smul, e, inv_smul_smul]))).symm
  have hpow : ∀ (n : ℤ) (z : ℍ), g ^ n • z = N g ^ n • z := fun n z => by
    have e : h.toPerm g = MulAction.toPermHom SL(2, ℝ) ℍ (N g) := rfl
    have e' := congrArg (· ^ n) e
    simp only [← map_zpow] at e'
    exact congrArg (fun f => f z) e'
  rw [setIntegral_eq_setIntegral_tsum (H := Subgroup.zpowers g) ?_ ?_ hD hTm hint]
  · refine setIntegral_congr_fun hsm fun z _ => tsum_congr fun k => congrArg F ?_
    rw [eq_inv_smul_iff, ← hsmul, smul_inv_smul]
  · intro z
    obtain ⟨n, hn, huniq⟩ := hT z
    refine ⟨⟨g ^ n, n, rfl⟩, by simpa only [Subgroup.smul_def, hpow] using hn, ?_⟩
    rintro ⟨_, m, rfl⟩ hm
    rw [← huniq m (by simpa only [Subgroup.smul_def, hpow] using hm)]
  · rintro ⟨_, n, rfl⟩ z
    exact hF n z

/-- **The product with the series of a closed geodesic** is `π / 2` times the period along it. -/
theorem coMetric_eq_period {S : Type*} [TopologicalSpace S] {p : ℍ → S}
    (hp : IsFiniteAreaUniformization p) {G : Type*} [Group G] {N : G → SL(2, ℝ)}
    (h : IsMatrixSystem N (deckGroup p)) {g : G} (hg : 2 < |N g 0 0 + N g 1 1|)
    {φ Θ : QuadraticDifferential p} {C : ℝ} (hC : ∀ z : ℍ, ‖φ z‖ * z.im ^ 2 ≤ C)
    (hΘ : ∀ z : ℍ, HasSum (fun k => 1 / killing (translate N g k) z ^ 2) (Θ z)) :
    coMetric p φ Θ = Real.pi / 2 * period (N g) φ := by
  obtain ⟨Δ, hΔ⟩ := hp.1
  have hinv : ∀ a, ⇑φ ∣[(4 : ℤ)] (N a : GL (Fin 2) ℝ) = φ := fun a =>
    SlashInvariantFormClass.slash_action_eq φ _ (Subgroup.mem_map_of_mem _ (h.mem a))
  obtain ⟨T, hTm, hT, hint, hval⟩ :=
    exists_axisDomain (φ := φ) hg (mdifferentiable_iff.1 φ.holo') hC (hinv g)
  set F := petersson 4 (fun z => 1 / killing (axisMat (N g)) z ^ 2) φ with hF
  rw [coMetric_eq, ← hval, setIntegral_eq_setIntegral_sheet_tsum hp h hTm hT (fun n z => ?_) hint]
  · refine setIntegral_congr_fun (sheet_spec hΔ).1 fun z _ => ?_
    have e := ((hΘ z).map (starRingEnd ℂ) Complex.continuous_conj).mul_right (φ z * z.im ^ (4 : ℤ))
    rw [petersson, mul_assoc, ← e.tsum_eq]
    refine tsum_congr fun k => ?_
    have hk := petersson_killing_smul (N k.out) (axisMat (N g)) φ ((N k.out)⁻¹ • z)
    rw [smul_inv_smul, hinv, ← hF] at hk
    exact (mul_assoc _ _ _).symm.trans hk
  · have e := petersson_killing_smul (N (g ^ n)) (axisMat (N g)) φ z
    rwa [h.conj_axisMat ((Commute.refl g).zpow_left n).eq, hinv] at e

end FurtherNotions.WeilPetersson
