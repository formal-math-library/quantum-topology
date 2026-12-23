/-
Weak holomorphic maps for a moved complex structure of the domain.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.WeakDiffeo
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Equation
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.WeakSection

/-!
# Weak holomorphic maps

A continuous map `W` of a part of the plane with weak derivatives in `L⁴` that solves
`∂W/∂x + τ ∂W/∂y = 0` almost everywhere becomes a smooth holomorphic map when the complex structure
of the domain is carried to the standard one by a diffeomorphism.

## Main results

* `KnotContact.contDiffOn_comp_of_weak`: interior regularity.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open FloerAnalysis
open ScaledHalfPlane (halfCoord halfCoord_re halfCoord_im halfCoord_fst halfCoord_snd)

noncomputable section

namespace KnotContact

/-- Weak derivatives on all compact subsets of an open set are weak derivatives. -/
theorem hasWeakPartial_of_isCompact {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {U : Set (ℝ × ℝ)} (hU : IsOpen U) {v : ℝ × ℝ} {f g : ℝ × ℝ → V}
    (h : ∀ K ⊆ U, IsCompact K → HasWeakPartial K v f g) : HasWeakPartial U v f g := by
  intro w hw hc hs
  rw [hU.interior_eq] at hs
  obtain ⟨K, hK, hwK, hKU⟩ := exists_compact_between hc hU hs
  obtain ⟨h1, h2, h3⟩ := h K hKU hK w hw hc hwK
  have e1 : ∀ z ∉ tsupport w, w z • g z = 0 := fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  have e2 : ∀ z ∉ tsupport w, fderiv ℝ w z v • f z = 0 := fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hz (tsupport_fderiv_subset ℝ h),
      zero_apply, zero_smul]
  have hwK' : tsupport w ⊆ K := hwK.trans interior_subset
  have key : ∀ {k : ℝ × ℝ → V}, (∀ z ∉ tsupport w, k z = 0) → IntegrableOn k K →
      IntegrableOn k U ∧ ∫ z in U, k z = ∫ z in K, k z := fun {k} hk hi =>
    ⟨((integrableOn_iff_integrable_of_support_subset fun z hz =>
      hwK' (by_contra fun h => hz (hk z h))).1 hi).integrableOn, by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => hk z fun h => hz (hs h),
        setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => hk z fun h => hz (hwK' h)]⟩
  exact ⟨(key e1 h1).1, (key e2 h2).1, by rw [(key e1 h1).2, (key e2 h2).2, h3]⟩

/-- A continuous field of linear maps on a compact set preserves the maps in `L^p`. -/
theorem memLp_clm_apply {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {p : ℝ≥0∞} {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {P : ℝ × ℝ → V →L[ℝ] V'} (hP : ContinuousOn P K) {f : ℝ × ℝ → V}
    (hf : MemLp f p (volume.restrict K)) : MemLp (fun z => P z (f z)) p (volume.restrict K) := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hP
  refine hf.of_le_mul (c := M) ((ContinuousLinearMap.id ℝ (V →L[ℝ] V')).aestronglyMeasurable_comp₂
    (hP.aestronglyMeasurable hK.measurableSet) hf.1) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  exact (P z).le_of_opNorm_le (hM z hz) _

/-- A continuous function on a compact set preserves the maps in `L^p`. -/
theorem memLp_continuousOn_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞}
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) {c : ℝ × ℝ → ℝ} (hc : ContinuousOn c K) {f : ℝ × ℝ → V}
    (hf : MemLp f p (volume.restrict K)) : MemLp (fun z => c z • f z) p (volume.restrict K) :=
  memLp_clm_apply hK (hc.smul (continuousOn_const (c := .id ℝ V))) hf

/-- A continuous function without zeros on a connected set has one sign. -/
theorem exists_sign {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsPreconnected U) {f : X → ℝ}
    (hf : ContinuousOn f U) (h : ∀ x ∈ U, f x ≠ 0) : ∃ ε : ℝ, ε * ε = 1 ∧ ∀ x ∈ U, 0 < ε * f x := by
  by_cases hpos : ∀ x ∈ U, 0 < f x
  · exact ⟨1, by norm_num, fun x hx => by simpa using hpos x hx⟩
  push Not at hpos
  obtain ⟨x₀, hx₀, h0⟩ := hpos
  refine ⟨-1, by norm_num, fun x hx => ?_⟩
  by_contra h1
  obtain ⟨y, hy, hy0⟩ := hU.intermediate_value hx₀ hx hf ⟨h0, by linarith⟩
  exact h y hy hy0

variable {J : Phase → Phase →L[ℝ] Phase} {x : Phase}

theorem turn_turn (hJ : ∀ v, J x (J x v) = -v) (a b : ℂ) (v : Phase) :
    turn J x a (turn J x b v) = turn J x (a * b) v := by
  simp only [turn, add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul, hJ,
    Complex.mul_re, Complex.mul_im]
  module

/-- **Interior regularity.**  Let `G` carry the complex structure `τ` of the domain to the standard
one, and let `F` be its inverse.  If `W` is a weak solution of the equation for `τ`, then `W ∘ F` is
smooth and holomorphic. -/
theorem contDiffOn_comp_of_weak {O : Set Phase} (hO : IsOpen O) (hJ : ContDiffOn ℝ ∞ J O)
    (hJJ : ∀ x ∈ O, ∀ v, J x (J x v) = -v) {U U' : Set (ℝ × ℝ)} (hU : IsOpen U) (hU' : IsOpen U')
    (hUc : IsPreconnected U') {F G : ℝ × ℝ → ℝ × ℝ} (hF : ContDiffOn ℝ ∞ F U)
    (hG : ContDiffOn ℝ ∞ G U') (hFU : MapsTo F U U') (hGU : MapsTo G U' U) (hGF : LeftInvOn G F U)
    (hFG : LeftInvOn F G U') {τ : ℝ × ℝ → ℂ}
    (hτ : ∀ p ∈ U', halfCoord (fderiv ℝ G p (0, 1)) + τ p * halfCoord (fderiv ℝ G p (1, 0)) = 0)
    {W gs gt : ℝ × ℝ → Phase} (hW : ContinuousOn W U') (hWO : MapsTo W U' O)
    (hgs : ∀ K ⊆ U', IsCompact K → MemLp gs 4 (volume.restrict K))
    (hgt : ∀ K ⊆ U', IsCompact K → MemLp gt 4 (volume.restrict K))
    (hs : HasWeakPartial U' (1, 0) W gs) (ht : HasWeakPartial U' (0, 1) W gt)
    (heq : ∀ᵐ p ∂volume.restrict U', gt p + turn J (W p) (τ p) (gs p) = 0) :
    ContDiffOn ℝ ∞ (W ∘ F) U ∧ ∀ z ∈ U, fderiv ℝ (W ∘ F) z (0, 1) +
      J (W (F z)) (fderiv ℝ (W ∘ F) z (1, 0)) = 0 := by
  have hinj : ∀ p ∈ U', ∀ e, fderiv ℝ F (G p) (fderiv ℝ G p e) = e := fun p hp e =>
    BorderedFloer.Strips.fderiv_comp_inverse hU hU' hF hG hGU hFG hp e
  have hdet : ∀ p ∈ U', (fderiv ℝ G p).det ≠ 0 := fun p hp h0 =>
    LinearMap.bot_lt_ker_of_det_eq_zero h0 |>.ne' (LinearMap.ker_eq_bot.2
      (Function.LeftInverse.injective (g := fderiv ℝ F (G p)) (hinj p hp)))
  obtain ⟨ε, hε, hpos⟩ := exists_sign hUc (f := fun p => (fderiv ℝ G p).det)
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      (hG.continuousOn_fderiv_of_isOpen hU' (by simp))) hdet
  set R : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap (ε • ContinuousLinearMap.id ℝ ℝ) with hR
  have hRR : ∀ p, R (R p) = p := fun p => by
    ext <;> simp [hR, ← mul_assoc, hε]
  have hRU : IsOpen (R ⁻¹' U) := hU.preimage R.continuous
  have hRG : ∀ p ∈ U', HasFDerivAt (fun p => R (G p)) (R.comp (fderiv ℝ G p)) p := fun p hp =>
    R.hasFDerivAt.comp p ((hG.contDiffAt (hU'.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hF₁ : ContDiffOn ℝ ∞ (fun z => F (R z)) (R ⁻¹' U) :=
    hF.comp R.contDiff.contDiffOn fun z hz => hz
  have hG₁ : ContDiffOn ℝ ∞ (fun p => R (G p)) U' := R.contDiff.comp_contDiffOn hG
  have hFU₁ : MapsTo (fun z => F (R z)) (R ⁻¹' U) U' := fun z hz => hFU hz
  have hGU₁ : MapsTo (fun p => R (G p)) U' (R ⁻¹' U) := fun p hp => by
    rw [mem_preimage, hRR]
    exact hGU hp
  have hGF₁ : LeftInvOn (fun p => R (G p)) (fun z => F (R z)) (R ⁻¹' U) := fun z hz => by
    simp only [hGF (show R z ∈ U from hz), hRR]
  have hFG₁ : LeftInvOn (fun z => F (R z)) (fun p => R (G p)) U' := fun p hp => by
    simp only [hRR, hFG hp]
  have hweak := fun e => BorderedFloer.Strips.hasWeakPartial_comp_diffeo hRU hU' hF₁ hG₁ hFU₁ hGU₁
    hGF₁ hFG₁ (fun q hq => by
      have hR' : R.det = ε := by
        rw [BorderedFloer.Strips.det_plane]
        simp [hR]
      have hmul : (R.comp (fderiv ℝ G q)).det = R.det * (fderiv ℝ G q).det :=
        LinearMap.det_comp _ _
      rw [(hRG q hq).fderiv, hmul, hR']
      exact hpos q hq) hs ht e
  have hdF : ContinuousOn (fderiv ℝ fun z => F (R z)) (R ⁻¹' U) :=
    hF₁.continuousOn_fderiv_of_isOpen hRU (by simp)
  have hmem : ∀ e, ∀ K ⊆ R ⁻¹' U, IsCompact K → MemLp (fun z =>
      (fderiv ℝ (fun z => F (R z)) z e).1 • gs (F (R z)) +
        (fderiv ℝ (fun z => F (R z)) z e).2 • gt (F (R z))) 4 (volume.restrict K) :=
    fun e K hKU hK => (memLp_continuousOn_smul hK ((hdF.mono hKU).clm_apply continuousOn_const).fst
      (BorderedFloer.Strips.memLp_comp_diffeo hRU hU' hF₁ hG₁ hFU₁ hGF₁ hgs hKU hK)).add
        (memLp_continuousOn_smul hK ((hdF.mono hKU).clm_apply continuousOn_const).snd
          (BorderedFloer.Strips.memLp_comp_diffeo hRU hU' hF₁ hG₁ hFU₁ hGF₁ hgt hKU hK))
  obtain ⟨h1, h2⟩ := contDiffOn_of_weak_quasilinear (p := 4) (by norm_num) (by simp) hRU
    (O := univ ×ˢ O) (isOpen_univ.prod hO) (A := fun x => -ε • J x.2) (B := fun _ => 0)
    ((hJ.comp contDiffOn_snd fun x hx => hx.2).const_smul _) contDiffOn_const
    (fun x hx v => by
      simp [hJJ _ hx.2, smul_smul, hε]) (u := fun z => W (F (R z))) (hW.comp hF₁.continuousOn hFU₁)
    (fun z hz => ⟨mem_univ _, hWO (hFU₁ hz)⟩) (hmem (1, 0)) (hmem (0, 1)) (hweak (1, 0))
    (hweak (0, 1)) (by
      filter_upwards [BorderedFloer.Strips.ae_comp_diffeo hRU hU' hG₁ hFU₁ hGF₁ heq,
        ae_restrict_mem hRU.measurableSet] with z hz hzU
      have hp := hFU₁ hzU
      set p := F (R z) with hp'
      set A := fderiv ℝ G p with hA
      set c := halfCoord (A (1, 0)) with hc
      have hc0 : c ≠ 0 := fun h0 => by
        have h1 : A (1, 0) = 0 := halfCoord.injective (by rw [← hc, h0, map_zero])
        have h2 := hinj p hp (1, 0)
        rw [← hA, h1, map_zero] at h2
        exact zero_ne_one (congrArg Prod.fst h2)
      have key : ∀ a : ℝ × ℝ, a.1 • gs p + a.2 • gt p = turn J (W p) (halfCoord (A a) / c) (gs p) :=
        fun a => by
        have h1 : halfCoord (A a) = (a.1 - a.2 * τ p) * c := by
          rw [show a = a.1 • ((1, 0) : ℝ × ℝ) + a.2 • ((0, 1) : ℝ × ℝ) by ext <;> simp, map_add,
            map_smul, map_smul, map_add, map_smul, map_smul, eq_neg_of_add_eq_zero_left (hτ p hp)]
          simp
          ring
        rw [h1, mul_div_cancel_right₀ _ hc0, eq_neg_of_add_eq_zero_left hz]
        simp only [turn, add_apply, smul_apply, ContinuousLinearMap.id_apply, Complex.sub_re,
          Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofReal_mul,
          Complex.im_ofReal_mul]
        module
      have hd : ∀ e, A (fderiv ℝ (fun z => F (R z)) z e) = R e := fun e => by
        have h1 := BorderedFloer.Strips.fderiv_comp_inverse hU' hRU hG₁ hF₁ hFU₁ hGF₁ hzU e
        rw [(hRG p hp).fderiv] at h1
        rw [← hRR (A _)]
        exact congrArg R h1
      have hR0 : halfCoord (R (1, 0)) = Complex.I := by
        apply Complex.ext <;> simp [hR, halfCoord_re, halfCoord_im]
      have hR1 : halfCoord (R (0, 1)) = ε := by
        apply Complex.ext <;> simp [hR, halfCoord_re, halfCoord_im]
      have hJ1 : ∀ v, -ε • J (W p) v = turn J (W p) (-ε * Complex.I) v := fun v => by simp [turn]
      have hεC : (ε : ℂ) * ε = 1 := by exact_mod_cast hε
      simp only [key, hd, hR0, hR1]
      rw [smul_apply, hJ1, turn_turn (hJJ _ (hWO hp)),
        show (-ε * Complex.I * (ε / c) : ℂ) = -(Complex.I / c) by
          linear_combination (-(Complex.I / c)) * hεC]
      simp [turn]
      module)
  have hWF : W ∘ F = (fun z => W (F (R z))) ∘ R := funext fun z => by simp [hRR]
  have hUR : MapsTo R U (R ⁻¹' U) := fun z hz => by rwa [mem_preimage, hRR]
  refine ⟨hWF ▸ h1.comp R.contDiff.contDiffOn hUR, fun z hz => ?_⟩
  have h3 : ∀ e, fderiv ℝ (W ∘ F) z e = fderiv ℝ (fun z => W (F (R z))) (R z) (R e) := fun e => by
    rw [hWF, (((h1.contDiffAt (hRU.mem_nhds (hUR hz))).differentiableAt
      (by simp)).hasFDerivAt.comp z R.hasFDerivAt).fderiv]
    rfl
  have h4 := h2 (R z) (hUR hz)
  simp only [hRR] at h4
  rw [h3, h3, show R (1, 0) = (1, 0) by simp [hR],
    show R (0, 1) = ε • ((0, 1) : ℝ × ℝ) by simp [hR], map_smul, eq_neg_of_add_eq_zero_left h4,
    smul_apply, map_neg, map_smul, hJJ _ (hWO (hFU hz))]
  module

end KnotContact
