/-
A quasiconformal map cannot both preserve and reverse the orientation.
-/
import Canon.Lemmas.Hyperbolic.Reflection.TileConical
import Canon.Lemmas.Kleinian.Gluing.ReversingQuasiconformal
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Parity of quasiconformal maps

If an injective map is reversing quasiconformal on an open set and so is it after conjugation of
its argument, then its weak derivatives satisfy `‖q‖ ≤ k ‖p‖` and `‖p‖ ≤ k ‖q‖`, so they vanish,
it is holomorphic and antiholomorphic, and hence constant, which it is not.  So isometries on the
two sides which such a map intertwines preserve or reverse the orientation together.

## Main results

* `Kleinian.Gluing.eq_empty_of_reversing_comp_conjSphere`: the set is empty.
* `Kleinian.Gluing.IsReversingQuasiconformalOn.orientationPreserving_iff`: intertwined isometries
  have the same parity.
-/

open Complex Filter Function Hyperbolic MeasureTheory Metric Set Topology
open scoped MatrixGroups OnePoint ComplexConjugate
open StableMappingClass.Moduli MeasurableRiemann Kleinian.Deformation
open Kleinian.Uniformisation (conjSphere conjSphere_conjSphere)

noncomputable section

namespace Kleinian.Gluing

/-- Local weak derivatives are determined almost everywhere. -/
theorem ae_eq_on_of_integral_eq {W : Set ℂ} (hW : IsOpen W) {a b : ℂ → ℂ}
    (ha : ∀ K ⊆ W, IsCompact K → MemLp a 2 (volume.restrict K))
    (hb : ∀ K ⊆ W, IsCompact K → MemLp b 2 (volume.restrict K))
    (h : ∀ φ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ W →
      ∫ z, a z * φ z = ∫ z, b z * φ z) :
    ∀ᵐ z, z ∈ W → a z = b z := by
  have hint : ∀ {r : ℂ → ℂ}, (∀ K ⊆ W, IsCompact K → MemLp r 2 (volume.restrict K)) →
      ∀ {K : Set ℂ}, K ⊆ W → IsCompact K → IntegrableOn r K := fun {r} hr {K} hK hKc => by
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hKc.measure_ne_top
    exact (hr K hK hKc).integrable one_le_two
  have := hW.ae_eq_zero_of_integral_contDiff_smul_eq_zero (f := fun z => a z - b z)
    ((locallyIntegrableOn_iff hW.isLocallyClosed).2 fun K hK hKc =>
      (hint ha hK hKc).sub (hint hb hK hKc)) fun g hg hgc hgs => ?_
  · exact this.mono fun z hz hzW => sub_eq_zero.1 (hz hzW)
  · set φ : ℂ → ℂ := fun z => (g z : ℂ)
    have hφs : tsupport φ = tsupport g := by simp [tsupport, Function.support, φ]
    have hφc : HasCompactSupport φ := hgc.comp_left ofReal_zero
    have hi : ∀ {r : ℂ → ℂ}, (∀ K ⊆ W, IsCompact K → MemLp r 2 (volume.restrict K)) →
        Integrable fun z => r z * φ z := fun {r} hr => by
      refine (integrableOn_iff_integrable_of_support_subset fun z hz =>
        subset_tsupport φ fun e => hz (by simp [e])).1 ?_
      exact (hint hr (hφs ▸ hgs) hφc.isCompact).mul_continuousOn
        (continuous_ofReal.comp hg.continuous).continuousOn hφc.isCompact
    calc ∫ z, g z • (a z - b z) = ∫ z, (a z * φ z - b z * φ z) :=
          integral_congr_ae (ae_of_all _ fun z => by simp only [φ, Complex.real_smul]; ring)
      _ = 0 := by
          rw [integral_sub (hi ha) (hi hb), h φ (ofRealCLM.contDiff.comp hg) hφc (hφs ▸ hgs),
            sub_self]

variable {f : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)}

/-- **A map is not reversing in both senses.** -/
theorem eq_empty_of_reversing_comp_conjSphere (hf : IsReversingQuasiconformalOn f U)
    (hf' : IsReversingQuasiconformalOn (fun x => f (conjSphere x)) (conjSphere '' U))
    (hU : IsOpen U) (hc : ContinuousOn f U) (hi : InjOn f U) : U = ∅ := by
  by_contra hne
  obtain ⟨k, ⟨h₀, h₁⟩, p, q, hmem, hl, hr, hb⟩ := hf
  obtain ⟨k', ⟨h₀', h₁'⟩, p', q', hmem', hl', hr', hb'⟩ := hf'
  set W := {z : ℂ | (z : OnePoint ℂ) ∈ U ∧ f z ≠ ∞}
  set g : ℂ → ℂ := fun z => conj ((f z).getD 0)
  set W' := {z : ℂ | (z : OnePoint ℂ) ∈ conjSphere '' U ∧ f (conjSphere z) ≠ ∞}
  have hW : IsOpen W := isOpen_finitePart hU hc
  have hWW' : ∀ w, w ∈ W' ↔ conj w ∈ W := fun w => by
    simp only [W, W', mem_ofPred_eq, Uniformisation.conjSphere_coe]
    refine and_congr_left fun _ => ⟨?_, fun h => ⟨_, h, by simp⟩⟩
    rintro ⟨x, hx, e⟩
    have := congrArg conjSphere e
    rw [conjSphere_conjSphere, Uniformisation.conjSphere_coe] at this
    rwa [this] at hx
  have hmp := measurePreserving_conj
  have he : MeasurableEmbedding (conj : ℂ → ℂ) := conjLIE.toHomeomorph.measurableEmbedding
  -- the derivatives of the conjugated map give derivatives of `g`
  have hswap : ∀ φ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ W →
      (∫ z, g z * wirtinger φ z = -∫ z, q' (conj z) * φ z) ∧
        ∫ z, g z * wirtingerBar φ z = -∫ z, p' (conj z) * φ z := by
    intro φ hφ hφc hs
    set ψ : ℂ → ℂ := fun w => φ (conj w) with hψ
    have hψd : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp conjCLE.contDiff
    have hψc : HasCompactSupport ψ := hφc.comp_homeomorph conjLIE.toHomeomorph
    have hψs : tsupport ψ ⊆ W' := fun w hw => (hWW' w).2 (hs (by
      have := tsupport_comp_subset_preimage φ (f := fun w : ℂ => conj w) continuous_conj hw
      exact this))
    have hw : ∀ z, wirtinger ψ z = wirtingerBar φ (conj z) ∧
        wirtingerBar ψ z = wirtinger φ (conj z) := fun z => by
      obtain ⟨c1, c2⟩ := wirtinger_comp (g := fun w : ℂ => conj w) (z := z)
        ((hφ.differentiable (by simp)) (conj z)) conjCLE.differentiableAt
      have d1 : wirtinger (fun w : ℂ => conj w) z = 0 ∧
          wirtingerBar (fun w : ℂ => conj w) z = 1 :=
        eq_wirtinger_of_fderiv_apply fun v => by
          rw [show (fun w : ℂ => conj w) = ⇑(conjCLE : ℂ →L[ℝ] ℂ) from rfl,
            ContinuousLinearMap.fderiv]
          simp
      rw [d1.1, d1.2] at c1 c2
      exact ⟨c1.trans (by simp), c2.trans (by simp)⟩
    have hg : ∀ z : ℂ, conj ((f (conjSphere z)).getD 0) = g (conj z) := fun z => rfl
    have e : ∀ a b : ℂ → ℂ, ∫ z, a z * b z = ∫ z, a (conj z) * b (conj z) := fun a b =>
      (hmp.integral_comp he fun z => a z * b z).symm
    constructor
    · rw [e g (wirtinger φ), show (fun z => g (conj z) * wirtinger φ (conj z)) =
        fun z : ℂ => conj ((f (conjSphere z)).getD 0) * wirtingerBar ψ z from
        funext fun z => by rw [(hw z).2, hg], hr' ψ hψd hψc hψs, e (fun z => q' (conj z)) φ]
      simp [ψ]
    · rw [e g (wirtingerBar φ), show (fun z => g (conj z) * wirtingerBar φ (conj z)) =
        fun z : ℂ => conj ((f (conjSphere z)).getD 0) * wirtinger ψ z from
        funext fun z => by rw [(hw z).1, hg], hl' ψ hψd hψc hψs, e (fun z => p' (conj z)) φ]
      simp [ψ]
  have hmemc : ∀ {r : ℂ → ℂ}, (∀ K ⊆ W', IsCompact K → MemLp r 2 (volume.restrict K)) →
      ∀ K ⊆ W, IsCompact K → MemLp (fun z => r (conj z)) 2 (volume.restrict K) :=
    fun {r} hr K hK hKc => by
      have hmp' := hmp.restrict_preimage_emb he (conj '' K)
      rw [preimage_image_eq _ (starRingEnd ℂ).injective] at hmp'
      refine (hr _ ?_ (hKc.image continuous_conj)).comp_measurePreserving hmp'
      rintro _ ⟨z, hz, rfl⟩
      exact (hWW' _).2 (by simpa using hK hz)
  have hp := ae_eq_on_of_integral_eq hW (fun K h h' => (hmem K h h').1)
    (hmemc fun K h h' => (hmem' K h h').2) fun φ hφ hφc hs =>
      neg_injective ((hl φ hφ hφc hs).symm.trans (hswap φ hφ hφc hs).1)
  have hq := ae_eq_on_of_integral_eq hW (fun K h h' => (hmem K h h').2)
    (hmemc fun K h h' => (hmem' K h h').1) fun φ hφ hφc hs =>
      neg_injective ((hr φ hφ hφc hs).symm.trans (hswap φ hφ hφc hs).2)
  have hzero : ∀ᵐ z, z ∈ W → p z = 0 ∧ q z = 0 := by
    have hb₀ := (ae_restrict_iff' hW.measurableSet).1 hb
    have hW'm : MeasurableSet W' :=
      (show W' = (conj : ℂ → ℂ) ⁻¹' W from Set.ext hWW') ▸
        (hW.preimage continuous_conj).measurableSet
    have hb₁ := hmp.quasiMeasurePreserving.ae ((ae_restrict_iff' hW'm).1 hb')
    filter_upwards [hb₀, hb₁, hp, hq] with z h1 h2 e1 e2 hz
    have h2' := h2 ((hWW' _).2 (by simpa using hz))
    rw [← e1 hz, ← e2 hz] at h2'
    have h1' := h1 hz
    have hp0 : ‖p z‖ ≤ k' * k * ‖p z‖ := by
      refine h2'.trans ?_
      rw [mul_assoc]
      gcongr
    have : p z = 0 := norm_le_zero_iff.1 (by
      have hkk : k' * k < 1 := by nlinarith [mul_le_of_le_one_left h₀ h₁'.le]
      nlinarith [norm_nonneg (p z)])
    exact ⟨this, norm_le_zero_iff.1 (by simpa [this] using h1')⟩
  -- so the map is holomorphic and antiholomorphic
  have hgc : ContinuousOn g W := fun z hz =>
    (Complex.continuous_conj.continuousAt.comp (continuousAt_getD
      ((hc.continuousAt (hU.mem_nhds hz.1)).comp OnePoint.continuous_coe.continuousAt)
      hz.2)).continuousWithinAt
  have hol : ∀ {W₀ : Set ℂ} {g₀ r₀ s₀ : ℂ → ℂ}, IsOpen W₀ → ContinuousOn g₀ W₀ →
      (∀ K ⊆ W₀, IsCompact K → MemLp r₀ 2 (volume.restrict K) ∧
        MemLp s₀ 2 (volume.restrict K)) →
      (∀ φ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ W₀ →
        ∫ z, g₀ z * wirtinger φ z = -∫ z, r₀ z * φ z) →
      (∀ φ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ W₀ →
        ∫ z, g₀ z * wirtingerBar φ z = -∫ z, s₀ z * φ z) →
      (∀ᵐ z, z ∈ W₀ → s₀ z = 0) → DifferentiableOn ℂ g₀ W₀ := by
    intro W₀ g₀ r₀ s₀ hW₀ hg₀ hm hl₀ hr₀ hs₀
    obtain ⟨F, hF, hd⟩ := exists_differentiableOn_factor le_rfl zero_lt_one hW₀ hg₀ hm hl₀ hr₀
      ((ae_restrict_iff' hW₀.measurableSet).2 (hs₀.mono fun z hz hzW => by simp [hz hzW]))
    rw [hF.eq_refl] at hd
    simpa using hd
  have hd1 : DifferentiableOn ℂ g W :=
    hol hW hgc hmem hl hr (hzero.mono fun z hz hzW => (hz hzW).2)
  have hW'o : IsOpen W' :=
    (show W' = (conj : ℂ → ℂ) ⁻¹' W from Set.ext hWW') ▸ hW.preimage continuous_conj
  have hd2 : DifferentiableOn ℂ (fun z => g (conj z)) W' := by
    refine hol hW'o (hgc.comp continuous_conj.continuousOn fun z hz => (hWW' z).1 hz) hmem' hl' hr'
      ?_
    filter_upwards [hmp.quasiMeasurePreserving.ae hzero, hmp.quasiMeasurePreserving.ae hp]
      with z h1 h2 hz
    have h2' := h2 ((hWW' z).1 hz)
    rw [Complex.conj_conj, (h1 ((hWW' z).1 hz)).1] at h2'
    exact h2'.symm
  -- an injective such map does not exist
  obtain ⟨z₀, hz₀⟩ : W.Nonempty := by
    have hinf : ((↑) ⁻¹' U : Set ℂ).Infinite := by
      obtain ⟨z, hz⟩ := OnePoint.denseRange_coe.exists_mem_open hU (nonempty_iff_ne_empty.2 hne)
      exact infinite_of_mem_nhds z ((hU.preimage OnePoint.continuous_coe).mem_nhds hz)
    have hsub : {z : ℂ | (z : OnePoint ℂ) ∈ U ∧ f z = ∞}.Subsingleton := fun a ha b hb =>
      OnePoint.coe_injective (hi ha.1 hb.1 (ha.2.trans hb.2.symm))
    obtain ⟨z, hz, hz'⟩ := hinf.exists_notMem_finset hsub.finite.toFinset
    exact ⟨z, hz, fun e => hz' (hsub.finite.mem_toFinset.2 ⟨hz, e⟩)⟩
  have hgi : InjOn g W := fun a ha b hb e => OnePoint.coe_injective (hi ha.1 hb.1 (by
    rw [← coe_getD ha.2, ← coe_getD hb.2]
    exact congrArg _ ((starRingEnd ℂ).injective e)))
  refine deriv_ne_zero_of_injOn hW hd1 hgi hz₀ ?_
  have e1 := (wirtinger_of_differentiableAt (hd1.differentiableAt (hW.mem_nhds hz₀))).1
  have hz₀' : conj z₀ ∈ W' := (hWW' _).2 (by simpa using hz₀)
  have h2 := hd2.differentiableAt (hW'o.mem_nhds hz₀')
  obtain ⟨c1, -⟩ := wirtinger_comp (f := fun z => g (conj z)) (g := fun w : ℂ => conj w) (z := z₀)
    (h2.restrictScalars ℝ) conjCLE.differentiableAt
  have d1 : wirtinger (fun w : ℂ => conj w) z₀ = 0 ∧
      wirtingerBar (fun w : ℂ => conj w) z₀ = 1 :=
    eq_wirtinger_of_fderiv_apply fun v => by
      rw [show (fun w : ℂ => conj w) = ⇑(conjCLE : ℂ →L[ℝ] ℂ) from rfl, ContinuousLinearMap.fderiv]
      simp
  rw [d1.1, (wirtinger_of_differentiableAt h2).2] at c1
  rw [← e1, show g = (fun z => g (conj z)) ∘ fun w : ℂ => conj w from funext fun z => by simp, c1]
  simp

/-- **Parity.**  Isometries intertwined by a reversing quasiconformal map of a nonempty open set
preserve or reverse the orientation together. -/
theorem IsReversingQuasiconformalOn.orientationPreserving_iff
    (hf : IsReversingQuasiconformalOn f U) (hU : IsOpen U) (hne : U.Nonempty)
    (hc : ContinuousOn f U) (hi : InjOn f U) {g g' : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hgU : sphereMap g '' U = U) (hcar : ∀ x ∈ U, f (sphereMap g x) = sphereMap g' (f x)) :
    g ∈ orientationPreserving ↔ g' ∈ orientationPreserving := by
  by_contra hcon
  have hinv : sphereMap g⁻¹ '' U = U := by
    conv_lhs => rw [← hgU, image_image]
    simp [sphereMap_inv_apply]
  have hfix : ∀ x ∈ U, sphereMap g' (f (sphereMap g⁻¹ x)) = f x := fun x hx => by
    rw [← hcar _ (hinv ▸ mem_image_of_mem _ hx), sphereMap_apply_inv]
  -- one of the two reversed by an extra conjugation
  have hg : g ∈ orientationPreserving ↔ g' * reflection ∈ orientationPreserving := by
    constructor
    · intro h
      exact mul_mem_orientationPreserving_iff.2 (iff_of_false (fun h' => hcon (iff_of_true h h'))
        reflection_notMem_orientationPreserving)
    · intro h
      by_contra hg
      refine hcon (iff_of_false hg fun h' => reflection_notMem_orientationPreserving ?_)
      exact (Subgroup.mul_mem_cancel_left orientationPreserving h').1 h
  have h1 := hf.conj_isometries hU hc hi hg
  rw [hgU] at h1
  set f₁ := fun x => sphereMap (g' * reflection) (f (sphereMap g⁻¹ x))
  have hf₁ : ∀ x ∈ U, f₁ x = sphereMap g' (conjSphere (sphereMap g'⁻¹ (f x))) := fun x hx => by
    simp only [f₁, sphereMap_mul, sphereMap_reflection, ← conjSphere_eq_map]
    rw [← hfix x hx, sphereMap_inv_apply]
  obtain ⟨C, hC⟩ : ∃ C : SL(2, ℂ), ∀ y,
      sphereMap g' (conjSphere (sphereMap g'⁻¹ y)) = moebiusAtInfinity C (conjSphere y) := by
    obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection g'
    · refine ⟨A * Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A⁻¹, fun y => ?_⟩
      rw [sphereMap_moebius, ← map_inv, sphereMap_moebius, conjSphere_moebiusAtInfinity_map,
        moebiusAtInfinity_mul]
    · refine ⟨A * Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A⁻¹, fun y => ?_⟩
      rw [sphereMap_mul, sphereMap_moebius, sphereMap_reflection, ← conjSphere_eq_map, mul_inv_rev,
        sphereMap_mul, sphereMap_inv_reflection, ← map_inv, sphereMap_moebius,
        conjSphere_conjSphere, conjSphere_moebiusAtInfinity_map, moebiusAtInfinity_mul]
  have hc1 : ContinuousOn f₁ U := by
    refine (((continuous_sphereMap g').comp (conjSphere.continuous.comp
      (continuous_sphereMap g'⁻¹))).comp_continuousOn hc).congr hf₁
  have hi1 : InjOn f₁ U := fun x hx y hy e => by
    rw [hf₁ x hx, hf₁ y hy, hC, hC] at e
    exact hi hx hy (conjSphere.injective ((moebiusHomeomorph C).injective e))
  -- so `conj ∘ f` and then `f ∘ conj` are reversing
  have h2 := h1.moebius_moebius hU hc1 hi1 C⁻¹ 1
  simp only [inv_one, moebiusAtInfinity_one, image_id'] at h2
  have h2' : IsReversingQuasiconformalOn (fun x => conjSphere (f x)) U :=
    h2.congr fun x hx => by simp only [hf₁ x hx, hC, moebiusAtInfinity_inv_apply]
  have h3 := h2'.conj_conj hU (conjSphere.continuous.comp_continuousOn hc)
    fun x hx y hy e => hi hx hy (conjSphere.injective e)
  simp only [conjSphere_conjSphere] at h3
  exact hne.ne_empty (eq_empty_of_reversing_comp_conjSphere hf h3 hU hc hi)

end Kleinian.Gluing
