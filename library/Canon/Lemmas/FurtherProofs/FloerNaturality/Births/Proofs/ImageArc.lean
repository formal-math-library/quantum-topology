/-
The arcs of any two dual circles that cross straight are equivalent.
-/
import Canon.Lemmas.Manifold.ImplantDiffeotopy
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ArcTube

/-!
# Moving the arcs of dual circles

The arc of a dual circle that crosses straight is carried to that of any other one by a
diffeomorphism of the capped surface that is the identity near the two new points, and is isotopic
to the identity with the basepoint and the first of these points at rest.

Route: both arcs are shrunk, in planes about them, towards the first point. There the two planes
agree.

## Main results

* `FurtherProofs.FloerNaturality.Cut.Dual.exists_image_arc`.
-/

noncomputable section

open Set Function Filter Topology Canon
open Homeomorph (fixing IsotopicThrough)
open scoped Manifold ContDiff RealInnerProductSpace

namespace FurtherProofs.FloerNaturality

/-- A ball is shrunk towards its centre by an isotopy that rests off a larger ball. -/
theorem exists_shrink {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ k l : ℝ → E → E, ContDiff ℝ ∞ (fun p : ℝ × E => k p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × E => l p.1 p.2) ∧ (∀ s z, k s (l s z) = z) ∧
      (∀ s z, l s (k s z) = z) ∧ (∀ z, k 0 z = z) ∧ (∀ s, k s 0 = 0) ∧
      (∀ s, ∀ z ∉ Metric.closedBall (0 : E) 4, k s z = z) ∧ ∀ z, ‖z‖ ≤ 3 → k 1 z = ε • z := by
  set χ := MonotoneInterpolation.switch 9 16 with hχ
  have hχs : ContDiff ℝ ∞ χ := MonotoneInterpolation.contDiff_switch _ _
  have hχm : Monotone χ := MonotoneInterpolation.monotone_switch (by norm_num)
  set σ : ℝ → ℝ := fun s => (1 - ε) * Real.smoothTransition s with hσ
  have hσ0 : ∀ s, 0 ≤ σ s := fun s =>
    mul_nonneg (sub_nonneg.2 hε1) (Real.smoothTransition.nonneg s)
  have hσ1 : ∀ s, σ s ≤ 1 - ε := fun s =>
    mul_le_of_le_one_right (sub_nonneg.2 hε1) (Real.smoothTransition.le_one s)
  set a : ℝ → ℝ → ℝ := fun s y => 1 - σ s + σ s * χ y with ha
  have hapos : ∀ s y, ε ≤ a s y := fun s y => by
    have := mul_nonneg (hσ0 s) (MonotoneInterpolation.switch_nonneg 9 16 y)
    show ε ≤ 1 - σ s + σ s * χ y
    exact le_add_of_le_of_nonneg (le_sub_comm.1 (hσ1 s)) this
  have ham : ∀ s, Monotone (a s) := fun s y y' h =>
    add_le_add_right (mul_le_mul_of_nonneg_left (hχm h) (hσ0 s)) _
  set k : ℝ → E → E := fun s z => a s (‖z‖ ^ 2) • z with hk
  have hσs : ContDiff ℝ ∞ σ := contDiff_const.mul Real.smoothTransition.contDiff
  have has : ContDiff ℝ ∞ fun p : ℝ × ℝ => a p.1 p.2 :=
    (contDiff_const.sub (hσs.comp contDiff_fst)).add
      ((hσs.comp contDiff_fst).mul (hχs.comp contDiff_snd))
  have hks : ContDiff ℝ ∞ fun p : ℝ × E => k p.1 p.2 :=
    (has.comp (contDiff_fst.prodMk ((contDiff_norm_sq ℝ).comp contDiff_snd))).smul contDiff_snd
  have hkn : ∀ s z, ‖k s z‖ = a s (‖z‖ ^ 2) * ‖z‖ := fun s z => by
    rw [hk, norm_smul, Real.norm_of_nonneg (hε.le.trans (hapos s _))]
  have hb : ∀ s, Bijective (k s) := fun s => by
    refine ⟨fun z w h => ?_, fun y => ?_⟩
    · have h1 : ‖z‖ = ‖w‖ := by
        have h2 := (hkn s z).symm.trans ((congrArg norm h).trans (hkn s w))
        have h3 : ∀ x y : ℝ, 0 ≤ x → x < y → a s (x ^ 2) * x < a s (y ^ 2) * y := fun x y hx hxy =>
          mul_lt_mul' (ham s (by gcongr)) hxy hx (hε.trans_le (hapos s _))
        rcases lt_trichotomy ‖z‖ ‖w‖ with h4 | h4 | h4
        · exact absurd h2 (h3 _ _ (norm_nonneg _) h4).ne
        · exact h4
        · exact absurd h2 (h3 _ _ (norm_nonneg _) h4).ne'
      have h2 : a s (‖z‖ ^ 2) • z = a s (‖w‖ ^ 2) • w := h
      rw [h1] at h2
      exact smul_right_injective E (hε.trans_le (hapos s _)).ne' h2
    · rcases eq_or_ne y 0 with rfl | hy
      · exact ⟨0, smul_zero _⟩
      have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
      have hc : Continuous fun r : ℝ => a s (r ^ 2) * r :=
        (has.continuous.comp (continuous_const.prodMk (continuous_pow 2))).mul continuous_id
      obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ ‖y‖ / ε by positivity)
        hc.continuousOn (show ‖y‖ ∈ Icc _ _ from ⟨by simp, by
          have := mul_le_mul_of_nonneg_right (hapos s ((‖y‖ / ε) ^ 2))
            (show 0 ≤ ‖y‖ / ε by positivity)
          rwa [mul_div_cancel₀ _ hε.ne'] at this⟩)
      refine ⟨(r / ‖y‖) • y, ?_⟩
      have h1 : ‖(r / ‖y‖) • y‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.1 hy'.le), div_mul_cancel₀ _ hy'.ne']
      rw [hk]
      simp only at hr' ⊢
      rw [h1, smul_smul, mul_div_assoc', hr', div_self hy'.ne', one_smul]
  have hd : ∀ s z, Injective (fderiv ℝ (k s) z) := fun s z => by
    have h1 : HasDerivAt (a s) (σ s * deriv χ (‖z‖ ^ 2)) (‖z‖ ^ 2) :=
      (((hχs.differentiable (by simp) _).hasDerivAt).const_mul _).const_add _
    have h2 : HasFDerivAt (fun z : E => a s (‖z‖ ^ 2)) _ z :=
      h1.comp_hasFDerivAt (h₂ := a s) z (hasStrictFDerivAt_norm_sq z).hasFDerivAt
    have h3 : HasFDerivAt (k s) _ z := h2.fun_smul (hasFDerivAt_id z)
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [h3.fderiv] at hv
    have h4 : a s (‖z‖ ^ 2) * ‖v‖ ^ 2 + σ s * deriv χ (‖z‖ ^ 2) * (2 * ⟪z, v⟫) * ⟪v, z⟫ = 0 := by
      simpa [inner_add_right, inner_smul_right] using congrArg (⟪v, ·⟫) hv
    have h5 : 0 ≤ σ s * deriv χ (‖z‖ ^ 2) := mul_nonneg (hσ0 s)
      (MonotoneInterpolation.deriv_switch_nonneg (by norm_num) _)
    rw [real_inner_comm] at h4
    by_contra h0
    have h6 := mul_pos (hε.trans_le (hapos s (‖z‖ ^ 2))) (pow_pos (norm_pos_iff.2 h0) 2)
    have h7 := mul_nonneg h5 (mul_self_nonneg ⟪v, z⟫)
    linarith
  obtain ⟨l, hl, hlk, hkl⟩ := exists_inverse_family hks hb hd
  refine ⟨k, l, hks, hl, hkl, hlk, fun z => ?_, fun s => smul_zero _, fun s z hz => ?_,
    fun z hz => ?_⟩
  · simp [hk, ha, hσ]
  · rw [mem_closedBall_zero_iff, not_le] at hz
    have : χ (‖z‖ ^ 2) = 1 := MonotoneInterpolation.switch_of_ge (by norm_num) (by nlinarith)
    simp [hk, ha, this]
  · have : χ (‖z‖ ^ 2) = 0 := MonotoneInterpolation.switch_of_le (by norm_num)
      (by nlinarith [norm_nonneg z])
    simp [hk, ha, hσ, this]

/-- A surface is shrunk in an embedded plane towards a point of it, by an isotopy that rests at the
point and off the plane. -/
theorem exists_shrink_plane {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {T : EuclideanSpace ℝ (Fin 2) → M}
    (hT : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ T) (hinj : Injective T) (c : EuclideanSpace ℝ (Fin 2))
    {w : M} (hw : w ∉ range T) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M, (∀ z, ‖z‖ ≤ 3 → Φ (T (c + z)) = T (c + ε • z)) ∧
      IsotopicThrough (fixing {w, T c}) Φ.toHomeomorph 1 := by
  obtain ⟨k, l, hk, hl, hkl, hlk, h0, hk0, hC, hkε⟩ :=
    exists_shrink (E := EuclideanSpace ℝ (Fin 2)) hε hε1
  have hsm : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)},
      ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => f p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
        fun p : ℝ × EuclideanSpace ℝ (Fin 2) => f p.1 p.2 := fun hf => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hf.contMDiff
  let τ : EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) :=
    ⟨Equiv.addLeft c, (contDiff_const.add contDiff_id).contMDiff,
      (contDiff_const.add contDiff_id).contMDiff⟩
  obtain ⟨Ξ, hΞ, hΞ0, hΞT, hΞC⟩ := Manifold.exists_diffeomorph_family_implant
    (I := 𝓡 2) (q := fun z => T (c + z)) (hinj.comp (add_right_injective c))
    (fun z => (τ.isLocalDiffeomorph z).comp _ _ (hT _)) (isCompact_closedBall 0 4) (hsm hk)
    (hsm hl) hkl hlk h0 hC
  refine ⟨Ξ 1, fun z hz => (hΞT 1 z).trans (by rw [hkε z hz]), Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun p => Ξ (1 - p.1) p.2, ?_⟩, fun x => ?_, fun x => ?_, fun t => ⟨(Ξ (1 - t)).toHomeomorph,
      ?_, fun x => rfl⟩⟩⟩
  · exact hΞ.continuous.comp ((continuous_const.sub
      (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  · simp
  · simp [hΞ0]
  · rintro x (rfl | rfl)
    · exact hΞC _ _ fun ⟨z, _, hz⟩ => hw ⟨_, hz⟩
    · simpa [hk0] using hΞT (1 - t) 0

open BasedSurface

variable {F : BasedSurface} {K : Cut F}

/-- The basepoint is not on the arc of a dual circle. -/
theorem Cut.Dual.point_notMem_arc (e : K.Dual) : K.base.point ∉ e.arc := by
  rintro (h | ⟨x, hx, h⟩)
  · exact K.cap.mapsTo_toFun K.notMem h
  · exact e.notMem (K.cap.leftInvOn.injOn hx.2 K.notMem h ▸ hx.1)

/-- **Moving arcs.** The arcs of two dual circles that cross straight are carried to each other by a
diffeomorphism that is the identity near the two new points, and is isotopic to the identity with
the basepoint and the first new point at rest. -/
theorem Cut.Dual.exists_image_arc {e e' : K.Dual} (he : e.IsStraight) (he' : e'.IsStraight) :
    ∃ h : Diffeo K.base K.base, (∀ z ∈ K.cap.centres, ∀ᶠ y in 𝓝 z, h y = y) ∧
      h '' e.arc = e'.arc ∧
      IsotopicThrough (fixing {K.base.point, K.cap.disc₁ 0}) h.toDiffeomorph.toHomeomorph 1 := by
  have hO : IsOpen ({K.base.point}ᶜ : Set K.base) := isClosed_singleton.isOpen_compl
  obtain ⟨T, hT, hinj, hTO, hTe, hT1, hT2⟩ := exists_tube he hO fun x hx h =>
    e.point_notMem_arc (h ▸ hx)
  obtain ⟨T', hT', hinj', hTO', hTe', hT1', hT2'⟩ := exists_tube he' hO fun x hx h =>
    e'.point_notMem_arc (h ▸ hx)
  set c : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0] with hc
  have hcv : ∀ v : EuclideanSpace ℝ (Fin 2), !₂[v 0 - 1, v 1] = c + v := fun v => by
    ext i
    fin_cases i <;> simp [hc, sub_eq_neg_add]
  have hnear : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), T (c + v) = T' (c + v) := by
    filter_upwards [hT1, hT1'] with v h1 h2
    rw [← hcv, h1, h2]
  obtain ⟨δ, hδ, hδT⟩ := Metric.eventually_nhds_iff.1 hnear
  set ε := min 1 (δ / 4) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  obtain ⟨Φ, hΦ, hΦi⟩ := exists_shrink_plane hT hinj c (fun h => hTO h rfl) hε0 (min_le_left _ _)
  obtain ⟨Φ', hΦ', hΦi'⟩ :=
    exists_shrink_plane hT' hinj' c (fun h => hTO' h rfl) hε0 (min_le_left _ _)
  have hTc : T c = K.cap.disc₁ 0 := by
    have := hT1.self_of_nhds
    rwa [hcv, add_zero] at this
  have hTc' : T' c = K.cap.disc₁ 0 := by
    have := hT1'.self_of_nhds
    rwa [hcv, add_zero] at this
  rw [hTc] at hΦi
  rw [hTc'] at hΦi'
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin 2), |v 0| ≤ 5 / 2 → |v 1| ≤ 1 → ‖v‖ ≤ 3 := by
    intro v h0 h1
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num), Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)]
  -- the composite is one plane after the other
  have hcomp : ∀ v, ‖v - c‖ ≤ 3 → Φ'.symm (Φ (T v)) = T' v := fun v hv => by
    have h1 := hΦ _ hv
    have h2 := hΦ' _ hv
    rw [add_sub_cancel] at h1 h2
    rw [h1, hδT, ← h2, Φ'.symm_apply_apply]
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hε0.le]
    calc ε * ‖v - c‖ ≤ δ / 4 * 3 := by gcongr; exact min_le_right _ _
      _ < δ := by linarith
  have hn : ∀ b, map (K.disc b) (𝓝 0) = 𝓝 (K.disc b 0) := fun b =>
    (K.isLocalDiffeomorph_disc b).isLocalHomeomorph.map_nhds_eq 0
  have h₁ : ∀ᶠ y in 𝓝 (K.disc true 0), Φ'.symm (Φ y) = y := by
    rw [← hn, eventually_map]
    filter_upwards [hT1, hT1', Metric.closedBall_mem_nhds _ (by norm_num : (0 : ℝ) < 3)]
      with v h1 h2 h3
    exact (congrArg (Φ'.symm ∘ Φ) h1.symm).trans ((hcomp _ (by simpa [hcv] using h3)).trans h2)
  have h₂ : ∀ᶠ y in 𝓝 (K.disc false 0), Φ'.symm (Φ y) = y := by
    rw [← hn, eventually_map]
    have h4 : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), ‖!₂[1 - v 0, v 1] - c‖ ≤ 3 := by
      filter_upwards [Metric.closedBall_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2)] with v hv
      have hv' := mem_closedBall_zero_iff.1 hv
      obtain ⟨h1, h2⟩ := abs_le.1 ((PiLp.norm_apply_le v 0).trans hv')
      have h3 := (PiLp.norm_apply_le v 1).trans hv'
      rw [Real.norm_eq_abs] at h3
      refine hnorm _ (abs_le.2 ?_) ?_
      · show -(5 / 2) ≤ 1 - v 0 - -1 ∧ 1 - v 0 - -1 ≤ 5 / 2
        constructor <;> linarith
      · show |v 1 - 0| ≤ 1
        rw [sub_zero]
        exact h3.trans (by norm_num)
    filter_upwards [hT2, hT2', h4] with v h1 h2 h3
    exact (congrArg (Φ'.symm ∘ Φ) h1.symm).trans ((hcomp _ h3).trans h2)
  have hw : Φ'.symm (Φ K.base.point) = K.base.point :=
    (hΦi'.inv_one.mul_one hΦi).mem_left _ (.inl rfl)
  obtain ⟨h, hh⟩ := BasedSurface.exists_diffeo (F := K.base) (F' := K.base) (Φ.trans Φ'.symm) hw
    ((preservesOrientationAt_id _).congr h₁)
  have hh' : ⇑h = Φ'.symm ∘ Φ := congrArg (fun Ψ : K.base ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K.base => ⇑Ψ) hh
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [hh']
    rintro z (rfl | rfl)
    exacts [h₁, h₂]
  · rw [hh', ← hTe, ← hTe', image_image]
    refine image_congr fun v hv => hcomp v (hnorm _ (abs_le.2 ?_) ?_)
    · show -(5 / 2) ≤ v 0 - -1 ∧ v 0 - -1 ≤ 5 / 2
      constructor <;> linarith [hv.1.1, hv.1.2]
    · show |v 1 - 0| ≤ 1
      simp [hv.2]
  · rw [hh]
    exact (hΦi'.inv_one).mul_one hΦi

end FurtherProofs.FloerNaturality

end
