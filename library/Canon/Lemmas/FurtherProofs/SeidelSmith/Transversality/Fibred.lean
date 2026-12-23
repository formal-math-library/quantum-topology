/-
The cokernel of an operator of the strip that covers an operator with dense range.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.BoundedDeriv
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.SectionRealisation
import Canon.Lemmas.FloerAnalysis.TR.AugmentedChart
import Canon.Lemmas.FloerAnalysis.TR.CokernelVanishing
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.JoinedTangent

/-!
# Operators over an operator with dense range

A Cauchy-Riemann operator on the strip may preserve the kernels of a field of projections, and so
cover an operator on the images.  When that operator has dense range in `L^p`, a functional that
annihilates the range, and bumps with values in the kernels near the points of an open set, is zero:
on fields with values in the kernels by unique continuation, and on the rest because the range of
the covered operator is dense.

## Main definitions and results

* `SeidelSmith.IsFibred p D Q E`: the operator `D` covers an operator with dense range.
* `SeidelSmith.isFibred_of_exists_section`: operators that are onto have dense range.
* `SeidelSmith.IsFibred.eq_zero_of_cokernel`: functionals on the cokernel vanish.
-/

open scoped ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FarFloer.Signs
open FloerAnalysis.Orientation (HasBoundedDeriv)

noncomputable section

namespace SeidelSmith

variable {n m : ℕ} {D : (ℝ × ℝ → Fin n → ℂ) → ℝ × ℝ → Fin n → ℂ}
  {Q : ℝ × ℝ → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)} {E : ℝ × ℝ → (Fin m → ℂ) →L[ℝ] (Fin n → ℂ)}
  {a b : ℝ × ℝ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}

/-- The operator `D` of the strip covers, under the projections `Q` with the right inverses `E`, an
operator whose range is dense in `L^p`. -/
structure IsFibred (p : ℝ≥0∞) [Fact (1 ≤ p)] (D : (ℝ × ℝ → Fin n → ℂ) → ℝ × ℝ → Fin n → ℂ)
    (Q : ℝ × ℝ → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)) (E : ℝ × ℝ → (Fin m → ℂ) →L[ℝ] (Fin n → ℂ)) :
    Prop where
  proj_bounded : HasBoundedDeriv Q HeegaardFloer.strip
  lift_bounded : HasBoundedDeriv E HeegaardFloer.strip
  proj_lift : ∀ q ∈ HeegaardFloer.strip, ∀ v, Q q (E q v) = v
  proj_operator : ∀ ξ ∈ stripSections n, (∀ q ∈ HeegaardFloer.strip, Q q (ξ q) = 0) →
    ∀ q ∈ openStrip, Q q (D ξ q) = 0
  eq_zero : ∀ l : Lp (Fin m → ℂ) p (volume.restrict HeegaardFloer.strip) →L[ℝ] ℝ,
    (∀ ξ ∈ stripSections n, ∀ hm : MemLp (fun q => Q q (D ξ q)) p
      (volume.restrict HeegaardFloer.strip), l (hm.toLp _) = 0) → l = 0

/-- An operator over one that is onto. -/
theorem isFibred_of_exists_section {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤)
    (hQ : HasBoundedDeriv Q HeegaardFloer.strip) (hE : HasBoundedDeriv E HeegaardFloer.strip)
    (hQE : ∀ q ∈ HeegaardFloer.strip, ∀ v, Q q (E q v) = v)
    (hD : ∀ ξ ∈ stripSections n, (∀ q ∈ HeegaardFloer.strip, Q q (ξ q) = 0) →
      ∀ q ∈ openStrip, Q q (D ξ q) = 0)
    (h : ∀ g ∈ stripTargets m, ∃ ξ ∈ stripSections n, ∀ q ∈ openStrip, Q q (D ξ q) = g q) :
    IsFibred p D Q E := by
  refine ⟨hQ, hE, hQE, hD, fun l hl => ContinuousLinearMap.ext fun F =>
    (Orientation.denseRange_targetEmb hp').induction_on
      (p := fun F => l F = (0 : Lp (Fin m → ℂ) p _ →L[ℝ] ℝ) F) F
      (isClosed_eq l.continuous continuous_const) fun g => ?_⟩
  obtain ⟨ξ, hξ, hξg⟩ := h g g.2
  have hae : (g : ℝ × ℝ → Fin m → ℂ) =ᵐ[volume.restrict HeegaardFloer.strip]
      fun q => Q q (D ξ q) := by
    filter_upwards [TR.ae_mem_openStrip] with q hq using (hξg q hq).symm
  have hg := Orientation.memLp_of_mem_stripTargets hp' g.2
  exact (congrArg l (MemLp.toLp_congr hg (hg.ae_eq hae) hae)).trans (hl ξ hξ _)

/-- A linear map keeps fields with bounded derivatives. -/
theorem hasBoundedDeriv_clm {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) {f : ℝ × ℝ → F}
    (hf : HasBoundedDeriv f HeegaardFloer.strip) :
    HasBoundedDeriv (fun q => L (f q)) HeegaardFloer.strip :=
  ⟨L.contDiff.comp_contDiffOn hf.1, fun k => (hf.2 k).elim fun C hC => ⟨‖L‖ * C, fun q hq =>
    (L.norm_iteratedFDerivWithin_comp_left (hf.1 q hq) Orientation.uniqueDiffOn_strip hq
      (WithTop.coe_le_coe.2 le_top)).trans (mul_le_mul_of_nonneg_left (hC q hq) (norm_nonneg L))⟩⟩

/-- A field of linear maps between two spaces with bounded derivatives carries decaying sections to
decaying sections. -/
theorem field_apply_mem_stripTargets (hQ : HasBoundedDeriv Q HeegaardFloer.strip)
    {f : ℝ × ℝ → Fin n → ℂ} (hf : f ∈ stripTargets n) :
    (fun q => Q q (f q)) ∈ stripTargets m := by
  let e := joinSplitting n m
  let L : ((Fin n → ℂ) →L[ℝ] Fin m → ℂ) →L[ℝ] (Fin (n + m) → ℂ) →L[ℝ] Fin (n + m) → ℂ :=
    (ContinuousLinearMap.compL ℝ (Fin (n + m) → ℂ) (Fin m → ℂ) (Fin (n + m) → ℂ) e.inr).comp
      ((ContinuousLinearMap.compL ℝ (Fin (n + m) → ℂ) (Fin n → ℂ) (Fin m → ℂ)).flip e.fst)
  have h1 := comp_mem_stripTargets e.snd (Orientation.clm_apply_mem_stripTargets
    (hasBoundedDeriv_clm L hQ) (comp_mem_stripTargets e.inl hf))
  simpa [L] using h1

/-- A smooth map with compact support in the open strip is a section. -/
theorem mem_stripSections_of_tsupport {f : ℝ × ℝ → Fin n → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ openStrip) : f ∈ stripSections n := by
  have h0 : ∀ q ∉ openStrip, f q = 0 := fun q hq => image_eq_zero_of_notMem_tsupport fun h =>
    hq (hs h)
  have hi : indicator HeegaardFloer.strip f = f := funext fun q => by
    by_cases hq : q ∈ HeegaardFloer.strip
    · rw [indicator_of_mem hq]
    · rw [indicator_of_notMem hq, h0 q fun h => hq (TR.openStrip_subset_strip h)]
  refine ⟨hi ▸ Orientation.indicator_mem_stripTargets hc hf, fun t => ⟨?_, ?_⟩⟩
  · rw [h0 (0, t) fun h => lt_irrefl _ h.1.1]
    exact fun k => rfl
  · rw [h0 (1, t) fun h => lt_irrefl _ h.1.2]
    exact fun k => rfl

/-- The projection to the kernels. -/
def verticalPart (Q : ℝ × ℝ → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ))
    (E : ℝ × ℝ → (Fin m → ℂ) →L[ℝ] (Fin n → ℂ)) (q : ℝ × ℝ) : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.id ℝ (Fin n → ℂ) - (E q).comp (Q q)

namespace IsFibred

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (h : IsFibred p D Q E)

include h

/-- The projection to the kernels is smooth. -/
theorem contDiffOn_verticalPart :
    ContDiffOn ℝ ∞ (verticalPart Q E) HeegaardFloer.strip :=
  contDiffOn_const.sub (h.lift_bounded.1.clm_comp h.proj_bounded.1)

/-- The values of the projection lie in the kernels. -/
theorem proj_verticalPart {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip) (v : Fin n → ℂ) :
    Q q (verticalPart Q E q v) = 0 := by
  simp [verticalPart, h.proj_lift q hq]

/-- The operator maps the jets of sections in the kernels to the kernels. -/
theorem proj_jet (hD : ∀ ξ ∈ stripSections n, ∀ q ∈ openStrip, D ξ q =
      fderiv ℝ ξ q (1, 0) + a q (fderiv ℝ ξ q (0, 1)) + b q (ξ q)) {q : ℝ × ℝ}
    (hq : q ∈ openStrip) (v : Fin n → ℂ) : Q q (a q (verticalPart Q E q v)) = 0 ∧
      Q q (fderiv ℝ (verticalPart Q E) q (1, 0) v + a q (fderiv ℝ (verticalPart Q E) q (0, 1) v) +
        b q (verticalPart Q E q v)) = 0 := by
  set T := verticalPart Q E with hT
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 isOpen_openStrip q hq
  let χ : ContDiffBump q := ⟨δ / 3, δ / 2, by linarith, by linarith⟩
  have hχ : tsupport (χ : ℝ × ℝ → ℝ) ⊆ openStrip := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (half_lt_self hδ)).trans hsub
  have hTs : ∀ y ∈ openStrip, ContDiffAt ℝ ∞ T y := fun y hy =>
    h.contDiffOn_verticalPart.contDiffAt
      (mem_of_superset (isOpen_openStrip.mem_nhds hy) TR.openStrip_subset_strip)
  have key : ∀ g : ℝ × ℝ → Fin n → ℂ, ContDiff ℝ ∞ g →
      Q q (T q (fderiv ℝ g q (1, 0)) + fderiv ℝ T q (1, 0) (g q) +
        a q (T q (fderiv ℝ g q (0, 1)) + fderiv ℝ T q (0, 1) (g q)) + b q (T q (g q))) = 0 := by
    intro g hg
    have hs : tsupport (fun y => χ y • T y (g y)) ⊆ tsupport (χ : ℝ × ℝ → ℝ) :=
      tsupport_smul_subset_left _ _
    have hf : ContDiff ℝ ∞ fun y => χ y • T y (g y) := contDiff_iff_contDiffAt.2 fun y => by
      by_cases hy : y ∈ tsupport (χ : ℝ × ℝ → ℝ)
      · exact χ.contDiff.contDiffAt.smul ((hTs y (hχ hy)).clm_apply hg.contDiffAt)
      · refine (contDiffAt_const (c := (0 : Fin n → ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
        simp [hz]
    have hmem := mem_stripSections_of_tsupport hf χ.hasCompactSupport.smul_right (hs.trans hχ)
    have h1 := h.proj_operator _ hmem (fun y hy => by
      rw [map_smul, h.proj_verticalPart hy, smul_zero]) q hq
    have h2 : (fun y => χ y • T y (g y)) =ᶠ[𝓝 q] fun y => T y (g y) := by
      filter_upwards [χ.eventuallyEq_one] with y hy
      rw [hy, Pi.one_apply, one_smul]
    rw [hD _ hmem q hq, h2.fderiv_eq, h2.eq_of_nhds, fderiv_clm_apply
      ((hTs q hq).differentiableAt (by simp)) (hg.differentiable (by simp) q)] at h1
    simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] using h1
  constructor
  · have h1 := key (fun y => (y.2 - q.2) • v) ((contDiff_snd.sub contDiff_const).smul
      contDiff_const)
    have h2 : HasFDerivAt (fun y : ℝ × ℝ => (y.2 - q.2) • v)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v) q :=
      (hasFDerivAt_snd.sub_const q.2).smul_const v
    simpa [h2.fderiv] using h1
  · simpa using key (fun _ => v) contDiff_const

/-- The projection to the kernels is bounded. -/
theorem exists_bound_verticalPart :
    ∃ C, ∀ q ∈ HeegaardFloer.strip, ‖verticalPart Q E q‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.proj_bounded.2 0
  obtain ⟨C', hC'⟩ := h.lift_bounded.2 0
  simp only [norm_iteratedFDerivWithin_zero] at hC hC'
  refine ⟨‖ContinuousLinearMap.id ℝ (Fin n → ℂ)‖ + |C'| * |C|, fun q hq => ?_⟩
  refine (norm_sub_le _ _).trans (add_le_add_right ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul ((hC' q hq).trans (le_abs_self _)) ((hC q hq).trans (le_abs_self _))
      (norm_nonneg _) (abs_nonneg _))) _)

/-- **Functionals on the cokernel vanish** when they annihilate bumps with values in the kernels
near the points of an open set. -/
theorem eq_zero_of_cokernel (hp : 2 ≤ p) (hp' : p ≠ ⊤)
    (ha : ContDiffOn ℝ 1 a openStrip) (ha2 : ∀ q ∈ openStrip, ∀ v, a q (a q v) = -v)
    (hb : ContinuousOn b openStrip)
    (hD : ∀ ξ ∈ stripSections n, ∀ q ∈ openStrip, D ξ q =
      fderiv ℝ ξ q (1, 0) + a q (fderiv ℝ ξ q (0, 1)) + b q (ξ q))
    {l : Lp (Fin n → ℂ) p (volume.restrict HeegaardFloer.strip) →L[ℝ] ℝ}
    (hker : ∀ f : ℝ × ℝ → Fin n → ℂ, ContDiff ℝ 1 f → HasCompactSupport f →
      tsupport f ⊆ openStrip → ∀ hm : MemLp (fun q => fderiv ℝ f q (1, 0) +
        a q (fderiv ℝ f q (0, 1)) + b q (f q)) p (volume.restrict HeegaardFloer.strip),
          l (hm.toLp _) = 0)
    (hsec : ∀ ξ ∈ stripSections n, ∃ hm : MemLp (D ξ) p (volume.restrict HeegaardFloer.strip),
      l (hm.toLp _) = 0)
    (hpert : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ U.Nonempty ∧ U ⊆ openStrip ∧ ∀ z ∈ U, ∀ v, Q z v = 0 →
      ∃ w : ℝ × ℝ → Fin n → ℂ, ContinuousAt w z ∧ w z = v ∧ (∀ q ∈ openStrip, Q q (w q) = 0) ∧
        ∀ W ∈ 𝓝 z, ∃ ρ : ℝ × ℝ → ℝ, (∀ q, 0 ≤ ρ q) ∧ 0 < ρ z ∧ Continuous ρ ∧
          HasCompactSupport ρ ∧ tsupport ρ ⊆ W ∧ Continuous (fun q => ρ q • w q) ∧
          ∀ hm : MemLp (fun q => ρ q • w q) p (volume.restrict HeegaardFloer.strip),
            l (hm.toLp _) = 0) : l = 0 := by
  set T := verticalPart Q E with hT
  have hTc : ContinuousOn T HeegaardFloer.strip := h.contDiffOn_verticalPart.continuousOn
  have hTb := h.exists_bound_verticalPart
  have hsub := TR.openStrip_subset_strip
  have hopen : ∀ {q}, q ∈ openStrip → HeegaardFloer.strip ∈ 𝓝 q := fun hq =>
    mem_of_superset (isOpen_openStrip.mem_nhds hq) hsub
  have hTQ : ∀ q v, T q v = v - E q (Q q v) := fun q v => rfl
  have hTv : ∀ q v, Q q v = 0 → T q v = v := fun q v hv => by rw [hTQ, hv, map_zero, sub_zero]
  have hTs : ContDiffOn ℝ ∞ T openStrip := h.contDiffOn_verticalPart.mono hsub
  have hEs : ContDiffOn ℝ ∞ E openStrip := h.lift_bounded.1.mono hsub
  have hQs : ContDiffOn ℝ ∞ Q openStrip := h.proj_bounded.1.mono hsub
  have hjet := fun {q} (hq : q ∈ openStrip) v => h.proj_jet hD hq v
  have hTd := hTs.continuousOn_fderiv_of_isOpen isOpen_openStrip (by simp)
  let V : Lp (Fin n → ℂ) p (volume.restrict HeegaardFloer.strip) →L[ℝ]
      Lp (Fin n → ℂ) p (volume.restrict HeegaardFloer.strip) := CR.coeffMap T
  have hV : ∀ F, ⇑(V F) =ᵐ[volume.restrict HeegaardFloer.strip] fun q => T q (F q) :=
    CR.coeffMap_ae_eq hTc hTb
  -- the functional on fields with values in the kernels
  have hTE : ∀ {q}, q ∈ openStrip → ∀ w, T q (E q w) = 0 := fun {q} hq w => by
    rw [hTQ, h.proj_lift q (hsub hq), sub_self]
  have hvert : ∀ {f g : ℝ × ℝ → Fin n → ℂ}
      (hm : MemLp f p (volume.restrict HeegaardFloer.strip)), (∀ q ∈ openStrip, T q (f q) = g q) →
      (∀ hm : MemLp g p (volume.restrict HeegaardFloer.strip), l (hm.toLp _) = 0) →
        l.comp V (hm.toLp _) = 0 := fun {f g} hm hfg hg => by
    have hae : ⇑(V (hm.toLp _)) =ᵐ[volume.restrict HeegaardFloer.strip] g := by
      filter_upwards [hV (hm.toLp _), hm.coeFn_toLp, TR.ae_mem_openStrip] with q h1 h2 hq
      rw [h1, h2, hfg q hq]
    have hm' := (Lp.memLp (V (hm.toLp _))).ae_eq hae
    rw [ContinuousLinearMap.comp_apply, ← hg hm']
    exact congrArg l (Lp.ext (hae.trans hm'.coeFn_toLp.symm))
  have hzero : l.comp V = 0 := by
    refine FloerAnalysis.eq_zero_of_cokernel hp hp' (a := fun q => (a q).comp (T q) +
        (E q).comp ((Q q).comp ((a q).comp ((E q).comp (Q q)))))
      (B := fun q => fderiv ℝ T q (1, 0) + (a q).comp (fderiv ℝ T q (0, 1)) + (b q).comp (T q))
      ?_ (fun q hq v => ?_) ?_ (fun ξ hξ hc hs hm => ?_) ?_
    · have h1 : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp
      exact (ha.clm_comp (hTs.of_le h1)).add ((hEs.of_le h1).clm_comp
        ((hQs.of_le h1).clm_comp (ha.clm_comp ((hEs.of_le h1).clm_comp (hQs.of_le h1)))))
    · have h1 : ∀ v, Q q (a q (T q v)) = 0 := fun v => (hjet hq v).1
      have h2 : ∀ w, E q (Q q w) = w - T q w := fun w => by rw [hTQ, sub_sub_cancel]
      have h3 : Q q (a q (a q (E q (Q q v)))) = -Q q v := by
        rw [ha2 q hq, map_neg, h.proj_lift q (hsub hq)]
      have h4 : Q q (a q (E q (Q q (a q (E q (Q q v)))))) = -Q q v := by
        rw [h2 (a q (E q (Q q v))), map_sub, map_sub, h1, h3, sub_zero]
      simp only [add_apply, ContinuousLinearMap.comp_apply, map_add, hTv _ _ (h1 v), hTE hq, h1,
        h.proj_lift q (hsub hq), ha2 q hq, map_zero, zero_add, add_zero, h4, map_neg]
      rw [h2]
      abel
    · exact ((hTd.clm_apply continuousOn_const).add (ha.continuousOn.clm_comp
        (hTd.clm_apply continuousOn_const))).add (hb.clm_comp (hTc.mono hsub))
    · have hf : ∀ q ∈ openStrip, HasFDerivAt (fun q => T q (ξ q))
          ((T q).comp (fderiv ℝ ξ q) + (fderiv ℝ T q).flip (ξ q)) q := fun q hq =>
        ((hTs.contDiffAt (isOpen_openStrip.mem_nhds hq)).differentiableAt
          (by simp)).hasFDerivAt.clm_apply ((hξ.differentiable one_ne_zero) q).hasFDerivAt
      have hts : tsupport (fun q => T q (ξ q)) ⊆ tsupport ξ :=
        closure_mono fun q hq h' => hq (by simp [h'])
      have hfs : ContDiff ℝ 1 fun q => T q (ξ q) := contDiff_iff_contDiffAt.2 fun q => by
        by_cases hq : q ∈ tsupport ξ
        · exact ((hTs.contDiffAt (isOpen_openStrip.mem_nhds (hs hq))).of_le (by simp)).clm_apply
            hξ.contDiffAt
        · refine (contDiffAt_const (c := (0 : Fin n → ℂ))).congr_of_eventuallyEq ?_
          filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hq] with y hy
          simp [hy]
      refine hvert hm (fun q hq => ?_) (hker _ hfs (hc.mono' (subset_closure.trans hts))
        (hts.trans hs))
      have h1 := hTv _ _ (hjet hq (ξ q)).2
      have h2 := hTv _ _ (hjet hq (fderiv ℝ ξ q (0, 1))).1
      rw [(hf q hq).fderiv]
      change T q (fderiv ℝ ξ q (1, 0) + (a q (T q (fderiv ℝ ξ q (0, 1))) + E q _) + _) =
        T q (fderiv ℝ ξ q (1, 0)) + fderiv ℝ T q (1, 0) (ξ q) +
          a q (T q (fderiv ℝ ξ q (0, 1)) + fderiv ℝ T q (0, 1) (ξ q)) + b q (T q (ξ q))
      rw [map_add, map_add, map_add, hTE hq, h2, map_add (a q)]
      exact (congrArg _ h1).trans (by abel)
    · obtain ⟨U, hU, hUne, hUs, hw⟩ := hpert
      refine ⟨U, hU, hUne, hUs, fun z hz v => ?_⟩
      obtain ⟨w, hwc, hwz, hwQ, hw⟩ := hw z hz (T z v) (h.proj_verticalPart (hsub (hUs hz)) v)
      have hEc : ∀ q ∈ openStrip, ContinuousAt (fun q => E q (Q z v)) q := fun q hq =>
        (hEs.continuousOn.continuousAt (isOpen_openStrip.mem_nhds hq)).clm_apply continuousAt_const
      refine ⟨fun q => w q + E q (Q z v), hwc.add (hEc z (hUs hz)),
        (congrArg (· + _) hwz).trans (sub_add_cancel v _), fun W hW => ?_⟩
      obtain ⟨ρ, hρ, hρz, hρc, hρs, hρW, hρw, hl⟩ :=
        hw _ (inter_mem hW (isOpen_openStrip.mem_nhds (hUs hz)))
      refine ⟨ρ, hρ, hρz, ?_, hρs.smul_right, (tsupport_smul_subset_left _ _).trans
        (hρW.trans inter_subset_left), fun hm => hvert hm (fun q hq => ?_) hl⟩
      · simp only [smul_add]
        refine hρw.add (continuous_iff_continuousAt.2 fun q => ?_)
        by_cases hq : q ∈ tsupport ρ
        · exact hρc.continuousAt.smul (hEc q (hρW hq).2)
        · refine (continuousAt_const (y := (0 : Fin n → ℂ))).congr ?_
          filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hq] with y hy
          simp [hy]
      · rw [map_smul, map_add, hTE hq, add_zero, hTv _ _ (hwQ q hq)]
  -- the functional on the other fields
  let V' : Lp (Fin m → ℂ) p (volume.restrict HeegaardFloer.strip) →L[ℝ]
      Lp (Fin n → ℂ) p (volume.restrict HeegaardFloer.strip) := CR.coeffMap E
  let P : Lp (Fin n → ℂ) p (volume.restrict HeegaardFloer.strip) →L[ℝ]
      Lp (Fin m → ℂ) p (volume.restrict HeegaardFloer.strip) := CR.coeffMap Q
  have hV' : ∀ F, ⇑(V' F) =ᵐ[volume.restrict HeegaardFloer.strip] fun q => E q (F q) :=
    CR.coeffMap_ae_eq h.lift_bounded.1.continuousOn
      ((h.lift_bounded.2 0).imp fun C hC q hq => by simpa using hC q hq)
  have hP : ∀ F, ⇑(P F) =ᵐ[volume.restrict HeegaardFloer.strip] fun q => Q q (F q) :=
    CR.coeffMap_ae_eq h.proj_bounded.1.continuousOn
      ((h.proj_bounded.2 0).imp fun C hC q hq => by simpa using hC q hq)
  have hl : l.comp V' = 0 := h.eq_zero _ fun ξ hξ hm => by
    obtain ⟨hm', hlξ⟩ := hsec ξ hξ
    have h1 : V' (hm.toLp _) = hm'.toLp _ - V (hm'.toLp _) := by
      refine Lp.ext ?_
      filter_upwards [hV' (hm.toLp _), hm.coeFn_toLp, hm'.coeFn_toLp, hV (hm'.toLp _),
        Lp.coeFn_sub (hm'.toLp _) (V (hm'.toLp _))] with q h1 h2 h3 h4 h5
      rw [h1, h2, h5, Pi.sub_apply, h4, h3, hTQ, sub_sub_cancel]
    rw [ContinuousLinearMap.comp_apply, h1, map_sub, hlξ, zero_sub, neg_eq_zero]
    exact DFunLike.congr_fun hzero _
  refine ContinuousLinearMap.ext fun F => ?_
  have h1 : F = V F + V' (P F) := by
    refine Lp.ext ?_
    filter_upwards [hV' (P F), hP F, hV F, Lp.coeFn_add (V F) (V' (P F))] with q h1 h2 h3 h4
    rw [h4, Pi.add_apply, h1, h2, h3, hTQ, sub_add_cancel]
  rw [h1, map_add]
  exact (congrArg₂ (· + ·) (DFunLike.congr_fun hzero F) (DFunLike.congr_fun hl _)).trans
    (zero_add 0)

end IsFibred

end SeidelSmith
