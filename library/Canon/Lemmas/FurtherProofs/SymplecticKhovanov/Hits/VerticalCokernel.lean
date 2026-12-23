/-
Functionals that annihilate an operator of the strip over a part of it, on fields in the kernels.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Fibred
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.PartCokernel

/-!
# Vanishing on vertical fields over a part of the strip

Let an operator of the strip cover an operator with dense range.  A functional that annihilates its
values at the sections with compact support in a connected open part of the strip, and bumps with
values in the kernels near the points of an open set, annihilates all fields with values in the
kernels and compact support in this part.

## Main results

* `SeidelSmith.IsFibred.eq_zero_on_vertical`: the vanishing.
-/

open scoped ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis

noncomputable section

namespace SeidelSmith.IsFibred

variable {n m : ℕ} {D : (ℝ × ℝ → Fin n → ℂ) → ℝ × ℝ → Fin n → ℂ}
  {Q : ℝ × ℝ → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)} {E : ℝ × ℝ → (Fin m → ℂ) →L[ℝ] (Fin n → ℂ)}
  {a b : ℝ × ℝ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)} {p : ℝ≥0∞} [Fact (1 ≤ p)] (h : IsFibred p D Q E)

include h

/-- **Vanishing on vertical fields** with compact support in a connected open part of the strip, for
a functional that annihilates the values of the operator at the sections with such support, and
bumps with values in the kernels near the points of an open set. -/
theorem eq_zero_on_vertical (hp : 2 ≤ p) (hp' : p ≠ ⊤) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) (hΩs : Ω ⊆ openStrip)
    (ha : ContDiffOn ℝ 1 a openStrip) (ha2 : ∀ q ∈ openStrip, ∀ v, a q (a q v) = -v)
    (hb : ContinuousOn b openStrip)
    (hD : ∀ ξ ∈ stripSections n, ∀ q ∈ openStrip, D ξ q =
      fderiv ℝ ξ q (1, 0) + a q (fderiv ℝ ξ q (0, 1)) + b q (ξ q))
    {l : Lp (Fin n → ℂ) p (volume.restrict HeegaardFloer.strip) →L[ℝ] ℝ}
    (hker : ∀ f : ℝ × ℝ → Fin n → ℂ, ContDiff ℝ 1 f → HasCompactSupport f →
      tsupport f ⊆ Ω → ∀ hm : MemLp (fun q => fderiv ℝ f q (1, 0) +
        a q (fderiv ℝ f q (0, 1)) + b q (f q)) p (volume.restrict HeegaardFloer.strip),
          l (hm.toLp _) = 0)
    (hpert : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ U.Nonempty ∧ U ⊆ Ω ∧ ∀ z ∈ U, ∀ v, Q z v = 0 →
      ∃ w : ℝ × ℝ → Fin n → ℂ, ContinuousAt w z ∧ w z = v ∧ (∀ q ∈ openStrip, Q q (w q) = 0) ∧
        ∀ W ∈ 𝓝 z, ∃ ρ : ℝ × ℝ → ℝ, (∀ q, 0 ≤ ρ q) ∧ 0 < ρ z ∧ Continuous ρ ∧
          HasCompactSupport ρ ∧ tsupport ρ ⊆ W ∧ Continuous (fun q => ρ q • w q) ∧
          ∀ hm : MemLp (fun q => ρ q • w q) p (volume.restrict HeegaardFloer.strip),
            l (hm.toLp _) = 0)
    {g : ℝ × ℝ → Fin n → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ Ω)
    (hgQ : ∀ q ∈ openStrip, Q q (g q) = 0)
    (hgm : MemLp g p (volume.restrict HeegaardFloer.strip)) : l (hgm.toLp g) = 0 := by
  set T := verticalPart Q E with hT
  have hTc : ContinuousOn T HeegaardFloer.strip := h.contDiffOn_verticalPart.continuousOn
  have hTb := h.exists_bound_verticalPart
  have hsub := TR.openStrip_subset_strip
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
  have hself : V (hgm.toLp g) = hgm.toLp g := Lp.ext (by
    filter_upwards [hV (hgm.toLp _), hgm.coeFn_toLp, TR.ae_mem_openStrip] with q h1 h2 hq
    rw [h1, h2, hTv _ _ (hgQ q hq)])
  rw [← hself]
  have h1 : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp
  refine SeidelSmith.eq_zero_on_part (l := l.comp V) hp hp' hΩ hconn
    (a := fun q => (a q).comp (T q) + (E q).comp ((Q q).comp ((a q).comp ((E q).comp (Q q)))))
    (B := fun q => fderiv ℝ T q (1, 0) + (a q).comp (fderiv ℝ T q (0, 1)) + (b q).comp (T q))
    ?_ (fun q hq v => ?_) ?_ (fun ξ hξ hc hs hm => ?_) ?_ hg hgc hgs hgm
  · exact ((ha.clm_comp (hTs.of_le h1)).add ((hEs.of_le h1).clm_comp
      ((hQs.of_le h1).clm_comp (ha.clm_comp ((hEs.of_le h1).clm_comp (hQs.of_le h1)))))).mono hΩs
  · have hq := hΩs hq
    have h1 : ∀ v, Q q (a q (T q v)) = 0 := fun v => (hjet hq v).1
    have h2 : ∀ w, E q (Q q w) = w - T q w := fun w => by rw [hTQ, sub_sub_cancel]
    have h3 : Q q (a q (a q (E q (Q q v)))) = -Q q v := by
      rw [ha2 q hq, map_neg, h.proj_lift q (hsub hq)]
    have h4 : Q q (a q (E q (Q q (a q (E q (Q q v)))))) = -Q q v := by
      rw [h2 (a q (E q (Q q v))), map_sub, map_sub, h1, h3, sub_zero]
    simp only [add_apply, ContinuousLinearMap.comp_apply, map_add, hTv _ _ (h1 v), hTE hq, h1,
      h.proj_lift q (hsub hq), ha2 q hq, map_zero, zero_add, add_zero, h4, map_neg]
    rw [h2]
    abel
  · exact (((hTd.clm_apply continuousOn_const).add (ha.continuousOn.clm_comp
      (hTd.clm_apply continuousOn_const))).add (hb.clm_comp (hTc.mono hsub))).mono hΩs
  · have hf : ∀ q ∈ openStrip, HasFDerivAt (fun q => T q (ξ q))
        ((T q).comp (fderiv ℝ ξ q) + (fderiv ℝ T q).flip (ξ q)) q := fun q hq =>
      ((hTs.contDiffAt (isOpen_openStrip.mem_nhds hq)).differentiableAt
        (by simp)).hasFDerivAt.clm_apply ((hξ.differentiable one_ne_zero) q).hasFDerivAt
    have hts : tsupport (fun q => T q (ξ q)) ⊆ tsupport ξ :=
      closure_mono fun q hq h' => hq (by simp [h'])
    have hfs : ContDiff ℝ 1 fun q => T q (ξ q) := contDiff_iff_contDiffAt.2 fun q => by
      by_cases hq : q ∈ tsupport ξ
      · exact ((hTs.contDiffAt (isOpen_openStrip.mem_nhds (hΩs (hs hq)))).of_le
          (by simp)).clm_apply hξ.contDiffAt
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
    have hzs := hΩs (hUs hz)
    obtain ⟨w, hwc, hwz, hwQ, hw⟩ := hw z hz (T z v) (h.proj_verticalPart (hsub hzs) v)
    have hEc : ∀ q ∈ openStrip, ContinuousAt (fun q => E q (Q z v)) q := fun q hq =>
      (hEs.continuousOn.continuousAt (isOpen_openStrip.mem_nhds hq)).clm_apply continuousAt_const
    refine ⟨fun q => w q + E q (Q z v), hwc.add (hEc z hzs),
      (congrArg (· + _) hwz).trans (sub_add_cancel v _), fun W hW => ?_⟩
    obtain ⟨ρ, hρ, hρz, hρc, hρs, hρW, hρw, hl⟩ :=
      hw _ (inter_mem hW (isOpen_openStrip.mem_nhds hzs))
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

end SeidelSmith.IsFibred
