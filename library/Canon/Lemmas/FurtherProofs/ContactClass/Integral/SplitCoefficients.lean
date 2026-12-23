/-
Lemmas only: the coefficients of a split-off operator.
-/
import Canon.FloerApplications.ContactIndependence.OrientationTransport
import Canon.Lemmas.FloerApplications.ContactIndependence.TimeFreeSign
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockField

/-!
# The coefficients of a split-off operator

If an operator of the strip splits off an operator on all coordinates but one and commutes with
translations on the remaining coordinate, its coefficients are block diagonal, with the coefficients
of the smaller operator as first block and a second block that does not depend on the time.

## Main results

* `FurtherProofs.ContactClass.coefficients_eq_blockMap`: the coefficients.
-/

open scoped ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs
open FarFloer.ContactIndependence (extendCoord restrictCoord IsSplitOff exists_section_eventuallyEq)

noncomputable section

namespace FurtherProofs.ContactClass

/-- The value of an operator at a section that is smooth near an interior point. -/
theorem fieldOperator_apply_of_eventuallyEq {d : ℕ} {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {q : ℝ × ℝ} (hq : q ∈ strip) {ξ g : ℝ × ℝ → Fin d → ℂ} (h : ξ =ᶠ[𝓝 q] g)
    (hg : ContDiff ℝ ∞ g) : fieldOperator A B ξ q =
      fderiv ℝ g q (1, 0) + A q (fderiv ℝ g q (0, 1)) + B q (g q) := by
  rw [fieldOperator_apply _ _ _ hq,
    (h.filter_mono nhdsWithin_le_nhds).fderivWithin_eq h.self_of_nhds,
    fderivWithin_eq_fderiv (uniqueDiffOn_strip q hq) (hg.differentiable (by simp) q),
    h.self_of_nhds]

/-- Two coefficients are read off from their values on all functions near a point. -/
theorem coefficients_eq_of_jets {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : ℝ × ℝ} {P P' R R' : (Fin d → ℂ) →L[ℝ] F}
    (h : ∀ g : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ g →
      P (fderiv ℝ g q (0, 1)) + R (g q) = P' (fderiv ℝ g q (0, 1)) + R' (g q)) :
    P = P' ∧ R = R' := by
  constructor
  · refine ContinuousLinearMap.ext fun v => ?_
    have hg : ContDiff ℝ ∞ fun x : ℝ × ℝ => (x.2 - q.2) • v :=
      (contDiff_snd.sub contDiff_const).smul contDiff_const
    have hd : HasFDerivAt (fun x : ℝ × ℝ => (x.2 - q.2) • v)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v) q :=
      (hasFDerivAt_snd.sub_const q.2).smul_const v
    simpa [hd.fderiv] using h _ hg
  · exact ContinuousLinearMap.ext fun v => by simpa using h _ (contDiff_const (c := v))

variable {d : ℕ} {κ : Fin d ↪ Fin (d + 1)} {f : FibreSplitting d 1 (d + 1)}
  {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {A' B' : ℝ × ℝ → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)}

/-- **The coefficients of a split-off operator** are block diagonal, with a second block that does
not depend on the time. -/
theorem coefficients_eq_blockMap (h1 : ∀ v, f.inl v = extendCoord κ v)
    (h2 : ∀ z, f.fst z = restrictCoord κ z) (hA : ContinuousOn A strip) (hB : ContinuousOn B strip)
    (hA' : ContinuousOn A' strip) (hB' : ContinuousOn B' strip)
    (h : IsSplitOff κ (fieldOperator A B) (fieldOperator A' B')) {p : ℝ × ℝ} (hp : p ∈ strip) :
    A' p = blockMap f (A p) (f.snd.comp ((A' (p.1, 0)).comp f.inr)) ∧
      B' p = blockMap f (B p) (f.snd.comp ((B' (p.1, 0)).comp f.inr)) := by
  have hmove : MapsTo (fun q : ℝ × ℝ => (q.1, (0 : ℝ))) strip strip :=
    fun q hq => ⟨hq.1, mem_univ _⟩
  have hm : ContinuousOn (fun q : ℝ × ℝ => (q.1, (0 : ℝ))) strip := by fun_prop
  suffices key : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      A' q = blockMap f (A q) (f.snd.comp ((A' (q.1, 0)).comp f.inr)) ∧
        B' q = blockMap f (B q) (f.snd.comp ((B' (q.1, 0)).comp f.inr)) by
    have hcl : strip ⊆ closure (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
      rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
      rfl
    have hsub : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ⊆ strip := fun q hq =>
      ⟨Ioo_subset_Icc_self hq.1, hq.2⟩
    have hcont : ∀ {C : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
        {C' : ℝ × ℝ → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)}, ContinuousOn C strip →
        ContinuousOn C' strip → ContinuousOn (fun q =>
          blockMap f (C q) (f.snd.comp ((C' (q.1, 0)).comp f.inr))) strip := fun hC hC' =>
      (continuousOn_const.clm_comp (hC.clm_comp continuousOn_const)).add
        (continuousOn_const.clm_comp ((continuousOn_const.clm_comp ((hC'.comp hm hmove).clm_comp
          continuousOn_const)).clm_comp continuousOn_const))
    exact ⟨Set.EqOn.of_subset_closure (fun q hq => (key q hq).1) hA' (hcont hA hA') hsub hcl hp,
      Set.EqOn.of_subset_closure (fun q hq => (key q hq).2) hB' (hcont hB hB') hsub hcl hp⟩
  intro q hq
  have hqs : q ∈ strip := ⟨Ioo_subset_Icc_self hq.1, hq.2⟩
  have hd : ∀ {k l : ℕ} (L : (Fin k → ℂ) →L[ℝ] (Fin l → ℂ)) {g : ℝ × ℝ → Fin k → ℂ},
      ContDiff ℝ ∞ g → ∀ (x v : ℝ × ℝ), fderiv ℝ (fun x => L (g x)) x v = L (fderiv ℝ g x v) :=
    fun L g hg x v => by
      have e := (L.hasFDerivAt.comp x (hg.differentiable (by simp) x).hasFDerivAt).fderiv
      rw [show fderiv ℝ (fun x => L (g x)) x = _ from e]
      rfl
  -- the first block
  have hinl : (A' q).comp f.inl = f.inl.comp (A q) ∧ (B' q).comp f.inl = f.inl.comp (B q) := by
    refine coefficients_eq_of_jets (q := q) fun g hg => ?_
    obtain ⟨ξ, hξ, hev⟩ := exists_section_eventuallyEq hq hg
    have hev' : extendCoord κ ∘ ξ =ᶠ[𝓝 q] fun x => f.inl (g x) := hev.mono fun x hx => by
      show extendCoord κ (ξ x) = _
      rw [hx]
      exact (h1 _).symm
    have e := congrFun (h.1 ξ hξ) q
    rw [fieldOperator_apply_of_eventuallyEq hqs hev' (f.inl.contDiff.comp hg),
      Function.comp_apply, fieldOperator_apply_of_eventuallyEq hqs hev hg, ← h1, hd f.inl hg,
      hd f.inl hg, map_add, map_add] at e
    simpa [add_assoc] using e
  have hfst : f.fst.comp (A' q) = (A q).comp f.fst ∧ f.fst.comp (B' q) = (B q).comp f.fst := by
    refine coefficients_eq_of_jets (q := q) fun g hg => ?_
    obtain ⟨ξ, hξ, hev⟩ := exists_section_eventuallyEq hq hg
    have hev' : restrictCoord κ ∘ ξ =ᶠ[𝓝 q] fun x => f.fst (g x) := hev.mono fun x hx => by
      show restrictCoord κ (ξ x) = _
      rw [hx]
      exact (h2 _).symm
    have e := congrFun (h.2.1 ξ hξ) q
    rw [fieldOperator_apply_of_eventuallyEq hqs hev' (f.fst.contDiff.comp hg),
      Function.comp_apply, fieldOperator_apply_of_eventuallyEq hqs hev hg, ← h2, hd f.fst hg,
      hd f.fst hg, map_add, map_add] at e
    simpa [add_assoc] using e
  -- the second block
  have hinr : (A' q).comp f.inr = (A' (q.1, 0)).comp f.inr ∧
      (B' q).comp f.inr = (B' (q.1, 0)).comp f.inr := by
    refine coefficients_eq_of_jets (q := (q.1, 0)) fun g hg => ?_
    have hq' : ((q.1, 0) : ℝ × ℝ) ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hq.1, mem_univ _⟩
    obtain ⟨ξ, hξ, hev⟩ := exists_section_eventuallyEq hq' hg
    have hs : Tendsto (fun x : ℝ × ℝ => (x.1, x.2 - q.2)) (𝓝 q) (𝓝 (q.1, 0)) := by
      have h0 := (by fun_prop : Continuous fun x : ℝ × ℝ => (x.1, x.2 - q.2)).tendsto q
      rwa [sub_self] at h0
    have hev' : (fun x => f.inr (ξ x)) =ᶠ[𝓝 (q.1, 0)] fun x => f.inr (g x) :=
      hev.mono fun x hx => congrArg f.inr hx
    have hev'' : stripShift q.2 (fun x => f.inr (ξ x)) =ᶠ[𝓝 q]
        fun x => f.inr (g (x.1, x.2 - q.2)) := hs.eventually hev'
    have hgs : ContDiff ℝ ∞ fun x : ℝ × ℝ => g (x.1, x.2 - q.2) :=
      hg.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
    have hdg : fderiv ℝ (fun x : ℝ × ℝ => g (x.1, x.2 - q.2)) q = fderiv ℝ g (q.1, 0) := by
      have h3 : HasFDerivAt (fun x : ℝ × ℝ => (x.1, x.2 - q.2))
          (ContinuousLinearMap.id ℝ (ℝ × ℝ)) q := by
        simpa using ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := q)).prodMk
          (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := q)).sub_const q.2)
      have h4 : HasFDerivAt g (fderiv ℝ g (q.1, 0)) (q.1, q.2 - q.2) := by
        rw [sub_self]
        exact (hg.differentiable (by simp) _).hasFDerivAt
      exact (h4.comp q h3).fderiv.trans (ContinuousLinearMap.comp_id _)
    have e := congrFun (h.2.2 (fun x => f.inr (ξ x)) (comp_mem_stripSections f.inr
      (fun _ hv => f.inr_mem_realVectors hv) hξ) (funext fun x => by
        show restrictCoord κ (f.inr (ξ x)) = 0
        rw [← h2, f.fst_inr]) q.2) q
    rw [fieldOperator_apply_of_eventuallyEq hqs hev'' (f.inr.contDiff.comp hgs),
      show stripShift q.2 (fieldOperator A' B' fun x => f.inr (ξ x)) q =
        fieldOperator A' B' (fun x => f.inr (ξ x)) (q.1, q.2 - q.2) from rfl, sub_self,
      fieldOperator_apply_of_eventuallyEq (show ((q.1, 0) : ℝ × ℝ) ∈ strip from
        ⟨hqs.1, mem_univ _⟩) hev' (f.inr.contDiff.comp hg),
      hd f.inr hgs, hd f.inr hgs, hd f.inr hg, hd f.inr hg, hdg] at e
    simpa [add_assoc] using e
  have hblock : ∀ {C : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
      {C' C₀ : (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)}, C'.comp f.inl = f.inl.comp C →
      f.fst.comp C' = C.comp f.fst → C'.comp f.inr = C₀.comp f.inr →
      C' = blockMap f C (f.snd.comp (C₀.comp f.inr)) := fun {C C' C₀} e1 e2 e3 => by
    refine ContinuousLinearMap.ext fun z => ?_
    have a1 : C' (f.inl (f.fst z)) = f.inl (C (f.fst z)) := DFunLike.congr_fun e1 _
    have a2 : f.fst (C' (f.inr (f.snd z))) = C (f.fst (f.inr (f.snd z))) := DFunLike.congr_fun e2 _
    have a3 : C' (f.inr (f.snd z)) = C₀ (f.inr (f.snd z)) := DFunLike.congr_fun e3 _
    rw [f.fst_inr, map_zero, a3] at a2
    conv_lhs => rw [← f.inl_add_inr z, map_add, a1, a3, ← f.inl_add_inr (C₀ (f.inr (f.snd z))), a2,
      map_zero, zero_add]
    rfl
  exact ⟨hblock hinl.1 hfst.1 hinr.1, hblock hinl.2 hfst.2 hinr.2⟩

end FurtherProofs.ContactClass
end
