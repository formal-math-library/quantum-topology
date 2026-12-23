/-
The sign of a problem on the closed disc in the coordinate `-1 / z`.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Conjugation
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedCalculus
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.GaugeFraming
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TestForms

/-!
# Closed problems turned about

The inversion `z ↦ -1 / z` of the half plane is an automorphism of the closed disc, which exchanges
the origin and infinity.  It carries problems to problems and the constant real vectors, with their
values at `i`, to themselves.  So the sign of a problem stays the same, if its equations do not read
the value at the origin.

## Main definitions

* `KnotContact.EndProblem.turned`: a problem in the coordinate `-1 / z`.

## Main results

* `KnotContact.HasClosedSign.turned`, `KnotContact.EndProblem.HasClosedSign.turned`: the sign of a
  border and of a problem.
-/

open Set Filter Topology SingularInstanton
open scoped ContDiff
open FloerAnalysis.Orientation (SectionChange)

noncomputable section

namespace KnotContact

private theorem zero_mem_half : (0 : ℂ) ∈ upperHalf := by simp [upperHalf]

/-- Maps that are continuous on the half plane and agree off the origin. -/
private theorem eqOn_of_ne {F : Type*} [TopologicalSpace F] [T2Space F] {f g : ℂ → F}
    (hf : ContinuousOn f upperHalf) (hg : ContinuousOn g upperHalf)
    (h : ∀ z ∈ upperHalf, z ≠ 0 → f z = g z) : EqOn f g upperHalf := by
  intro z hz
  rcases eq_or_ne z 0 with rfl | h0
  swap
  · exact h z hz h0
  have : (𝓝[upperHalf \ {0}] (0 : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_of_tendsto
      (f := fun t : ℝ => t * Complex.I) (b := 𝓝[>] 0) (tendsto_nhdsWithin_of_tendsto_nhds
        ((by fun_prop : Continuous fun t : ℝ => t * Complex.I).tendsto' _ _ (by simp))) ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨by simpa [upperHalf] using (le_of_lt ht : (0 : ℝ) ≤ t), by simpa using (ne_of_gt ht)⟩
  exact tendsto_nhds_unique_of_eventuallyEq ((hf 0 hz).mono (sdiff_subset (t := {0})))
    ((hg 0 hz).mono sdiff_subset) (eventually_of_mem self_mem_nhdsWithin fun z hz => h z hz.1 hz.2)

/-- Sections or forms in the coordinate `-1 / z`, with their values at infinity at the origin. -/
private theorem exists_turn (S : Submodule ℝ (ℂ → Vec)) {c : ℂ → ℂ}
    (hc : ∀ z, z ≠ 0 → c z * c (invert z) = 1) (hS : ∀ ξ ∈ S, ContinuousOn ξ upperHalf ∧
      ∃ η ∈ S, ∀ z, z ≠ 0 → η z = c z • ξ (invert z)) :
    ∃ N : (ℂ → Vec) →ₗ[ℝ] ℂ → Vec, (∀ ξ z, z ≠ 0 → N ξ z = c z • ξ (invert z)) ∧
      BijOn N S S ∧ LeftInvOn N N S := by
  have key {ξ η : ℂ → Vec} (hξ : ξ ∈ S) (hη : η ∈ S) (h : ∀ z, z ≠ 0 → ξ z = η z) : ξ = η := by
    funext z
    rcases eq_or_ne z 0 with rfl | h0
    · exact eqOn_of_ne (hS ξ hξ).1 (hS η hη).1 (fun z _ => h z) zero_mem_half
    · exact h z h0
  choose! g hg hg' using fun ξ hξ => (hS ξ hξ).2
  let L : S →ₗ[ℝ] Vec :=
    { toFun := fun ξ => g ξ 0
      map_add' := fun ξ η => congrFun (key (hg _ (ξ + η).2) (S.add_mem (hg _ ξ.2) (hg _ η.2))
        fun z h0 => (hg' _ (ξ + η).2 z h0).trans (by simp [hg' _ ξ.2 z h0, hg' _ η.2 z h0])) 0
      map_smul' := fun a ξ => congrFun (key (hg _ (a • ξ).2) (S.smul_mem a (hg _ ξ.2))
        fun z h0 => (hg' _ (a • ξ).2 z h0).trans (by simp [hg' _ ξ.2 z h0, smul_comm a])) 0 }
  obtain ⟨L', hL'⟩ := LinearMap.exists_extend L
  let N : (ℂ → Vec) →ₗ[ℝ] ℂ → Vec := .pi fun z => if z = 0 then L' else c z • (.proj (invert z))
  have hN (ξ) (z : ℂ) (hz : z ≠ 0) : N ξ z = c z • ξ (invert z) := by simp [N, hz]
  have hNg {ξ : ℂ → Vec} (hξ : ξ ∈ S) : N ξ = g ξ := by
    funext z
    rcases eq_or_ne z 0 with rfl | h0
    · exact (by simp [N] : _ = L' ξ).trans (DFunLike.congr_fun hL' ⟨ξ, hξ⟩)
    · rw [hN ξ z h0, hg' ξ hξ z h0]
  have hm : MapsTo N S S := fun ξ hξ => hNg hξ ▸ hg ξ hξ
  have hi : LeftInvOn N N S := fun ξ hξ => key (hm (hm hξ)) hξ fun z h0 => by
    rw [hN _ z h0, hN _ _ (invert_ne_zero h0), smul_smul, hc z h0, one_smul, invert_invert h0]
  exact ⟨N, hN, InvOn.bijOn ⟨hi, hi⟩ hm hm, hi⟩

private theorem conj_mul_conj_invert {z : ℂ} (hz : z ≠ 0) :
    ((starRingEnd ℂ) z ^ 2)⁻¹ * ((starRingEnd ℂ) (invert z) ^ 2)⁻¹ = 1 := by
  have h1 : (starRingEnd ℂ) z * (starRingEnd ℂ) (invert z) = -1 := by
    rw [← map_mul, invert, mul_div_cancel₀ _ hz]
    simp
  rw [← mul_inv, ← mul_pow, h1]
  simp

/-- Forms in the coordinate `-1 / z`, back in the coordinate `z`. -/
theorem invertForm_invertForm {F : Type*} [AddCommGroup F] [Module ℂ F] (f : ℂ → F) {z : ℂ}
    (hz : z ≠ 0) : invertForm (invertForm f) z = f z := by
  rw [invertForm, invertForm, invert_invert hz, smul_smul, conj_mul_conj_invert hz, one_smul]

/-- Sections over the closed disc and forms on it, turned about. -/
private theorem exists_sectionChange :
    ∃ C : SectionChange closedSectionSpace closedTargetSpace (discForms fun _ : Fin 1 => (0 : ℝ))
        closedSectionSpace closedTargetSpace (discForms fun _ : Fin 1 => (0 : ℝ)),
      (∀ ξ z, z ≠ 0 → C.back ξ z = ξ (invert z)) ∧ ∀ f z, z ≠ 0 → C.out f z = invertForm f z := by
  have h0 {z : ℂ} (hz : z ∉ upperHalf) : z ≠ 0 := fun h => hz (h ▸ zero_mem_half)
  have hn {z : ℂ} (hz : z ∉ upperHalf) : invert z ∉ upperHalf := fun h =>
    hz (invert_invert (h0 hz) ▸ invert_mem_upperHalf h)
  have hi {g : ℂ → Vec} {z : ℂ} (hz : z ∈ upperHalf) : upperHalf.indicator g z = g z :=
    indicator_of_mem hz g
  obtain ⟨N, hN, hNb, hNi⟩ := exists_turn closedSectionSpace (c := 1) (fun _ _ => one_mul 1) (by
    rintro ξ ⟨hz, hs, hr, g, hg, hg0, h⟩
    have h1 (z : ℂ) (hz0 : z ≠ 0) : upperHalf.indicator g z = ξ (invert z) := by
      by_cases hz' : z ∈ upperHalf
      · rw [hi hz', h z hz' hz0]
      · rw [indicator_of_notMem hz', hz _ (hn hz')]
    refine ⟨hs.continuousOn, upperHalf.indicator g, ⟨fun z hz => indicator_of_notMem hz g,
      hg.congr fun z => hi, fun s i => ?_, ξ, hs, hr 0, fun z hz hz0 => ?_⟩, fun z hz0 => ?_⟩
    · rcases eq_or_ne s 0 with rfl | hs0
      · rw [hi (by simp [upperHalf])]
        exact hg0 i
      · rw [h1 s (by simpa using hs0), invert_ofReal]
        exact hr _ i
    · rw [h1 _ (invert_ne_zero hz0), invert_invert hz0]
    · rw [h1 z hz0, Pi.one_apply, one_smul])
  obtain ⟨N', hN', hNb', -⟩ := exists_turn closedTargetSpace
    (c := fun z => ((starRingEnd ℂ) z ^ 2)⁻¹) (fun _ => conj_mul_conj_invert) (by
    rintro f ⟨hz, hs, g, hg, h⟩
    have h1 (z : ℂ) (hz0 : z ≠ 0) : upperHalf.indicator g z = invertForm f z := by
      by_cases hz' : z ∈ upperHalf
      · rw [hi hz', h z hz' hz0]
      · rw [indicator_of_notMem hz', invertForm, hz _ (hn hz'), smul_zero]
    refine ⟨hs.continuousOn, upperHalf.indicator g, ⟨fun z hz => indicator_of_notMem hz g,
      hg.congr fun z => hi, f, hs, fun z hz hz0 => ?_⟩, h1⟩
    rw [invertForm, h1 _ (invert_ne_zero hz0)]
    exact (invertForm_invertForm f hz0).symm)
  have hq (q : (ℂ → Vec) → ℝ) (hq : q ∈ discForms fun _ : Fin 1 => (0 : ℝ)) :
      (fun ξ => q (N ξ)) ∈ discForms fun _ : Fin 1 => (0 : ℝ) := by
    refine Submodule.span_induction (p := fun q _ => (fun ξ => q (N ξ)) ∈ Submodule.span ℝ _) ?_
      (zero_mem _) (fun _ _ _ _ h h' => add_mem h h') (fun c _ _ h => Submodule.smul_mem _ c h) hq
    rintro _ ⟨z, ⟨hz, h0⟩, ℓ, rfl⟩
    have h0 : z ≠ 0 := by simpa using h0 0
    exact Submodule.subset_span ⟨invert z, ⟨invert_mem_upperHalf hz, fun _ => by
      simpa using invert_ne_zero h0⟩, ℓ, funext fun ξ => congrArg ℓ ((hN ξ z h0).trans
        (one_smul _ _))⟩
  exact ⟨⟨N', N, hNb', hNb, hq, fun q hq' => ⟨fun ξ => q (N ξ), hq q hq', fun ξ hξ => by
    simp only [hNi hξ]⟩⟩, fun ξ z h0 => (hN ξ z h0).trans (one_smul _ _), hN'⟩

/-- Forms read values off the removed points. -/
private theorem eq_of_mem_discForms {k : ℕ} {x : Fin k → ℝ} {q : (ℂ → Vec) → ℝ}
    (hq : q ∈ discForms x) {ξ η : ℂ → Vec} (h : ∀ z ∈ puncturedHalf x, ξ z = η z) : q ξ = q η := by
  refine Submodule.span_induction (p := fun q _ => q ξ = q η) ?_ rfl (fun _ _ _ _ h h' => ?_)
    (fun c _ _ h => ?_) hq
  · rintro _ ⟨z, hz, ℓ, rfl⟩
    exact congrArg ℓ (h z hz)
  · exact congrArg₂ (· + ·) h h'
  · exact congrArg (c * ·) h

/-- Signs on the closed disc do not see whether the equations may read the value at the origin. -/
private theorem hasClosedSign_iff {B : ℂ → Vec →L[ℝ] Vec} (hB : B ∈ closedPotentials)
    {b : Border (ℂ → Vec) (ℂ → Vec)}
    (hb : ∀ i, (fun ξ => b.Q ξ i) ∈ discForms fun _ : Fin 1 => (0 : ℝ)) {s : ℤ} :
    HasClosedSign B b s ↔
      TransportSign (fun t => dbarOperator (Fin.elim0 : Fin 0 → ℝ) fun z => (1 - t) • B z)
        closedSectionSpace closedTargetSpace (discForms fun _ : Fin 1 => (0 : ℝ)) b
        ⟨0, 3, Fin.elim0, fun ξ i => standardForms i ξ, 0⟩ s := by
  have hfam := isClosedFamily_segment hB
  refine closedRealisation.transportSign_iff_of_subset (Submodule.span_mono ?_) (fun u hu => ?_)
    (fun t ht => realises_closed (hfam.mem t ht))
    (fun t ht => (isFredholm_closedOperator (hfam.mem t ht)).1) hfam.continuousOn_operator hb
    fun i => ?_
  · rintro _ ⟨z, hz, ℓ, rfl⟩
    exact ⟨z, ⟨hz.1, fun i => i.elim0⟩, ℓ, rfl⟩
  · refine ext_closedSection (eqOn_of_ne u.2.2.1.continuousOn continuousOn_const fun z hz h0 => ?_)
    have h1 (ℓ : Vec →L[ℝ] ℝ) : ℓ (u.1 z) = 0 :=
      hu _ (Submodule.subset_span ⟨z, ⟨hz, fun _ => by simpa using h0⟩, ℓ, rfl⟩)
    exact funext fun i => Complex.ext (h1 (Complex.reCLM.comp (.proj i)))
      (h1 (Complex.imCLM.comp (.proj i)))
  · exact Submodule.subset_span ⟨Complex.I, ⟨by simp, fun _ => by simp⟩,
      Complex.reCLM.comp (.proj i), rfl⟩

/-- **The sign of a border on the closed disc stays the same in the coordinate `-1 / z`**, if the
equations do not read the value at the origin. -/
theorem HasClosedSign.turned {B B' : ℂ → Vec →L[ℝ] Vec} (hB : ContDiffOn ℝ ∞ B upperHalf)
    (hB' : ContDiffOn ℝ ∞ B' upperHalf) (h : ∀ z ∈ upperHalf, z ≠ 0 → B' z = invertForm B z)
    {m n : ℕ} {ψ ψ' : Fin m → ℂ → Vec} (hψ' : ∀ j, ψ' j ∈ closedTargets)
    (hψ : ∀ j, ∀ z ∈ upperHalf, z ≠ 0 → ψ' j z = invertForm (ψ j) z) {Q : Fin n → (ℂ → Vec) → ℝ}
    (hQ : ∀ i, Q i ∈ discForms fun _ : Fin 1 => (0 : ℝ)) {M : Matrix (Fin n) (Fin m) ℝ} {s : ℤ}
    (hs0 : s ≠ 0) (hs : HasClosedSign B ⟨m, n, ψ, fun ξ i => Q i ξ, M⟩ s) :
    HasClosedSign B' ⟨m, n, ψ', fun ξ i => Q i fun z => ξ (invert z), M⟩ s := by
  have hBc : B ∈ closedPotentials := ⟨hB, B', hB', h⟩
  have hBc' : B' ∈ closedPotentials := ⟨hB', B, hB, fun z hz h0 => by
    rw [invertForm, h _ (invert_mem_upperHalf hz) (invert_ne_zero h0)]
    exact (invertForm_invertForm B h0).symm⟩
  obtain ⟨C, hC, hC'⟩ := exists_sectionChange
  have hQC (i) : (fun ξ => Q i (C.back ξ)) = fun ξ => Q i fun z => ξ (invert z) :=
    funext fun ξ => eq_of_mem_discForms (hQ i) fun z hz => hC ξ z (by simpa using hz.2 0)
  have hs' := (hasClosedSign_iff hBc hQ).1 hs
  refine (hasClosedSign_iff hBc' fun i => hQC i ▸ C.form_mem _ (hQ i)).2 ?_
  have hout {f f' : ℂ → Vec} (hf : f ∈ closedTargets) (hf' : f' ∈ closedTargets)
      (h : ∀ z ∈ upperHalf, z ≠ 0 → f' z = invertForm f z) : C.out f = f' := by
    have h1 : C.out f ∈ closedTargets := C.bijOn_out.mapsTo hf
    funext z
    by_cases hz : z ∈ upperHalf
    · exact eqOn_of_ne h1.2.1.continuousOn hf'.2.1.continuousOn (fun z hz h0 =>
        (hC' f z h0).trans (h z hz h0).symm) hz
    · rw [h1.1 z hz, hf'.1 z hz]
  have hint (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) : C.Intertwines
      (dbarOperator (Fin.elim0 : Fin 0 → ℝ) fun z => (1 - t) • B z)
      (dbarOperator (Fin.elim0 : Fin 0 → ℝ) fun z => (1 - t) • B' z) := by
    have hBt := smul_mem_closedPotentials hBc (1 - t)
    have hm {u : ℂ → Vec} (hu : u ∈ closedSectionSpace) := dbarOperator_mem_closedTargets hBt hu
    refine ⟨(realises_closed hBt).isLinearMap, fun u hu => hm hu, fun u hu =>
      (hout (hm (C.bijOn_back.mapsTo hu)) (dbarOperator_mem_closedTargets
        (smul_mem_closedPotentials hBc' (1 - t)) hu) fun z hz h0 => ?_).symm⟩
    have h2 : C.back u ∈ closedSections := C.bijOn_back.mapsTo hu
    have h3 (w : ℂ) (hw : w ≠ 0) : u w = C.back u (invert w) := by
      rw [hC u _ (invert_ne_zero hw), invert_invert hw]
    rw [invertForm_dbarOperator hz h0
      (h2.2.1.differentiableOn (by simp) _ (invert_mem_upperHalf hz)), dbarOperator_apply _ _ hz,
      dbarOperator_apply _ _ hz, fderivWithin_congr_of_ne (fun w _ => h3 w) hz h0, h3 z h0]
    simp only [h z hz h0, invertForm, smul_comm (1 - t)]
  obtain ⟨h1, h2⟩ := hs'.isFraming hs0
  have key := C.transportSign hint h1 h2 hs'
  have e1 : (fun j => C.out (ψ j)) = ψ' := funext fun j => hout (h1.1 j) (hψ' j) (hψ j)
  have e2 : (fun u i => Q i (C.back u)) = fun ξ i => Q i fun z => ξ (invert z) :=
    funext₂ fun ξ i => congrFun (hQC i) ξ
  have e3 : (fun u i => standardForms i (C.back u)) = fun ξ i => standardForms i ξ :=
    funext₂ fun ξ i => by
      rw [standardForms, hC ξ _ Complex.I_ne_zero, show invert Complex.I = Complex.I by
        simp [invert, neg_div]]
      rfl
  change TransportSign _ _ _ _ ⟨m, n, fun j => C.out (ψ j), fun u i => Q i (C.back u), M⟩
    ⟨0, 3, fun j => C.out (Fin.elim0 j), fun u i => standardForms i (C.back u), 0⟩ _ at key
  rwa [e1, e2, e3, show (fun j : Fin 0 => C.out (Fin.elim0 j)) = Fin.elim0 from
    funext fun j => j.elim0] at key

/-- A term of order zero in the coordinate `-1 / z` and in another frame. -/
theorem gaugePotential_invert {Φ Ψ : ℂ → Vec →L[ℂ] Vec} {B B' : ℂ → Vec →L[ℝ] Vec}
    (hΦ : ContDiffOn ℝ ∞ Φ upperHalf) (h : ∀ z ∈ upperHalf, z ≠ 0 → Ψ z = Φ (invert z))
    (hB : ∀ z ∈ upperHalf, z ≠ 0 → B' z = invertForm B z) {z : ℂ} (hz : z ∈ upperHalf)
    (h0 : z ≠ 0) : gaugePotential Ψ B' z = invertForm (gaugePotential Φ B) z := by
  have h1 : DifferentiableWithinAt ℝ (fun w => (Φ w).restrictScalars ℝ) upperHalf (invert z) :=
    ((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff.comp_contDiffOn
      hΦ).differentiableOn (by simp) _ (invert_mem_upperHalf hz)
  refine ContinuousLinearMap.ext fun v => ?_
  have h2 := apply_mul_add_smul ((ContinuousLinearMap.apply ℝ Vec v).comp
    (fderivWithin ℝ (fun w => (Φ w).restrictScalars ℝ) upperHalf (invert z))) (z ^ 2)⁻¹
  have h3 : (starRingEnd ℂ) (z ^ 2)⁻¹ = ((starRingEnd ℂ) z ^ 2)⁻¹ := by simp
  simp only [gaugePotential, invertForm]
  rw [fderivWithin_congr_of_ne (f := fun w => (Φ (invert w)).restrictScalars ℝ)
    (fun w hw hw0 => by rw [h w hw hw0]) hz h0, fderivWithin_comp_invert hz h0 h1,
    fderivWithin_comp_invert hz h0 h1, h z hz h0, hB z hz h0]
  have h4 := congrArg (Φ (invert z)).inverse h2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, h3, map_add, map_smul,
    smul_add, mul_one] at h4
  simpa [invertForm] using h4

/-- Terms of order zero in another frame are smooth. -/
theorem contDiffOn_gauged {Φ : ℂ → Vec →L[ℂ] Vec} (hΦ : ContDiffOn ℝ ∞ Φ upperHalf)
    (hb : ∀ z ∈ upperHalf, Function.Bijective (Φ z)) {B : ℂ → Vec →L[ℝ] Vec}
    (hB : ContDiffOn ℝ ∞ B upperHalf) : ContDiffOn ℝ ∞ (gaugePotential Φ B) upperHalf :=
  (contDiffOn_gaugePotential (Φ := fun _ => Φ) (B := fun _ => B) (hΦ.comp contDiffOn_snd
    fun _ h => h.2) (fun _ => hb) (hB.comp contDiffOn_snd fun _ h => h.2)).comp
      (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id).contDiffOn fun _ hz => ⟨trivial, hz⟩

/-- A trivialisation over the closed disc in the coordinate `-1 / z`. -/
theorem EndProblem.IsClosedGauge.turned {E E' : EndProblem} {Φ : ℂ → Vec →L[ℂ] Vec}
    (hΦ : E.IsClosedGauge Φ) (hF : ContinuousAt E'.frame 0)
    (hF' : ∀ s ≠ 0, E'.frame s = E.frame (-1 / s)) :
    ∃ Ψ, E'.IsClosedGauge Ψ ∧ ∀ z ∈ upperHalf, z ≠ 0 → Ψ z = Φ (invert z) := by
  obtain ⟨hs, hb, ⟨Ψ, hΨ, hΨ0, hΨΦ⟩, h⟩ := hΦ
  refine ⟨Ψ, ⟨hΨ, fun z hz => ?_, ⟨Φ, hs, hb 0 zero_mem_half, fun z hz h0 => ?_⟩, fun s v => ?_⟩,
    hΨΦ⟩
  · rcases eq_or_ne z 0 with rfl | h0
    · exact hΨ0
    · exact hΨΦ z hz h0 ▸ hb _ (invert_mem_upperHalf hz)
  · rw [hΨΦ _ (invert_mem_upperHalf hz) (invert_ne_zero h0), invert_invert h0]
  · have h1 (s : ℝ) (hs : s ≠ 0) : E'.frame s v = Ψ s fun i => (v i : ℂ) := by
      rw [hF' s hs, h, hΨΦ _ (by simp [upperHalf]) (by simpa using hs), invert_ofReal]
    rcases eq_or_ne s 0 with rfl | hs0
    swap
    · exact h1 s hs0
    have h2 : ContinuousAt (fun s : ℝ => Ψ s fun i => (v i : ℂ)) 0 :=
      ((hΨ.continuousOn.comp_continuous Complex.continuous_ofReal fun s => by
        simp [upperHalf]).clm_apply continuous_const).continuousAt
    exact tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] (0 : ℝ))
      ((hF.clm_apply continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds)
      (h2.tendsto.mono_left nhdsWithin_le_nhds) (eventually_of_mem self_mem_nhdsWithin h1)

/-- The problem `E` in the coordinate `-1 / z`, with the boundary condition `F`, the term of order
zero `B` and the images `ψ`. -/
def EndProblem.turned (E : EndProblem) (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (B : ℂ → Vec →L[ℝ] Vec)
    (ψ : Fin E.unknowns → ℂ → Vec) : EndProblem :=
  ⟨F, B, E.unknowns, ψ, E.equations, fun i ξ => E.form i fun z => ξ (invert z)⟩

/-- **The sign of a problem on the closed disc stays the same in the coordinate `-1 / z`**, if its
equations do not read the value at the origin. -/
theorem EndProblem.HasClosedSign.turned {E : EndProblem} {σ : ℤˣ} (hE : E.HasClosedSign σ)
    (hEF : ContinuousAt E.frame 0) (hEB : ContDiffOn ℝ ∞ E.potential upperHalf)
    (hq : ∀ i, E.form i ∈ discForms fun _ : Fin 1 => (0 : ℝ))
    {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} (hF : ContinuousAt F 0) (hF' : ∀ s ≠ 0, F s = E.frame (-1 / s))
    {B : ℂ → Vec →L[ℝ] Vec} (hB : ContDiffOn ℝ ∞ B upperHalf)
    (hB' : ∀ z ∈ upperHalf, z ≠ 0 → B z = invertForm E.potential z) {ψ : Fin E.unknowns → ℂ → Vec}
    (hψ : ∀ j, ContDiffOn ℝ ∞ (ψ j) upperHalf) (hψ0 : ∀ j, ∀ z ∉ upperHalf, ψ j z = 0)
    (hψ' : ∀ j, ∀ z ∈ upperHalf, z ≠ 0 → ψ j z = invertForm (E.image j) z) :
    (E.turned F B ψ).HasClosedSign σ := by
  obtain ⟨⟨Φ, hΦ⟩, hE⟩ := hE
  refine ⟨(hΦ.turned (E' := E.turned F B ψ) hF hF').imp fun _ h => h.1, fun Ψ hΨ => ?_⟩
  obtain ⟨Φ, hΦ, hΦΨ⟩ := hΨ.turned hEF fun s hs => by
    change _ = F (-1 / s)
    rw [hF' _ (div_ne_zero (by norm_num) hs)]
    congr 1
    field_simp
  have hΨΦ (z : ℂ) (hz : z ∈ upperHalf) (h0 : z ≠ 0) : Ψ z = Φ (invert z) := by
    rw [hΦΨ _ (invert_mem_upperHalf hz) (invert_ne_zero h0), invert_invert h0]
  have key := hE Φ hΦ
  have hm (j : Fin E.unknowns) : (fun z => (Φ z).inverse (E.image j z)) ∈ closedTargets :=
    (TransportSign.isFraming key σ.ne_zero).1.1 j
  have h1 (j : Fin E.unknowns) (z : ℂ) (hz : z ∈ upperHalf) (h0 : z ≠ 0) :
      (Ψ z).inverse (ψ j z) = invertForm (fun z => (Φ z).inverse (E.image j z)) z := by
    rw [hψ' j z hz h0, hΨΦ z hz h0, invertForm, invertForm, map_smul]
  have h2 := key.turned (ψ' := fun j z => (Ψ z).inverse (ψ j z)) (contDiffOn_gauged hΦ.1 hΦ.2.1 hEB)
    (contDiffOn_gauged hΨ.1 hΨ.2.1 hB) (fun z hz h0 => gaugePotential_invert hΦ.1 hΨΦ hB' hz h0)
    (fun j => ⟨fun z hz => ?_, ?_, _, (hm j).2.1, fun z hz h0 => ?_⟩) h1
    (fun i => gauge_mem_discForms Φ (hq i)) σ.ne_zero
  · have e : (fun (ξ : ℂ → Vec) i => E.form i fun z => Ψ (invert z) (ξ (invert z))) =
        fun ξ i => E.form i fun z => Φ z (ξ (invert z)) := funext₂ fun ξ i =>
      eq_of_mem_discForms (hq i) fun z hz => by
        rw [hΦΨ z hz.1 (by simpa using hz.2 0)]
    change KnotContact.HasClosedSign _ ⟨E.unknowns, E.equations, fun j z => (Ψ z).inverse (ψ j z),
      fun ξ i => E.form i fun z => Ψ (invert z) (ξ (invert z)), 0⟩ _
    rw [e]
    exact h2
  · simp only [hψ0 j z hz, map_zero]
  · exact ((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff.comp_contDiffOn
      (contDiffOn_frame_inverse hΨ.1 hΨ.2.1)).clm_apply (hψ j)
  · rw [invertForm, h1 j _ (invert_mem_upperHalf hz) (invert_ne_zero h0)]
    exact (invertForm_invertForm (fun z => (Φ z).inverse (E.image j z)) h0).symm

end KnotContact

end
