/-
The signs of solutions with insertions for two complex structures on forms.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.ClassOfCharge
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Number
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.SwapField
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.TwoFields

/-!
# Comparison of complex structures on forms

The signs of solutions with insertions are defined by a complex structure on forms.  For another
complex structure the signs of all solutions with the same limits change in the same way, for all
charges, perturbations and insertions.

## Main definitions

* `FurtherProofs.PropertyP.HasSameLimits e q A B τ`: the connections have the same limits.

## Main results

* `FurtherProofs.PropertyP.HasSameLimits.exists_isOuterTransform`: a function which carries one
  connection to the other outside a compact set.
* `FurtherProofs.PropertyP.HasSameLimits.insertionSign_mul_eq`: the quotient of the signs.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open MeasureTheory Set Manifold Filter Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {A B : Fin 4 → M → ℍ[ℝ]} {τ : M → ℝ}

variable (e q A B τ) in
/-- Far out, where `τ` is large, a twisted function with values in the unit quaternions carries the
connection `A` to `B`, up to a bounded form in `L²`. -/
def HasSameLimits : Prop :=
  ∃ (u : M → ℍ[ℝ]) (R : ℝ), (∀ x, R < τ x → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x ∧ ‖u x‖ = 1 ∧
      ∀ g : G, u (g • x) * q g = q g * u x) ∧
    MemLp (toForm (gaugeTransform e u A - B)) 2 ((frameVolume e).restrict {x | R < τ x}) ∧
    ∃ C, ∀ x, R < τ x → ‖toForm (gaugeTransform e u A - B) x‖ ≤ C

variable [I.Boundaryless] [T2Space M]

/-- **Connections with the same limits** are carried to each other outside a compact set by a
twisted function whose zeros lie in the translates of a given open set. -/
theorem HasSameLimits.exists_isOuterTransform [PreconnectedSpace M] [Finite G]
    (h : HasSameLimits e q A B τ) (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x)
    (hA : ∃ C, ∀ i x, ‖A i x‖ ≤ C) (hB : ∃ C, ∀ i x, ‖B i x‖ ≤ C) {K : Set M} (hK : IsCompact K)
    {U : Set M} (hU : IsOpen U) (hUn : U.Nonempty) : ∃ (w : M → ℍ[ℝ]) (L : Set M), IsOuterTransform e q A B w L ∧ K ⊆ L ∧
      ∀ x, w x = 0 → ∃ g : G, g • x ∈ U := by
  obtain ⟨u, R, hu, h2, C, hC⟩ := h
  have := isLocallyFiniteMeasure_frameVolume he
  have hE : finrank ℝ E = 4 :=
    (finrank_eq_card_basis (he.toBasisAt (mem_univ hUn.some))).trans (by simp)
  obtain ⟨v₀, hv₀, hv₀t, hv₀u⟩ := exists_isTwisted_eq_of_lt ht hτ.contMDiff hτG fun x hx =>
    ⟨(hu x hx).1, (hu x hx).2.2⟩
  obtain ⟨w, hw, hwt, ⟨L₀, hL₀, hwL₀⟩, hwU⟩ := ht.exists_isTwisted_zeros_mem hE hv₀ hv₀t
    (hτ.isCompact_le (R + 2)) (fun x hx h3 => by
      have hx' : R + 2 < τ x := not_le.1 hx
      have h4 := (hu x (by linarith)).2.1
      rw [← hv₀u x hx', h3, norm_zero] at h4
      exact zero_ne_one h4) hU hUn
  set L := L₀ ∪ {x | τ x ≤ R + 2} ∪ K with hL
  have hLc : IsCompact L := (hL₀.union (hτ.isCompact_le _)).union hK
  have hLτ : ∀ x ∉ L, R < τ x ∧ w x = u x := fun x hx => by
    have h3 := not_or.1 (not_or.1 hx).1
    have h4 : R + 2 < τ x := not_le.1 h3.2
    exact ⟨by linarith, by rw [hwL₀ x h3.1, hv₀u x h4]⟩
  have hwu : ∀ x ∉ L, w =ᶠ[𝓝 x] u := fun x hx => by
    filter_upwards [hLc.isClosed.isOpen_compl.mem_nhds hx] with y hy using (hLτ y hy).2
  have hform : ∀ x ∉ L, toForm (gaugeTransform e w A - B) x =
      toForm (gaugeTransform e u A - B) x := fun x hx => by
    ext i : 1
    simp only [toForm_apply, Pi.sub_apply, gaugeTransform_congr (hwu x hx)]
  have hm := hLc.measurableSet.compl
  refine ⟨w, L, ⟨hLc, fun _ => hw _, hwt, fun {x} hx => ?_, ?_, ?_⟩, subset_union_right, hwU⟩
  · rw [(hLτ x hx).2, (hu x (hLτ x hx).1).2.1]
  · refine (memLp_congr_ae (ae_restrict_of_forall_mem hm hform)).2 ?_
    exact memLp_four_of_norm_le (h2.mono_measure (Measure.restrict_mono
      (fun x hx => (hLτ x hx).1) le_rfl)) (ae_restrict_of_forall_mem hm fun x hx =>
        hC x (hLτ x hx).1)
  · obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    refine ⟨C + b + a, fun i x hx => ?_⟩
    have h3 := (hu x (hLτ x hx).1).2.1
    have h4 : ‖w x‖ = 1 := by rw [(hLτ x hx).2, h3]
    have h5 : w x ≠ 0 := norm_ne_zero_iff.1 (h4 ▸ one_ne_zero)
    rw [frameDeriv_eq_of_gaugeTransform (A := A) h5]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, h4, one_mul, mul_one]
    refine add_le_add ?_ (ha i x)
    have h6 : gaugeTransform e w A i x = toForm (gaugeTransform e w A - B) x i + B i x := by
      simp
    rw [h6, hform x hx]
    exact (norm_add_le _ _).trans (add_le_add ((PiLp.norm_apply_le _ i).trans
      (hC x (hLτ x hx).1)) (hb i x))

variable [SigmaCompactSpace M] [Fintype G] {he : IsLocalFrameOn I E ∞ e univ} {s s' : M → ℍ[ℝ]}

/-- The linearised equation is a deformation operator, up to a limit of operators of finite rank. -/
theorem IsLinearization.hasDeformationPart {P : Perturbation (I := I) e q} (hP : P.HasCompactDomain)
    (ht : IsTwist e q) (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) {C : ℝ≥0} (hC : IsEmbedded he q C)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)} (hD : IsLinearization he P A D) :
    HasDeformationPart A D := by
  refine ⟨deformationOperator ht hA hm, coeFn_deformationOperator ht hA hm, ?_⟩
  rw [hD.eq hd (isLinearization_sliceDeriv ht hA hm hC hd)]
  have h1 := perturbationDeriv_mem_approximable hA ht hC hd hP 0
  convert h1 using 1
  simp [sliceDeriv]

variable {ι κ Φ ι' κ' Φ' : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  [FiniteDimensional ℂ Φ] [Fintype ι'] [Fintype κ'] [NormedAddCommGroup Φ'] [NormedSpace ℂ Φ']
  [FiniteDimensional ℂ Φ'] {P P' : Perturbation (I := I) e q} {C : Insertions e G ι κ Φ}
  {C' : Insertions e G ι' κ' Φ'} {x : ι → M} {x' : ι' → M}

/-- **Two complex structures on forms** give the same quotient of signs for all solutions with the
same limits. -/
theorem HasSameLimits.insertionSign_mul_eq [PreconnectedSpace M] [Nonempty M]
    (h : HasSameLimits e q A B τ) (ht : IsTwist e q) (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (hA : IsConnection I q A) (hB : IsConnection I q B)
    (hA' : ∃ C, ∀ i x, ‖A i x‖ ≤ C) (hB' : ∃ C, ∀ i x, ‖B i x‖ ≤ C) {N : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) {K₀ : ℝ≥0} (hK₀ : IsEmbedded he q K₀)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (hs : IsComplexField he G s)
    (hs' : IsComplexField he G s') (hP : P.HasCompactDomain) (hP' : P'.HasCompactDomain)
    (hC : C.IsAdmissible P) (hC' : C'.IsAdmissible P') (hx : IsRegularInsertion he P C A x)
    (hx' : IsRegularInsertion he P' C' B x') :
    insertionSign P C A x ht hs * insertionSign P C A x ht hs' =
      insertionSign P' C' B x' ht hs * insertionSign P' C' B x' ht hs' := by
  obtain ⟨v, f, hv, hf, hfG, hfc, ⟨x₀, hx₀⟩, hfv⟩ :=
    exists_swapField hs hs' hτ.contMDiff hτ.isCompact_le hτG
  obtain ⟨w, L, hw, hfL, hfw⟩ := h.exists_isOuterTransform he ht hτ hτG hA' hB' hfc
    (isOpen_lt continuous_const hf.continuous) ⟨x₀, hx₀⟩
  obtain ⟨a, ha⟩ := hA'
  obtain ⟨b, hb⟩ := hB'
  have hm := memLp_top_deformationPotential (he := he) (fun i => (hA i).1.continuous) hN ha
  have hm' := memLp_top_deformationPotential (he := he) (fun i => (hB i).1.continuous) hN hb
  obtain ⟨⟨D, l⟩, hl, hinv⟩ := hx
  obtain ⟨⟨D', l'⟩, hl', hinv'⟩ := hx'
  have hD := hl.isLinearization.hasDeformationPart hP ht hA hm hK₀ hd
  have hD' := hl'.isLinearization.hasDeformationPart hP' ht hB hm' hK₀ hd
  have hAc : ∀ i, Continuous (A i) := fun i => (hA i).1.continuous
  have hBc : ∀ i, Continuous (B i) := fun i => (hB i).1.continuous
  rw [insertionSign_eq ht hA hm hK₀ hd hC hs hl hinv (hD.isAlmostComplex ht hAc hs),
    insertionSign_eq ht hA hm hK₀ hd hC hs' hl hinv (hD.isAlmostComplex ht hAc hs'),
    insertionSign_eq ht hB hm' hK₀ hd hC' hs hl' hinv' (hD'.isAlmostComplex ht hBc hs),
    insertionSign_eq ht hB hm' hK₀ hd hC' hs' hl' hinv' (hD'.isAlmostComplex ht hBc hs')]
  exact complexSign_mul_eq_of_isOuterTransform ht hK₀ hs hs' hv hAc hBc hw hf hfG hfL
    (fun x hx => by
      obtain ⟨g, hg⟩ := hfw x hx
      exact hfG g x ▸ hg) hfv hD hD' (valueLeft_comp_self ι Φ) (pointLeft_comp_self ι)
    (valueLeft_comp_self ι' Φ') (pointLeft_comp_self ι') hinv hinv'

end FurtherProofs.PropertyP
