/-
Perturbations on a product end have limits on the slices.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductTime
import Canon.Lemmas.FurtherProofs.PropertyP.Index.PerturbationTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SliceConnection
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.FarOut

/-!
# Perturbations and the operators on the slices

On a product end let a perturbation be a term of the connections on the slices, and let a connection
be near a connection `β` on the slices far out.  Then the derivative of the perturbation has a limit
on the slices, the derivative of the term at `β`.

## Main results

* `FurtherProofs.PropertyP.Perturbation.IsLocalOver.isSmallFarOut_sub`: derivatives at connections
  which are close far out.
* `FurtherProofs.PropertyP.IsProductEnd.exists_isConnection`: connections with given slices.
* `FurtherProofs.PropertyP.IsProductEnd.hasSliceLimit_perturbationTerm`: the limit.
-/

open scoped Manifold ContDiff ENNReal NNReal Matrix Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory
open SeibergWitten (coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {e : Fin 4 → (x : M) → TangentSpace I x}
  {τ : M → ℝ} {P : Perturbation (I := I) e q} {A X : Fin 4 → M → ℍ[ℝ]} {T : ℝ}

/-- Points on a positive level. -/
private theorem eq_of_max_eq {a b : ℝ} (hb : 0 < b) (h : max 0 a = max 0 b) : a = b := by
  rw [max_eq_right hb.le] at h
  rcases le_or_gt a 0 with ha | ha
  · exact absurd ((max_eq_left ha).symm.trans h) hb.ne
  · exact (max_eq_right ha.le).symm.trans h

/-- The values of a majorant at functions which are small far out. -/
theorem Perturbation.IsLocalOver.ae_majorant_le (hP : P.IsLocalOver fun x => max 0 (τ x))
    (hT : 0 ≤ T) {a : M → ℝ≥0∞} (ha : Measurable a) {δ : ℝ≥0} (haδ : ∀ x, T < τ x → a x ≤ δ) :
    ∀ᵐ x ∂frameVolume e, T < τ x → P.majorant.toFun a x ≤ P.majorant.bound * δ := by
  have h1 : eLpNorm (P.majorant.toFun fun x => min (a x) δ) ∞ (frameVolume e) ≤
      P.majorant.bound * δ :=
    (P.majorant.eLpNorm_le (ha.min measurable_const) le_top).trans (mul_le_mul_right
      (eLpNormEssSup_le_of_ae_enorm_bound (ae_of_all _ fun x => min_le_right _ _)) _)
  filter_upwards [ae_le_eLpNormEssSup (μ := frameVolume e)
    (f := P.majorant.toFun fun x => min (a x) δ)] with x h2 hx
  rw [hP a (fun x => min (a x) δ) x fun y hy => ?_]
  · exact h2.trans h1
  · exact (min_eq_left (haδ y (by rwa [eq_of_max_eq (hT.trans_lt hx) hy]))).symm

/-- Functions with support far out are equal to their cut-offs. -/
theorem twistedSmul_eq_self {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V}
    (hθ : IsBoundedCutoff e fun x => 1 - stepCutoff T (τ x))
    (hθG : ∀ (g : G) (x : M), 1 - stepCutoff T (τ (g • x)) = 1 - stepCutoff T (τ x))
    {u : TwistedLp r V₀ 2 (frameVolume e)}
    (hu : ∀ᵐ x ∂frameVolume e, τ x ≤ T + 1 → u.1 x = 0) : twistedSmul hθ hθG u = u :=
  Subtype.ext (Lp.ext (by
    filter_upwards [coeFn_lpSmul hθ u.1, hu] with x h1 h2
    refine h1.trans ?_
    rcases le_or_gt (τ x) (T + 1) with hx | hx
    · rw [h2 hx, smul_zero]
    · rw [stepCutoff_eq_zero hx.le, sub_zero, one_smul]))

section Close

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G]
  {he : IsLocalFrameOn I E ∞ e univ} {C : ℝ≥0} (hA : IsConnection I q A) (hX : IsConnection I q X)
  (hC : IsEmbedded he q C) (ht : IsTwist e q)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))

/-- **Derivatives of a perturbation at connections which are close far out.** -/
theorem Perturbation.IsLocalOver.isSmallFarOut_sub (hP : P.IsLocalOver fun x => max 0 (τ x))
    (hτ : ∀ T > 0, IsBoundedCutoff e fun x => 1 - stepCutoff T (τ x))
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x)
    (hAX : ∀ ε > 0, ∃ T, ∀ x, T < τ x → ∀ i, ‖A i x - X i x‖ ≤ ε) :
    IsSmallFarOut τ (perturbationTerm P hA hC ht hd 0 - perturbationTerm P hX hC ht hd 0) :=
      fun ε hε => by
  have hr := ht.isIsometricAction_twistForm
  set B := perturbationTerm P hA hC ht hd 0
  set B' := perturbationTerm P hX hC ht hd 0
  set c := P.majorant.bound
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ c * (4 * δ) * (4 * c) ≤ ε := by
    refine ⟨(ε / (16 * (c ^ 2 + 1))).toNNReal, Real.toNNReal_pos.2 (by positivity), ?_⟩
    rw [Real.coe_toNNReal _ (by positivity)]
    have h1 : (c : ℝ) * (4 * (ε / (16 * (c ^ 2 + 1)))) * (4 * c) = c ^ 2 / (c ^ 2 + 1) * ε := by
      field_simp
      ring
    rw [h1]
    exact mul_le_of_le_one_left hε.le ((div_le_one (by positivity)).2 (by linarith))
  obtain ⟨T, hT⟩ := hAX δ hδ
  set T' := max T 1
  have hT' : 0 < T' := one_pos.trans_le (le_max_right _ _)
  have hθ := hτ T' hT'
  have hθG : ∀ (g : G) (x : M), 1 - stepCutoff T' (τ (g • x)) = 1 - stepCutoff T' (τ x) :=
    fun g x => by rw [hτG]
  set m : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) := twistedSmul hθ hθG
  have h1 := hP.ae_majorant_le hT'.le (a := formSize (A - X))
    (Finset.measurable_fun_sum _ fun i _ =>
      ((hA i).1.continuous.sub (hX i).1.continuous).enorm.measurable) (δ := 4 * δ) fun x hx => by
    refine (Finset.sum_le_card_nsmul _ _ (δ : ℝ≥0∞) fun i _ => ?_).trans (by simp)
    rw [← ofReal_norm, ENNReal.ofReal_le_coe]
    exact hT x ((le_max_left _ _).trans_lt hx) i
  have h2 : ∀ J w, IsSmoothJet J w →
      ‖(B - B') (m (twistedValue (twistForm q) imaginaryForms he J))‖ ≤
        ε * ‖m (twistedValue (twistForm q) imaginaryForms he J)‖ := fun J w hJ => by
    have h3 := hJ.twistedJetSmul ht hr hθ hθG
    set J' := twistedJetSmul ht hr he hθ hθG J
    set w' : M → FormSpace := fun x => (1 - stepCutoff T' (τ x)) • w x
    have h4 : m (twistedValue (twistForm q) imaginaryForms he J) =
      twistedValue (twistForm q) imaginaryForms he J' := Subtype.ext (jetValue_jetSmul hθ J.1).symm
    rw [h4]
    have h5 : ∀ᵐ x ∂frameVolume e, ‖((B - B') (twistedValue _ _ he J')).1 x‖ₑ ≤
        ((c * (4 * δ) : ℝ≥0) : ℝ≥0∞) * P.majorant.toFun (formSize (components w')) x := by
      filter_upwards [coeFn_perturbationTerm_zero P hA hC ht hd h3,
        coeFn_perturbationTerm_zero P hX hC ht hd h3,
        Lp.coeFn_sub (B (twistedValue _ _ he J')).1 (B' (twistedValue _ _ he J')).1, h1]
        with x h5 h6 h7 h8
      have h9 := P.formSize_deriv_sub_le x hX h3.isConnection (hA.sub hX)
      rw [add_sub_cancel] at h9
      have h10 : ((B - B') (twistedValue _ _ he J')).1 x =
          selfDualForm (P.deriv A (components w') - P.deriv X (components w')) x := by
        refine h7.trans ?_
        rw [Pi.sub_apply, h5, h6, selfDualForm_sub]
      rw [h10]
      refine (enorm_selfDualForm_le _ _).trans (h9.trans ?_)
      rcases le_or_gt (τ x) T' with hx | hx
      · rw [hP.majorant_eq_zero (a := components w') fun y hy i => ?_, mul_zero, mul_zero]
        have h11 : τ y ≤ T' := (le_max_right 0 (τ y)).trans
          ((show max 0 (τ y) = max 0 (τ x) from hy).trans_le (max_le hT'.le hx))
        show ((1 - stepCutoff T' (τ y)) • w y) i = 0
        rw [stepCutoff_eq_one h11, sub_self, zero_smul]
        rfl
      · exact mul_le_mul_left (h8 hx) _
    have h6 : eLpNorm w' 2 (frameVolume e) =
        eLpNorm (twistedValue _ _ he J').1 2 (frameVolume e) :=
      eLpNorm_congr_ae h3.coeFn_twistedValue.symm
    have h7 : eLpNorm (P.majorant.toFun (formSize (components w'))) 2 (frameVolume e) ≤
        c * (4 * eLpNorm (twistedValue _ _ he J').1 2 (frameVolume e)) := by
      refine (P.majorant.eLpNorm_le (Finset.measurable_fun_sum _ fun i _ =>
        (h3.isConnection i).1.continuous.enorm.measurable) one_le_two).trans ?_
      rw [← h6]
      exact mul_le_mul_right (eLpNorm_formSize_le w' 2 _) _
    have h8 := ENNReal.toReal_mono (by finiteness) ((eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul'
      (g := P.majorant.toFun (formSize (components w'))) h5 2).trans (mul_le_mul_right h7 _))
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.coe_toReal, ENNReal.toReal_ofNat, ← Lp.norm_def, ← Lp.norm_def] at h8
    refine (h8.trans_eq ?_).trans (mul_le_mul_of_nonneg_right hδε (norm_nonneg _))
    push_cast
    rw [← norm_eq_norm_coe]
    ring
  refine ⟨T' + 1, fun u hu => ?_⟩
  rw [← twistedSmul_eq_self hθ hθG hu]
  exact ((denseRange_twistedValue ht hr).comp hd (twistedValue _ _ he).continuous).induction_on
    (p := fun u => ‖(B - B') (m u)‖ ≤ ε * ‖m u‖) u (isClosed_le ((B - B') ∘L m).continuous.norm
      (m.continuous.norm.const_mul ε)) fun w => h2 _ _ (isSmoothJet_smoothJet w)

end Close

section End

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [MulAction G N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {hf : IsLocalFrameOn J E' ∞ f univ} {S : SliceTerm hf q} {ρ : ℝ → ℝ} {β : Fin 3 → N → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] in
omit [IsManifold I ∞ M] in
/-- **Functions of the time on a product end** which vanish near the beginning of the end. -/
theorem IsProductEnd.isBoundedCutoff_one_sub_step (h : IsProductEnd G f e τ R j)
    (hτ : Continuous τ) {T : ℝ} (hT : 0 < T) :
    IsBoundedCutoff e fun x => 1 - stepCutoff T (τ x) := by
  obtain ⟨D, -, hD⟩ := exists_bound_deriv_stepCutoff
  have hd := ((contDiff_stepCutoff T).differentiable (by simp))
  have hc : ∀ x, τ x < T → (fun x => 1 - stepCutoff T (τ x)) =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    filter_upwards [hτ.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    rw [stepCutoff_eq_one hy.le, sub_self]
  have hs : ∀ x, 0 < τ x → ContMDiffAt I 𝓘(ℝ) ∞ τ x := fun x hx =>
    h.isProductPart.contMDiffOn_time.contMDiffAt
      ((isOpen_lt continuous_const hτ).mem_nhds (show 0 < τ x from hx))
  refine ⟨fun x => ?_, max D 1, fun x => ⟨(abs_le.2 ⟨?_, ?_⟩).trans (le_max_right _ _),
    fun i => ?_⟩⟩
  · rcases lt_or_ge (τ x) T with hx | hx
    · exact contMDiffAt_const.congr_of_eventuallyEq (hc x hx)
    · exact (contDiff_const.sub (contDiff_stepCutoff T)).contMDiff.contMDiffAt.comp x
        (hs x (hT.trans_le hx))
  · linarith [stepCutoff_le_one T (τ x)]
  · linarith [stepCutoff_nonneg T (τ x)]
  · rcases lt_or_ge (τ x) T with hx | hx
    · rw [frameDeriv, (hc x hx).mfderiv_eq, mfderiv_const]
      exact (abs_zero (α := ℝ)).trans_le (zero_le_one.trans (le_max_right _ _))
    · have hx0 := hT.trans_le hx
      have h1 : frameDeriv e i (fun x => 1 - stepCutoff T (τ x)) x =
          -deriv (stepCutoff T) (τ x) * frameDeriv e i τ x := by
        have h1 := ((hasMFDerivAt_iff_hasFDerivAt.mpr ((hd (τ x)).hasDerivAt.const_sub
          1).hasFDerivAt).comp x ((hs x hx0).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
        refine (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) h1).trans ?_
        exact mul_comm _ _
      obtain ⟨y, hy⟩ := h.exists_eq hx0
      have h2 : |frameDeriv e i τ x| ≤ 1 := by
        rw [← hy, h.isProductPart.frameDeriv_time (p := (τ x, y)) hx0]
        exact entry_norm_bound_of_unitary
          (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem y)).1 0 i
      rw [h1, abs_mul, abs_neg]
      exact (mul_le_of_le_one_right (abs_nonneg _) h2).trans ((hD _ _).trans (le_max_left _ _))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] in
/-- **Connections with given slices far out.** -/
theorem IsProductEnd.exists_isConnection (h : IsProductEnd G f e τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f q) (hτ : Continuous τ)
    (hβ : IsConnection J q β) : ∃ X, IsConnection I q X ∧ ∀ x, 2 ≤ τ x → ∀ i,
      X i x = ∑ l : Fin 3, R (j.symm x).2 l.succ i • β l (j.symm x).2 := by
  set χ : ℝ → ℝ := fun t => Real.smoothTransition (t - 1)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  obtain ⟨hS, -, -⟩ := h.isTurnField he ht ht'
  have hβ' : IsConnection J q (Fin.cons 0 β : Fin 4 → N → ℍ[ℝ]) :=
    Fin.cases ⟨contMDiff_const, fun _ => rfl, fun g y => by simp⟩ hβ
  have hb : ContMDiff J 𝓘(ℝ, FormSpace) ∞ (toForm (Fin.cons 0 β)) :=
    PiLp.contDiff_toLp.comp_contMDiff (contMDiff_pi_space.2 fun i => (hβ' i).1)
  have hbr : IsCarried (twistForm q) imaginaryForms (toForm (Fin.cons 0 β)) :=
    ⟨fun y i => (hβ' i).2.1 y, fun g y => PiLp.ext fun i => (hβ' i).2.2 g y⟩
  set w := endFunction τ j (fun y => formTurn (R y)ᵀ) χ (toForm (Fin.cons 0 β))
  have hwr := h.isCarried_endFunction hS χ hbr
  have hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w := fun x => by
    rcases le_or_gt (τ x) 0 with hx | hx
    · refine (contMDiffAt_const (c := (0 : FormSpace))).congr_of_eventuallyEq ?_
      filter_upwards [hτ.continuousAt.eventually (gt_mem_nhds (hx.trans_lt one_pos))] with y hy
      by_cases hy0 : 0 < τ y
      · refine (endFunction_of_pos hy0).trans ?_
        rw [h.fst_symm hy0, show χ (τ y) = 0 from
          Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
      · exact endFunction_of_nonpos hy0
    · have h0 : x ∈ j.target := h.target_eq ▸ hx
      have h1 := h.contMDiffOn_symm.contMDiffAt (j.open_target.mem_nhds h0)
      refine ((hχ.contMDiff.contMDiffAt.comp x (contMDiffAt_fst.comp x h1)).smul
        ((hS.contMDiff.contMDiffAt.comp x (contMDiffAt_snd.comp x h1)).clm_apply
          (hb.contMDiffAt.comp x (contMDiffAt_snd.comp x h1)))).congr_of_eventuallyEq ?_
      filter_upwards [hτ.continuousAt.eventually (lt_mem_nhds hx)] with y hy
      exact endFunction_of_pos hy
  refine ⟨components w, fun i => ⟨(PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ])
    i).contDiff.comp_contMDiff hw, fun x => hwr.mem x i, fun g x =>
      congrArg (fun a : FormSpace => a i) (hwr.smul g x)⟩, fun x hx i => ?_⟩
  have hx0 : 0 < τ x := by linarith
  have h1 : w x = formTurn (R (j.symm x).2)ᵀ (toForm (Fin.cons 0 β) (j.symm x).2) := by
    refine (endFunction_of_pos hx0).trans ?_
    rw [h.fst_symm hx0, show χ (τ x) = 1 from
      Real.smoothTransition.one_of_one_le (by linarith), one_smul]
  refine (congrArg (fun a : FormSpace => a i) h1).trans ((formTurn_apply _ _ i).trans ?_)
  rw [Fin.sum_univ_succ]
  refine (congrArg (· + _) (smul_zero _)).trans (zero_add _)

/-- The derivative of a term of the slices in the direction of a product. -/
private theorem selfDualForm_deriv_endFunction (hP : P.IsEndTerm S τ R j ρ)
    (h : IsProductEnd G f e τ R j) (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (ht' : IsTwist f q) (hρ : ∀ t, T < t → ρ t = 1) (hX : IsConnection I q X)
    (hXβ : ∀ t, T < t → sliceForm R j X t = β) {v : N → FormSpace}
    (hv : IsConnection J q fun (i : Fin 3) y => v y i.succ) {k : ℝ → ℝ} (hk : ∀ t ≤ T, k t = 0)
    (hw : IsConnection I q (components (endFunction τ j (fun y => formTurn (R y)ᵀ) k v))) :
    selfDualForm (P.deriv X (components (endFunction τ j (fun y => formTurn (R y)ᵀ) k v))) =
      endFunction τ j (fun y => formTurn (valueTurn (R y))ᵀ) k
        (selfDualForm (S.deriv β fun i y => v y i.succ)) := by
  obtain ⟨-, hS, -⟩ := h.isTurnField he ht ht'
  obtain ⟨-, -, hS'⟩ := h.isTurnField_value he ht ht'
  funext x
  by_cases hx : 0 < τ x
  · set t := (j.symm x).1
    set y := (j.symm x).2
    have hxt : j (t, y) = x := j.right_inv (h.target_eq ▸ hx)
    have ht0 : 0 < t := by rwa [← h.fst_symm hx] at hx
    have h1 : sliceForm R j (components (endFunction τ j (fun y => formTurn (R y)ᵀ) k v)) t =
        k t • fun i y => v y i.succ := by
      funext i z
      have h2 : sliceForm R j (components (endFunction τ j (fun y => formTurn (R y)ᵀ) k v)) t i z =
        formTurn (R z) (endFunction τ j (fun y => formTurn (R y)ᵀ) k v (j (t, z))) i.succ := rfl
      rw [h2, h.endFunction_coord (p := (t, z)) ht0, map_smul, hS]
      rfl
    have h2 : ∀ i, ∑ l, selfDualTurn (R y) i l • P.deriv X
        (components (endFunction τ j (fun y => formTurn (R y)ᵀ) k v)) l x =
          k t • S.deriv β (fun i y => v y i.succ) i y := fun i => by
      have h2 : IsConnection J q (sliceForm R j X t) := (h.isProductPart.isConnectionPath he ht ht'
        hX (φ := fun _ => t) contDiff_const fun _ => ht0).isConnection 0
      rw [← hxt, hP.deriv_eq i y hX hw ht0, h1, S.deriv_smul _ h2 hv]
      rcases le_or_gt t T with htT | htT
      · rw [hk t htT, zero_smul, zero_smul]
        exact smul_zero _
      · rw [hρ t htT, one_smul, hXβ t htT]
        rfl
    rw [endFunction_of_pos hx, ← hS' y (selfDualForm _ x), ← map_smul]
    congr 1
    ext i : 1
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [formTurn_valueTurn_zero]
      exact (smul_zero (k t)).symm
    · rw [formTurn_valueTurn_succ]
      exact h2 i
  · rw [endFunction_of_nonpos hx]
    have h1 : ∀ i, P.deriv X
        (components (endFunction τ j (fun y => formTurn (R y)ᵀ) k v)) i x = 0 :=
      hP.isLocalOver.deriv_eq_zero hX hw fun y hy i => by
        have h2 : ¬ 0 < τ y := fun hy' => by
          rw [max_eq_left (not_lt.1 hx), max_eq_right hy'.le] at hy
          exact hy'.ne' hy
        rw [components, endFunction_of_nonpos h2]
        rfl
    ext i : 1
    exact Fin.cases rfl (fun i => h1 i) i

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [BoundarylessManifold J N]
  [CompactSpace N] [Fintype G]

/-- An operator which vanishes on the products with functions of the time far out vanishes on the
functions with support far out. -/
theorem IsProductEnd.apply_eq_zero_of_products (h : IsProductEnd G f e τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (ht' : IsTwist f q) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} (hr : IsIsometricAction r V₀)
    {D : N → V →L[ℝ] V} (hD : IsTurnField J D r V₀) (hτ : Continuous τ)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (hT : 0 < T) {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {C : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] Y}
    {s : Set ↥(twistedLp r V₀ 2 (frameVolume f))} (hs : Dense s) (hC : ∀ v ∈ s, ∀ k : halfLineTests,
      (∀ t ≤ T, k.1 t = 0) → C (h.twistedProduct hf he hD v (halfLineToLp k)) = 0)
    {u : TwistedLp r V₀ 2 (frameVolume e)}
    (hu : ∀ᵐ x ∂frameVolume e, τ x ≤ T + 1 → u.1 x = 0) : C u = 0 := by
  have hθ := h.isBoundedCutoff_one_sub_step hτ hT
  have hθG : ∀ (g : G) (x : M), 1 - stepCutoff T (τ (g • x)) = 1 - stepCutoff T (τ x) :=
    fun g x => by rw [hτG]
  set m : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] TwistedLp r V₀ 2 (frameVolume e) :=
    twistedSmul hθ hθG
  have hp := h.isProductMap_twistedProduct hf he hD
  have h1 : ∀ v ∈ s, ∀ k, C (m (h.twistedProduct hf he hD v (halfLineToLp k))) = 0 :=
      fun v hv k => by
    set k' : halfLineTests := ⟨fun t => (1 - stepCutoff T t) * k.1 t,
      (contDiff_const.sub (contDiff_stepCutoff T)).mul k.2.1, k.2.2.1.mul_left,
      (tsupport_mul_subset_right (f := fun t => 1 - stepCutoff T t)).trans k.2.2.2⟩
    have h1 : m (h.twistedProduct hf he hD v (halfLineToLp k)) =
        h.twistedProduct hf he hD v (halfLineToLp k') :=
      Subtype.ext (h.lpSmul_endProduct hf he hD hθ (ψ := fun t => 1 - stepCutoff T t) (by
        filter_upwards [coeFn_halfLineToLp k, coeFn_halfLineToLp k'] with t h1 h2
        rw [h1, h2]) v.1)
    rw [h1]
    exact hC v hv k' fun t ht => by
      show (1 - stepCutoff T t) * k.1 t = 0
      rw [stepCutoff_eq_one ht, sub_self, zero_mul]
  have h2 : ∀ v g, C (m (h.twistedProduct hf he hD v g)) = 0 := fun v g => by
    refine hs.induction (P := fun v => C (m (h.twistedProduct hf he hD v g)) = 0) (fun v hv => ?_)
      (isClosed_eq ((C ∘L m).continuous.comp (hp.continuous_left g)) continuous_const) v
    exact denseRange_halfLineToLp.induction_on
      (p := fun g => C (m (h.twistedProduct hf he hD v g)) = 0) g
      (isClosed_eq ((C ∘L m).continuous.comp (hp.continuous_right v)) continuous_const) (h1 v hv)
  have h3 : m u = u := twistedSmul_eq_self hθ hθG hu
  have h4 := h.inner_eq_zero_of_twistedProduct hf he hD ht ht' hr
    (z := ContinuousLinearMap.adjoint (C ∘L m) (C u)) (w := u) (fun v g => by
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact (congrArg (⟪·, C u⟫) (h2 v g)).trans (inner_zero_left _))
    (hu.mono fun x hx h0 => hx (by linarith))
  rw [ContinuousLinearMap.adjoint_inner_right] at h4
  exact (inner_self_eq_zero (𝕜 := ℝ)).1 ((congrArg (fun w => ⟪C w, C u⟫) h3.symm).trans h4)

variable [T2Space M] [T2Space N] {he : IsLocalFrameOn I E ∞ e univ} {C : ℝ≥0}
  {K : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f)) →L[ℝ]
    ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f))}

/-- **Perturbations on a product end have limits on the slices.**  The connection `A` is near `β` on
the slices far out, and `K` is the derivative at `β` of the term of the slices. -/
theorem IsProductEnd.hasSliceLimit_perturbationTerm (h : IsProductEnd G f e τ R j)
    (ht : IsTwist e q) (ht' : IsTwist f q) (hτ : Continuous τ)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (hP : P.IsEndTerm S τ R j ρ)
    (hρ : ∃ T, ∀ t, T < t → ρ t = 1) (hA : IsConnection I q A) (hβ : IsConnection J q β)
    (hlim : HasFormLimit τ R j A β) (hC : IsEmbedded he q C)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (hK : K ∈ symmOps _)
    (hKS : ∀ L v, IsSmoothJet L v → (K (twistedValue _ _ hf L)).1 =ᵐ[frameVolume f]
      selfDualForm (S.deriv β fun i y => v y i.succ)) :
    h.HasSliceLimit hf he ht ht' (perturbationTerm P hA hC ht hd 0) K := by
  obtain ⟨T₀, hρ⟩ := hρ
  obtain ⟨X, hX, hXβ⟩ := h.exists_isConnection he ht ht' hτ hβ
  have hb := h.isProductMap_twistedProduct hf he (h.isTurnField he ht ht').1
  have hb' := h.isProductMap_twistedProduct hf he (h.isTurnField_value he ht ht').1
  obtain ⟨B₀, hB₀⟩ := exists_isSliceOperator hb hb' hK
  refine ⟨B₀, hB₀, ?_⟩
  rw [← sub_add_sub_cancel _ (perturbationTerm P hX hC ht hd 0)]
  refine (hP.isLocalOver.isSmallFarOut_sub hA hX hC ht hd
    (fun T hT => h.isBoundedCutoff_one_sub_step hτ hT) hτG fun ε hε => ?_).add fun ε hε => ?_
  · obtain ⟨T, hT⟩ := hlim ε hε
    refine ⟨max T 2, fun x hx i => ?_⟩
    rw [hXβ x ((le_max_right _ _).trans hx.le)]
    exact hT x ((le_max_left _ _).trans_lt hx) i
  · set T := max T₀ 2
    have hr := ht.isIsometricAction_twistForm
    have hτN : IsExhaustion f (fun _ : N => (0 : ℝ)) :=
      ⟨contMDiff_const, fun r => (isClosed_le continuous_const continuous_const).isCompact,
        ⟨0, fun y i => by rw [frameDeriv_fun_const, abs_zero]⟩⟩
    have hs : DenseRange (twistedValue (twistForm q) imaginaryForms hf ∘
        smoothJet (twistForm q) imaginaryForms hf) :=
      (denseRange_of_compactResolvent (compactResolvent_sliceOperator ht' hf)).comp
        (denseRange_smoothJet ht' hr.isTwistedProjection hτN) (twistedValue _ _ hf).continuous
    have hXβ' : ∀ t, T < t → sliceForm R j X t = β := fun t ht => by
      have ht2 : 2 < t := (le_max_right _ _).trans_lt ht
      funext i y
      show ∑ k, R y i.succ k • X k (j (t, y)) = _
      have h1 : ∀ k, X k (j (t, y)) = ∑ l : Fin 3, R y l.succ k • β l y := fun k => by
        rw [hXβ _ (by rw [h.height (t, y) (by linarith)]; exact ht2.le),
          j.left_inv (h.mem_source (by linarith))]
      simp only [h1, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, sum_row_mul_row (h.turn_mem _), Fin.succ_inj, ite_smul,
        one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    refine ⟨T + 1, fun u hu => ?_⟩
    rw [h.apply_eq_zero_of_products hf he ht ht' hr (h.isTurnField he ht ht').1 hτ hτG
      (T := T) (by positivity) hs ?_ hu, norm_zero]
    · positivity
    rintro _ ⟨a, rfl⟩ k hk
    have ha := isSmoothJet_smoothJet a
    obtain ⟨L, hL⟩ := h.exists_isSmoothJet_endFunction he ht hr (h.isTurnField he ht ht').1 k
      ha.contMDiff ha.isCarried
    have h1 : twistedValue (twistForm q) imaginaryForms he L = h.formProduct hf he ht ht'
        (twistedValue (twistForm q) imaginaryForms hf (smoothJet _ _ hf a)) (halfLineToLp k) :=
      Subtype.ext (Lp.ext (hL.coeFn_twistedValue.trans
        (h.coeFn_formProduct hf he ht ht' ha.coeFn_twistedValue k).symm))
    have h2 : B₀ (h.formProduct hf he ht ht' (twistedValue (twistForm q) imaginaryForms hf
        (smoothJet _ _ hf a)) (halfLineToLp k)) = h.valueProduct hf he ht ht' (K (twistedValue
          (twistForm q) imaginaryForms hf (smoothJet _ _ hf a))) (halfLineToLp k) :=
      hB₀.apply_eq hb hb' _ _
    refine sub_eq_zero.2 (Eq.trans ?_ h2.symm)
    refine (congrArg (perturbationTerm P hX hC ht hd 0) h1.symm).trans
      (Subtype.ext (Lp.ext ((coeFn_perturbationTerm_zero P hX hC ht hd hL).trans ?_)))
    rw [selfDualForm_deriv_endFunction hP h he ht ht' (fun t ht => hρ t
      ((le_max_left _ _).trans_lt ht)) hX hXβ' (fun i => ⟨(PiLp.proj (𝕜 := ℝ) 2
        (fun _ : Fin 4 => ℍ[ℝ]) i.succ).contDiff.comp_contMDiff ha.contMDiff,
          fun y => ha.isCarried.mem y i.succ, fun g y => congrArg (fun a : FormSpace => a i.succ)
            (ha.isCarried.smul g y)⟩) hk hL.isConnection]
    exact (h.coeFn_valueProduct hf he ht ht' (hKS _ _ ha) k).symm

end End

end FurtherProofs.PropertyP
