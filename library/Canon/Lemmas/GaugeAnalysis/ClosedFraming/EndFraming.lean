/-
The operator of a non-degenerate irreducible critical point has a framing.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.OrientationDecay
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ComplexEnd
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ConstantEnd
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.OrderZero
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.Orientation
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SectionTransfer
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.Shift

/-!
# Framings of the operators of critical points

Over the completion of the smooth pairs the operator of a critical point is the equation of the
extended Hessian with a term of order zero that is constant at both ends.  At `+∞` its end is the
Hessian, which is injective at a non-degenerate irreducible point, and at `-∞` it is complex
linear with a gap of weights beside zero.  So it is Fredholm on the sections of the orientations
and has a framing, and orientation data exist.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.deformedTerm`: the term of order zero.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_isFraming_endOperator`: the framing.
* `FarTopology.InstantonClosed.Cylinder.nonempty_orientationData_of_nondegenerate`: orientation
  data.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SingularInstanton (Border)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

section Abstract

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {i A : S →ₗ[ℝ] H} {B : ℝ → H →L[ℝ] H}
  {Bp Bm : H →L[ℝ] H} {μ γ : ℝ}

/-- With ends of a gap around zero late and one around `γ` early, the weight `γ` early gives a
kernel of finite dimension and a range with complements of finite dimension. -/
theorem fredholm_orientation (hp : IsEndGap i A Bp μ)
    (hm : IsEndGap i A (Bm - γ • ContinuousLinearMap.id ℝ H) γ) (hB : Continuous B)
    (hBtp : Tendsto B atTop (𝓝 Bp)) (hBtm : Tendsto B atBot (𝓝 Bm)) :
    FiniteDimensional ℝ (weightedKernel i A B (weightExponent γ 0)) ∧
      ∀ T₀ : Submodule ℝ (ℝ → H), T₀ ≤ weightedBounded (weightExponent γ 0) →
        ∃ (n : ℕ) (z : Fin n → ℝ → H), (∀ j, z j ∈ T₀) ∧ ∀ f ∈ T₀, ∃! c : Fin n → ℝ,
          f - ∑ j, c j • z j ∈ weightedRange i A B (weightExponent γ 0) := by
  obtain ⟨Gp, hGp⟩ := hp.exists_end 0 (by simpa using hp.pos)
  obtain ⟨Gm, hGm⟩ := hm.exists_end 0 (by simpa using hm.pos)
  rw [zero_smul, add_zero] at hGp hGm
  have hGp' : IsEndOperator i A (Bp - (0 : ℝ) • ContinuousLinearMap.id ℝ H) Gp := by
    rwa [zero_smul, sub_zero]
  have hφ : ∀ t, HasDerivAt (weightExponent γ 0) (deriv (weightExponent γ 0) t) t := fun t =>
    ((contDiff_weightExponent γ 0).differentiable (by simp) t).hasDerivAt
  have hd : Continuous (deriv (weightExponent γ 0)) :=
    (contDiff_weightExponent γ 0).continuous_deriv (by simp)
  exact ⟨finiteDimensional_weightedKernel hφ hd (tendsto_deriv_weightExponent_atTop γ 0)
      (tendsto_deriv_weightExponent_atBot γ 0) hB hBtp hBtm hGp' hGm,
    fun T₀ hT₀ => exists_weightedComplement hφ hd (tendsto_deriv_weightExponent_atTop γ 0)
      (tendsto_deriv_weightExponent_atBot γ 0) hB hBtp hBtm hGp' hGm hT₀⟩

omit [CompleteSpace H] in
/-- With constant ends a solution with the weight `γ` early and none late has the weights of the
orientation sections when its right hand side has them. -/
theorem exists_decay_of_constant_ends (hp : IsEndGap i A Bp μ)
    (hm : IsEndGap i A (Bm - γ • ContinuousLinearMap.id ℝ H) γ) (B : ℝ →ᵇ (H →L[ℝ] H))
    (hBp : ∀ t, 0 ≤ t → B t = Bp) (hBm : ∀ t, t ≤ -1 → B t = Bm) {f x : ℝ → H}
    (hw : IsWeak i A B f x) (hx : x ∈ weightedBounded (weightExponent γ 0)) {r : ℝ} (hr : 0 < r)
    (hf : ∀ η, 0 < η → f ∈ weightedBounded (weightExponent η r)) :
    ∃ r' > 0, ∀ η, 0 < η → x ∈ weightedBounded (weightExponent η r') := by
  have hp' : IsEndGap i A (Bp - (0 : ℝ) • ContinuousLinearMap.id ℝ H) μ := by
    rwa [zero_smul, sub_zero]
  refine exists_orientation_decay (K := (‖B‖ + ‖Bm‖) * Real.exp 1) one_pos B.continuous hw
    (fun t ht => ?_) (fun t ht => ?_) hp' hm ⟨hp.pos.le, by linarith [hp.pos]⟩ (d := γ)
    ⟨hm.pos, by linarith [hm.pos]⟩ (by simpa using hp.pos) hx hr hf
  · rw [hBp t ht, sub_self, ContinuousLinearMap.opNorm_zero]
    positivity
  · rcases le_or_gt t (-1) with h | h
    · rw [hBm t h, sub_self, ContinuousLinearMap.opNorm_zero]
      positivity
    · refine ((norm_sub_le _ _).trans (add_le_add (B.norm_coe_le_norm t) le_rfl)).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by linarith))

end Abstract

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)
  (π : P.Element)

/-- The term of order zero of the deformed operator at the connection `A`, against the extended
Hessian at `A₀`. -/
def deformedTerm {A₀ A : Form M} (hA₀ : IsConnection A₀) (hA : IsConnection A) (s : ℝ) :
    End ℝ (PairFields e) :=
  extendedHessianEnd hA₀ - hessianEnd P π hA +
    s • (hessianEnd P π hA - complexPart (pairIEnd e) (hessianEnd P π hA)) + s • pairIEnd e

/-- The operators along a path of connections on the fields. -/
theorem pathOperator_eq_deformedTerm {A₀ : Form M} (hA₀ : IsConnection A₀) {A : ℝ → Form M}
    (hA : ∀ t, IsConnection (A t)) (s : ℝ → ℝ) (u : smoothPaths M) (t : ℝ) :
    pathOperator (fun r => hessian P π (A r)) s (u : PairPath M) t =
      timeDeriv (u : PairPath M) t +
        toPair (deformedTerm P π hA₀ (hA t) (s t) (smoothField e u t) -
          extendedHessianEnd hA₀ (smoothField e u t)) := by
  rw [pathOperator, ← toPair_smoothField (e := e) u t, deformedOperator_toPair P π (hA t)]
  simp only [deformedTerm, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  congr 2
  abel

/-- The complex structure has order zero. -/
theorem isJetBounded_pairIEnd : IsJetBounded (pairIEnd e) :=
  ⟨⟨1, fun u => by rw [norm_pairIEnd, one_mul]⟩,
    fun n _ => ⟨1, fun u => by rw [one_mul]; exact jetNorm_pairIEnd_le n u⟩⟩

variable [T2Space M]

/-- The Hessian less its complex linear part has order zero. -/
theorem isJetBounded_hessianEnd_sub_complexPart {A : Form M} (hA : IsConnection A) :
    IsJetBounded (hessianEnd P π hA - complexPart (pairIEnd e) (hessianEnd P π hA)) := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) hA
  obtain ⟨Z, hZ, hZD⟩ := exists_complexPart_eq_systemApply (e := e) hA
  have hG := isJetBounded_gradientDerivEnd P π hA
  have hJ := isJetBounded_pairIEnd (e := e)
  rw [hessianEnd, complexPart_add, add_sub_add_comm]
  refine (isJetBounded_of_pointwise (hY.sub hZ) fun u x => ?_).add
    (hG.sub ((hG.sub (hJ.comp (hG.comp hJ))).smul (1 / 2)))
  rw [LinearMap.sub_apply, FrameFields.coe_sub, Pi.sub_apply, hD, hZD]
  simp [systemApply]

variable {A₀ : Form M} (hA₀ : IsConnection A₀)

/-- A combination of operators of order zero with bounded smooth coefficients is a path of order
zero. -/
theorem exists_isZeroOrderPath_sum {κ : Type*} [Fintype κ] {K : κ → End ℝ (PairFields e)}
    (hK : ∀ k, IsJetBounded (K k)) {c : κ → ℝ → ℝ} (hc : ∀ k j, IsBddSmooth j (c k)) :
    ∃ B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsZeroOrderPath hA₀ (fun t => ∑ k, c k t • K k) B := by
  obtain ⟨Bs, hBs, hB, -⟩ := exists_lifts_sum hA₀ hK hc
  choose C hC using fun k => (hc k 0).exists_bound
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun t => ∑ k, c k t • (hK k).extension)
    (continuous_finsetSum _ fun k _ => ((hc k 0).continuous).smul continuous_const)
    (∑ k, C k * ‖(hK k).extension‖) fun t => (norm_sum_le _ _).trans (Finset.sum_le_sum
      fun k _ => (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right (hC k t) (norm_nonneg _))),
    fun t u => ?_, Bs, hBs, hB⟩
  simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, _root_.sum_apply, smul_apply,
    IsJetBounded.extension_coe, ← Completion.coe_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  exact (map_sum toCompletion _ _).symm

variable {K : ℝ → End ℝ (PairFields e)}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {μ γ : ℝ}
  {D : PairPath M → PairPath M}

/-- **Framings on the sections of the orientations.**  An operator `d/dt - T + K(t)`, `T` the
extended Hessian and `K` of order zero and constant at both ends, has a framing on the sections of
the orientations if its end at `+∞` has a gap around zero and its end at `-∞` one beside zero. -/
theorem exists_isFraming_orientation [ConnectedSpace M] (hK : IsZeroOrderPath hA₀ K B)
    (hD : ∀ (u : smoothPaths M) t, D u t = timeDeriv (u : PairPath M) t +
      toPair (K t (smoothField e u t) - extendedHessianEnd hA₀ (smoothField e u t)))
    (hlin : IsLinearMap ℝ fun u : orientationSubmodule e => D u)
    (hBp : ∀ t, 0 ≤ t → B t = Bp) (hBm : ∀ t, t ≤ -1 → B t = Bm)
    (hp : IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA₀)) Bp μ)
    (hm : IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA₀))
      (Bm - γ • ContinuousLinearMap.id ℝ (Completion (PairFields e))) γ) :
    ∃ b : Border (PairPath M) (PairPath M), b.IsFraming D (orientationSections e)
      (orientationSections e) (evalForms M) := by
  have hγ : 0 < γ := hm.pos
  obtain ⟨hker, hcok⟩ := fredholm_orientation hp hm B.continuous
    (tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun t ht => (hBp t ht).symm))
    (tendsto_const_nhds.congr' ((eventually_le_atBot (-1)).mono fun t ht => (hBm t ht).symm))
  have hU : ∀ u, u ∈ orientationSubmodule e ↔ ∃ i : Ioi (0 : ℝ), ∀ j : Ioi (0 : ℝ),
      IsBddPairPath e fun t => Real.exp (weightExponent j.1 i.1 t) • u t := fun u => by
    rw [← SetLike.mem_coe, coe_orientationSubmodule, mem_orientationSections_iff]
    exact ⟨fun ⟨r, hr, h⟩ => ⟨⟨r, hr⟩, fun j => h _ j.2⟩,
      fun ⟨i, h⟩ => ⟨_, i.2, fun η hη => h ⟨η, hη⟩⟩⟩
  have hdecay : ∀ (i : Ioi (0 : ℝ)) (f x : ℝ → Completion (PairFields e)),
      (∀ j : Ioi (0 : ℝ), f ∈ weightedBounded (weightExponent j.1 i.1)) →
      x ∈ weightedBounded (weightExponent γ 0) →
      IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA₀)) B f x →
      ∃ i' : Ioi (0 : ℝ), ∀ j : Ioi (0 : ℝ), x ∈ weightedBounded (weightExponent j.1 i'.1) ∧
        ∃ k : Ioi (0 : ℝ), k.1 ≤ j.1 ∧ i'.1 ≤ i.1 := fun i f x hf hx hw => by
    obtain ⟨r, hr, hxr⟩ :=
      exists_decay_of_constant_ends hp hm B hBp hBm hw hx i.2 fun η hη => hf ⟨η, hη⟩
    refine ⟨⟨min r i.1, lt_min hr i.2⟩, fun j => ⟨?_, j, le_rfl, min_le_right _ _⟩⟩
    obtain ⟨hxc, hxm, C, hC⟩ := mem_weightedBounded_weightExponent_iff.1 (hxr _ j.2)
    refine mem_weightedBounded_weightExponent_iff.2 ⟨hxc, hxm, |C|, fun t ht => (hC t ht).trans ?_⟩
    exact mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 (by nlinarith [min_le_left r i.1]))
      (Real.exp_pos _).le (abs_nonneg C)
  have h := IsZeroOrderPath.exists_isFraming hA₀ hD (U₀ := orientationSubmodule e)
    (a := γ) (b := 0)
    (lo := fun _ j => (j : Ioi (0 : ℝ)).1) (hi := fun i _ => (i : Ioi (0 : ℝ)).1) hU hK hlin
    (fun i => ⟨⟨γ, hγ⟩, le_rfl, i.2.le⟩) hker hcok
    hdecay (fun q hq => isLinearMap_evalForms _ hq) fun u _ hq => eq_zero_of_evalForms hq
  rwa [coe_orientationSubmodule] at h

variable {P π}

/-- **The operator of a critical point has a framing** on the sections of the orientations where
the point is non-degenerate and irreducible. -/
theorem exists_isFraming_endOperator [ConnectedSpace M] {α : Form M} (hα : α ∈ criticalSet P π)
    (hirr : IsIrreducible e α) (hnd : IsNondegenerate P π α) :
    ∃ b : Border (PairPath M) (PairPath M), b.IsFraming (endOperator P π α)
      (orientationSections e) (orientationSections e) (evalForms M) := by
  obtain ⟨hA, -⟩ := hα
  set s : ℝ → ℝ := fun t => Real.smoothTransition (-t)
  have hs0 : ∀ t, 0 ≤ t → s t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 ht)
  have hs1 : ∀ t, t ≤ -1 → s t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (le_neg.1 ht)
  have hs : ∀ j, IsBddSmooth j s := isBddSmooth_of_eventually_const (p := 1) (q := 0)
    (Real.smoothTransition.contDiff.comp contDiff_neg) (fun t ht => hs1 t ht.le)
    fun t ht => hs0 t (zero_le_one.trans ht.le)
  set J := pairIEnd e
  set L := hessianEnd P π hA
  set K : Fin 3 → End ℝ (PairFields e) := ![gradientDerivEnd P π hA, L - complexPart J L, J]
  have hK : ∀ k, IsJetBounded (K k) := fun k => by
    fin_cases k
    exacts [isJetBounded_gradientDerivEnd P π hA, isJetBounded_hessianEnd_sub_complexPart P π hA,
      isJetBounded_pairIEnd]
  set c : Fin 3 → ℝ → ℝ := ![fun _ => -1, s, s]
  have hc : ∀ k j, IsBddSmooth j (c k) := fun k j => by
    fin_cases k
    exacts [isBddSmooth_of_eventually_const contDiff_const (fun _ _ => rfl) (fun _ _ => rfl) j,
      hs j, hs j]
  obtain ⟨B, hBK⟩ := exists_isZeroOrderPath_sum hA hK hc
  have hterm : ∀ t, ∑ k, c k t • K k = deformedTerm P π hA hA (s t) := fun t => by
    simp only [Fin.sum_univ_three, deformedTerm, c, K, L, J, hessianEnd]
    simp
  have hDeq : ∀ (u : smoothPaths M) t, endOperator P π α (u : PairPath M) t =
      timeDeriv (u : PairPath M) t +
        toPair ((∑ k, c k t • K k) (smoothField e u t) -
          extendedHessianEnd hA (smoothField e u t)) := fun u t => by
    rw [hterm]
    exact pathOperator_eq_deformedTerm P π hA (fun _ => hA) s u t
  -- the two ends
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun u hu => by
    refine toPair_injective ?_
    rw [map_zero]
    refine eq_zero_of_isNondegenerate P π hirr hnd (isSmoothPair_toPair u) ?_
    rw [← toPair_hessianEnd P π hA, hu, map_zero]
  obtain ⟨μ, hμ, hp⟩ := exists_isEndGap_of_injective P π hA hinj
  obtain ⟨Bc, I, -, hBc, hgap⟩ := exists_isEndGap_complexEnd P π hA hA
  obtain ⟨γ, hγ, hle⟩ := exists_gap_eigenvalues
    (solvableOperator_complexPart_hessianEnd P π hA).toRegularOperator
  have hm : IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA))
      (Bc - γ • ContinuousLinearMap.id ℝ (Completion (PairFields e))) γ :=
    hgap γ γ hγ fun ν u h h0 => by
      rw [show -ν - γ = -(ν + γ) by ring, abs_neg]
      exact (hle ν u h h0).2
  have hBp : ∀ t, 0 ≤ t → B t = -(isJetBounded_gradientDerivEnd P π hA).extension := fun t ht =>
    ContinuousLinearMap.coeFn_injective (eq_of_forall_coe (by fun_prop) (by fun_prop) fun u => by
      simp [hBK.apply_coe, Fin.sum_univ_three, c, K, hs0 t ht, Completion.coe_neg])
  have hBm : ∀ t, t ≤ -1 → B t = Bc := fun t ht =>
    ContinuousLinearMap.coeFn_injective (eq_of_forall_coe (by fun_prop) (by fun_prop) fun u => by
      rw [hBK.apply_coe, hBc]
      simp only [hterm, deformedTerm, hs1 t ht, one_smul, LinearMap.add_apply, LinearMap.sub_apply]
      congr 1
      abel)
  have h := exists_isFraming_orientation hA hBK hDeq
    (isLinearMap_pathOperator (fun _ => hA) s orientationSubmodule_le_smoothPaths) hBp hBm hp hm
  exact h

/-- **Orientation data exist** where every irreducible critical point is non-degenerate. -/
theorem nonempty_orientationData_of_nondegenerate [ConnectedSpace M]
    (hnd : ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A) :
    Nonempty (OrientationData P π) :=
  nonempty_orientationData hnd fun _ hα hirr h => exists_isFraming_endOperator hα hirr h

end FarTopology.InstantonClosed.Cylinder

end
