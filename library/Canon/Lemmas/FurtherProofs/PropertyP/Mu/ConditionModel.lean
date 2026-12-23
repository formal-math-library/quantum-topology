/-
Uniform estimates for the conditions of insertions near a regular solution.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.LocalConditions

/-!
# The conditions of insertions near a regular solution

At a regular solution with insertions the linearised problem has a unique solution for given values
of the linearised conditions.  The values of the conditions at two nearby solutions in the slice,
which need to solve the equation on the regions of the insertions only, differ by almost `y`, if the
solutions and the points differ by almost the solution of the linearised problem for `y`.  The same
holds for the derivatives of the conditions.

## Main definition

* `FurtherProofs.PropertyP.IsConditionModel he A C ψ z ε δ`: the estimates with error `ε` at the
  distance `δ`.

## Main results

* `FurtherProofs.PropertyP.IsInsertionLinearization.exists_isConditionModel`: the estimates.
* `FurtherProofs.PropertyP.IsInsertionLinearization.exists_local`: linearised conditions which
  only see the regions.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

private theorem tendsto_hyperfilter :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (hyperfilter ℕ) (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop

private theorem exists_tendsto_inv_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [ProperSpace X] {r : ℕ → ℝ} {y : ℕ → X} (hr : ∀ n, 0 < r n) (hy : ∀ n, ‖y n‖ ≤ r n) :
    ∃ y₀, Tendsto (fun n => (r n)⁻¹ • y n) (hyperfilter ℕ) (𝓝 y₀) := by
  obtain ⟨y₀, -, hy₀⟩ := (isCompact_closedBall (0 : X) 1).ultrafilter_le_nhds
    ((hyperfilter ℕ).map fun n => (r n)⁻¹ • y n) (by
      refine tendsto_principal.2 (.of_forall fun n => ?_)
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hr n).le]
      exact (inv_mul_le_one₀ (hr n)).2 (hy n))
  exact ⟨y₀, hy₀⟩

private theorem tendsto_inv_smul_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {𝓕 : Filter ℕ} {r d : ℕ → ℝ} {f : ℕ → X} (hr : ∀ n, 0 < r n) (hd : Tendsto d 𝓕 (𝓝 0))
    (hf : ∀ n, ‖f n‖ ≤ d n * r n) : Tendsto (fun n => (r n)⁻¹ • f n) 𝓕 (𝓝 0) := by
  refine squeeze_zero_norm (fun n => ?_) hd
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (hr n).le, inv_mul_le_iff₀ (hr n), mul_comm]
  exact hf n

/-- An operator on a subspace of finite dimension which vanishes where `ρ` does factors through
`ρ`. -/
theorem exists_comp_eq_of_forall_eq_zero {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (N : Submodule ℝ E) [FiniteDimensional ℝ N] (ρ : E →L[ℝ] F) (l : E →L[ℝ] V)
    (h : ∀ x ∈ N, ρ x = 0 → l x = 0) : ∃ Λ : F →L[ℝ] V, ∀ x ∈ N, Λ (ρ x) = l x := by
  set f : N →ₗ[ℝ] F := ρ.toLinearMap ∘ₗ N.subtype
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional (𝕜 := ℝ) f.range
  refine ⟨(l.toLinearMap ∘ₗ N.subtype ∘ₗ s).toContinuousLinearMap ∘L π, fun x hx => ?_⟩
  have h1 : π (ρ x) = f.rangeRestrict ⟨x, hx⟩ := hπ (f.rangeRestrict ⟨x, hx⟩)
  have h2 : f (s (f.rangeRestrict ⟨x, hx⟩)) = f ⟨x, hx⟩ :=
    congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict ⟨x, hx⟩))
  have h3 := h (s (f.rangeRestrict ⟨x, hx⟩) - ⟨x, hx⟩ : N) (Subtype.prop _) (by
    have h4 := sub_eq_zero.2 h2
    rwa [← map_sub] at h4)
  rw [ContinuousLinearMap.comp_apply, h1]
  rw [Submodule.coe_sub, map_sub, sub_eq_zero] at h3
  exact h3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {P : Perturbation (I := I) e q} {A : Fin 4 → M → ℍ[ℝ]}
  {ι κ Φ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  {C : Insertions e G ι κ Φ} {x : ι → M}
  {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
  {l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ}

variable (he) in
/-- The twisted forms of class `L²_1` which vanish on the set `O` with their derivatives. -/
def vanishingJets (O : Set M) : Submodule ℝ (TwistedJets (twistForm q) imaginaryForms he) where
  carrier := {J | ∀ᵐ p ∂frameVolume e, p ∈ O → J.1.1 p = 0}
  add_mem' {J K} hJ hK := by
    filter_upwards [hJ, hK, Lp.coeFn_add J.1.1 K.1.1] with p h1 h2 h3 hp
    exact h3.trans (by rw [Pi.add_apply, h1 hp, h2 hp, add_zero])
  zero_mem' := (Lp.coeFn_zero (FormSpace × (Fin 4 → FormSpace)) 2 (frameVolume e)).mono
    fun _ hp _ => hp
  smul_mem' t J hJ := by
    filter_upwards [hJ, Lp.coeFn_smul t J.1.1] with p h1 h2 hp
    exact h2.trans (by rw [Pi.smul_apply, h1 hp, smul_zero])

/-- **Linearised conditions which only see the regions.** -/
theorem IsInsertionLinearization.exists_local (h : IsInsertionLinearization P C A x D l)
    (hO : ∀ i, IsOpen (C.region i)) [FiniteDimensional ℝ D.ker] :
    ∃ l', IsInsertionLinearization P C A x D l' ∧ (∀ J, D J = 0 → l' J = l J) ∧
      ∀ J ∈ vanishingJets he (⋃ i, C.region i), l' J = 0 := by
  have hOm : MeasurableSet (⋃ i, C.region i) := (isOpen_iUnion hO).measurableSet
  set ρ : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      Lp (FormSpace × (Fin 4 → FormSpace)) 2 ((frameVolume e).restrict (⋃ i, C.region i)) :=
    LpToLpRestrictCLM M _ ℝ (frameVolume e) 2 (⋃ i, C.region i) ∘L
      (frameSobolevJets FormSpace he).subtypeL ∘L
        (twistedJets (twistForm q) imaginaryForms he).subtypeL
  have hρ : ∀ J, ρ J = 0 ↔ J ∈ vanishingJets he (⋃ i, C.region i) := fun J => by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    refine Iff.trans ?_ (ae_restrict_iff' hOm)
    exact ⟨(LpToLpRestrictCLM_coeFn ℝ _ J.1.1).symm.trans,
      (LpToLpRestrictCLM_coeFn ℝ _ J.1.1).trans⟩
  obtain ⟨Λ, hΛ⟩ := exists_comp_eq_of_forall_eq_zero D.ker ρ l fun J hJ hJ0 => by
    have h1 := (ae_restrict_iff' hOm).2 ((hρ J).1 hJ0)
    rw [h.eq_derivForm (w := 0) hJ fun i => ⟨continuousOn_const, by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (subset_iUnion C.region i) h1] with z hz
      rw [hz]
      rfl⟩]
    have h2 := C.derivForm_smul (q := q) A (components 0) x 0
    simp only [zero_smul] at h2
    exact h2
  refine ⟨Λ ∘L ρ, ⟨h.isLinearization, fun {J w} hJ hw => ?_⟩, hΛ, fun J hJ => ?_⟩
  · exact (hΛ J hJ).trans (h.eq_derivForm hJ hw)
  · rw [ContinuousLinearMap.comp_apply, (hρ J).2 hJ, map_zero]

variable (he A C) in
/-- Let the points `ψ v` depend on the coordinates `v`, and let `z` give for values of the
conditions a jet and coordinates.  If two solutions and the coordinates of points at the distance
`δ` differ by almost `z y`, then the values of the conditions differ by almost `y`.  If an element
of the kernel of the linearised equation at such a solution is almost `z y`, then the derivative of
the conditions on it is almost `y`. -/
structure IsConditionModel (ψ : (ι → ℍ[ℝ]) → ι → M) (z : (ι → ℍ[ℝ] × Φ) →L[ℝ]
    TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ])) (ε δ : ℝ) : Prop where
  norm_value_sub_le {J J' F : TwistedJets (twistForm q) imaginaryForms he} {w w' : M → FormSpace}
    {v v' : ι → ℍ[ℝ]} {y : ι → ℍ[ℝ] × Φ} {r : ℝ} : IsSmoothJet J w → IsSmoothJet J' w' →
    IsLocalSolution he A (⋃ i, C.region i) w → IsLocalSolution he A (⋃ i, C.region i) w' →
    ‖J‖ ≤ δ → ‖J'‖ ≤ δ → ‖v‖ ≤ δ → ‖v'‖ ≤ δ → 0 < r → ‖y‖ ≤ r → ‖F‖ ≤ δ * r →
    J - J' - (z y).1 - F ∈ vanishingJets he (⋃ i, C.region i) →
    ‖v - v' - (z y).2‖ ≤ δ * r →
    ‖C.value q (A + components w) (ψ v) - C.value q (A + components w') (ψ v') - y‖ ≤ ε * r
  norm_deriv_sub_le {J K F : TwistedJets (twistForm q) imaginaryForms he} {w u : M → FormSpace}
    {v ξ : ι → ℍ[ℝ]} {y : ι → ℍ[ℝ] × Φ} {r : ℝ} : IsSmoothJet J w →
    IsLocalSolution he A (⋃ i, C.region i) w →
    IsKernelValue he (A + components w) (⋃ i, C.region i) K u →
    ‖J‖ ≤ δ → ‖v‖ ≤ δ → 0 < r → ‖y‖ ≤ r → ‖F‖ ≤ δ * r →
    K - (z y).1 - F ∈ vanishingJets he (⋃ i, C.region i) →
    ‖ξ - (z y).2‖ ≤ δ * r →
    ‖C.derivForm q (A + components w) (components u) (ψ v) +
      C.derivPoints q (A + components w) (ψ v) ξ - y‖ ≤ ε * r

/-- The estimates hold at smaller distances. -/
theorem IsConditionModel.mono {ψ : (ι → ℍ[ℝ]) → ι → M} {z : (ι → ℍ[ℝ] × Φ) →L[ℝ]
    TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ])} {ε δ δ' : ℝ}
    (h : IsConditionModel he A C ψ z ε δ) (hδ : δ' ≤ δ) : IsConditionModel he A C ψ z ε δ' where
  norm_value_sub_le hw hw' h0 h0' h1 h2 h3 h4 hr hy h5 h6 h7 :=
    h.norm_value_sub_le hw hw' h0 h0' (h1.trans hδ) (h2.trans hδ) (h3.trans hδ) (h4.trans hδ) hr hy
      (h5.trans (by gcongr)) h6 (h7.trans (by gcongr))
  norm_deriv_sub_le hw h0 hu h1 h2 hr hy h5 h6 h7 :=
    h.norm_deriv_sub_le hw h0 hu (h1.trans hδ) (h2.trans hδ) hr hy (h5.trans (by gcongr)) h6
      (h7.trans (by gcongr))

/-- The difference of a form and the value of a jet on a set. -/
private theorem eLpNorm_sub_le {O : Set M} (hO : MeasurableSet O)
    {N Z K X : TwistedJets (twistForm q) imaginaryForms he} {u : M → FormSpace} {t : ℝ}
    (hN : N = Z - K - t • X) (hZ : ∀ᵐ p ∂frameVolume e, p ∈ O → (Z.1.1 p).1 = u p)
    (hX : X ∈ vanishingJets he O) :
    eLpNorm (fun p => u p - (K.1.1 p).1) 2 ((frameVolume e).restrict O) ≤ ‖N‖ₑ := by
  have h1 : ∀ᵐ p ∂frameVolume e, p ∈ O → u p - (K.1.1 p).1 = (N.1.1 p).1 := by
    filter_upwards [hZ, hX, Lp.coeFn_sub (Z - K).1.1 (t • X).1.1, Lp.coeFn_sub Z.1.1 K.1.1,
      Lp.coeFn_smul t X.1.1] with p h1 h2 h3 h4 h5 hp
    have h6 : N.1.1 p = Z.1.1 p - K.1.1 p := by
      rw [hN]
      refine h3.trans ?_
      refine (congrArg₂ (· - ·) h4 h5).trans ?_
      rw [Pi.smul_apply, h2 hp, smul_zero, sub_zero]
      rfl
    rw [h6, ← h1 hp]
    rfl
  rw [eLpNorm_congr_ae ((ae_restrict_iff' hO).2 h1)]
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
  exact (eLpNorm_mono fun p => norm_fst_le (N.1.1 p)).trans_eq (Lp.enorm_def N.1.1).symm

private theorem tendsto_eLpNorm_four {K₀ : ℝ≥0} (hK₀ : IsEmbedded he q K₀)
    {J : ℕ → TwistedJets (twistForm q) imaginaryForms he} {w : ℕ → M → FormSpace}
    (hJ : ∀ n, IsSmoothJet (J n) (w n)) (hJn : ∀ n : ℕ, ‖J n‖ ≤ 1 / ((n : ℝ) + 1)) {O : Set M} :
    Tendsto (fun n => eLpNorm (w n) 4 ((frameVolume e).restrict O)) (hyperfilter ℕ) (𝓝 0) := by
  have h1 : Tendsto (fun n => K₀ * ‖J n‖ₑ) (hyperfilter ℕ) (𝓝 0) := by
    have h2 := (continuous_enorm.tendsto _).comp (squeeze_zero_norm hJn tendsto_hyperfilter)
    rw [enorm_zero] at h2
    simpa using ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.coe_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ((hJ n).eLpNorm_le hK₀)

variable [SigmaCompactSpace M] [T2Space M] [Fintype G] {K₀ : ℝ≥0} [FiniteDimensional ℂ Φ]
  {T : (TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ])) ≃L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) × (ι → ℍ[ℝ] × Φ)}

/-- The estimate for the values. -/
private theorem IsInsertionLinearization.exists_norm_value_sub_le
    (h : IsInsertionLinearization P C A x D l) (hC : C.IsAdmissible P)
    (hrun : ∀ i k, ∀ y ∈ (C.path i k).source, ∀ s, (C.path i k).point (s, y) ∈ C.region i)
    (ht : IsTwist e q) (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    (hK₀ : IsEmbedded he q K₀) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    {z : (ι → ℍ[ℝ] × Φ) →L[ℝ] TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ])}
    (hz : ∀ y, border D l (C.derivPoints q A x) (z y) = (0, y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (J J' F : TwistedJets (twistForm q) imaginaryForms he) (w w' : M → FormSpace)
    (v v' : ι → ℍ[ℝ]) (y : ι → ℍ[ℝ] × Φ) (r : ℝ), IsSmoothJet J w → IsSmoothJet J' w' →
    IsLocalSolution he A (⋃ i, C.region i) w → IsLocalSolution he A (⋃ i, C.region i) w' →
    ‖J‖ ≤ δ → ‖J'‖ ≤ δ → ‖v‖ ≤ δ → ‖v'‖ ≤ δ → 0 < r → ‖y‖ ≤ r → ‖F‖ ≤ δ * r →
    J - J' - (z y).1 - F ∈ vanishingJets he (⋃ i, C.region i) →
    ‖v - v' - (z y).2‖ ≤ δ * r →
    ‖C.value q (A + components w) (fun i => frameShift e (x i) (v i)) -
      C.value q (A + components w') (fun i => frameShift e (x i) (v' i)) - y‖ ≤ ε * r := by
  have := FiniteDimensional.complexToReal Φ
  have : ProperSpace (ι → ℍ[ℝ] × Φ) := FiniteDimensional.proper_real _
  have hO : MeasurableSet (⋃ i, C.region i) := (isOpen_iUnion hC.isOpen_region).measurableSet
  by_contra! hcon
  choose J J' F w w' v v' y r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 using
    fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have hlim := tendsto_hyperfilter
  obtain ⟨y₀, hy⟩ := exists_tendsto_inv_smul h9 h10
  have hzy := (z.continuous.tendsto y₀).comp hy
  have hfin := h.tendsto_smul_value_sub hC hrun ht hA hm hK₀ hd (𝓕 := hyperfilter ℕ) (w := w)
    (w' := w') (v := v) (v' := v') (t := fun n => (r n)⁻¹) (K := (z y₀).1) (ξ := (z y₀).2)
    (congrArg Prod.fst (hz y₀)) (.of_forall h3) (.of_forall h4) (tendsto_eLpNorm_four hK₀ h1 h5)
    (tendsto_eLpNorm_four hK₀ h2 h6)
    (squeeze_zero_norm h7 hlim) (squeeze_zero_norm h8 hlim) ?_ ?_
  · have h15 : l (z y₀).1 + C.derivPoints q A x (z y₀).2 = y₀ := congrArg Prod.snd (hz y₀)
    have h16 := (hfin.sub hy).norm
    rw [h15, sub_self, norm_zero] at h16
    obtain ⟨n, hn⟩ := (h16.eventually (gt_mem_nhds hε)).exists
    rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg (h9 n).le, inv_mul_lt_iff₀ (h9 n),
      mul_comm] at hn
    exact (h14 n).not_gt hn
  · have h15 := (tendsto_inv_smul_zero h9 hlim h11).add (hzy.fst_nhds.sub_const (z y₀).1)
    rw [sub_self, add_zero] at h15
    have h16 := (continuous_enorm.tendsto _).comp h15
    rw [enorm_zero] at h16
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h16 (fun _ => zero_le)
      fun n => eLpNorm_sub_le hO (Z := (r n)⁻¹ • (J n - J' n)) (t := (r n)⁻¹) ?_
        ((((h1 n).sub (h2 n)).smul (r n)⁻¹).ae_eq.mono fun p hp _ => congrArg Prod.fst hp) (h12 n)
    simp only [Function.comp_apply, map_smul, Prod.smul_fst]
    module
  · have h15 := (tendsto_inv_smul_zero h9 hlim h13).add hzy.snd_nhds
    rw [zero_add] at h15
    refine h15.congr fun n => ?_
    rw [Function.comp_apply, map_smul, Prod.smul_snd, ← smul_add, sub_add_cancel]

/-- The estimate for the derivatives. -/
private theorem IsInsertionLinearization.exists_norm_deriv_sub_le
    (h : IsInsertionLinearization P C A x D l) (hC : C.IsAdmissible P)
    (hrun : ∀ i k, ∀ y ∈ (C.path i k).source, ∀ s, (C.path i k).point (s, y) ∈ C.region i)
    (ht : IsTwist e q) (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    (hK₀ : IsEmbedded he q K₀) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    {z : (ι → ℍ[ℝ] × Φ) →L[ℝ] TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ])}
    (hz : ∀ y, border D l (C.derivPoints q A x) (z y) = (0, y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (J K F : TwistedJets (twistForm q) imaginaryForms he) (w u : M → FormSpace)
    (v ξ : ι → ℍ[ℝ]) (y : ι → ℍ[ℝ] × Φ) (r : ℝ), IsSmoothJet J w →
    IsLocalSolution he A (⋃ i, C.region i) w →
    IsKernelValue he (A + components w) (⋃ i, C.region i) K u →
    ‖J‖ ≤ δ → ‖v‖ ≤ δ → 0 < r → ‖y‖ ≤ r → ‖F‖ ≤ δ * r →
    K - (z y).1 - F ∈ vanishingJets he (⋃ i, C.region i) →
    ‖ξ - (z y).2‖ ≤ δ * r →
    ‖C.derivForm q (A + components w) (components u) (fun i => frameShift e (x i) (v i)) +
      C.derivPoints q (A + components w) (fun i => frameShift e (x i) (v i)) ξ - y‖ ≤ ε * r := by
  have := FiniteDimensional.complexToReal Φ
  have : ProperSpace (ι → ℍ[ℝ] × Φ) := FiniteDimensional.proper_real _
  have hO : MeasurableSet (⋃ i, C.region i) := (isOpen_iUnion hC.isOpen_region).measurableSet
  by_contra! hcon
  choose J K F w u v ξ y r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 using
    fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have hlim := tendsto_hyperfilter
  obtain ⟨y₀, hy⟩ := exists_tendsto_inv_smul h6 h7
  have hzy := (z.continuous.tendsto y₀).comp hy
  have hfin := h.tendsto_smul_deriv hC hrun ht hA hm hK₀ hd (𝓕 := hyperfilter ℕ) (w := w)
    (u := u) (v := v) (ξ' := ξ) (t := fun n => (r n)⁻¹) (K := (z y₀).1) (ξ := (z y₀).2) (K' := K)
    (congrArg Prod.fst (hz y₀)) (.of_forall h2) (.of_forall fun n => (h1 n).isConnection)
    (tendsto_eLpNorm_four hK₀ h1 h4) (.of_forall h3) (squeeze_zero_norm h5 hlim) ?_ ?_
  · have h15 : l (z y₀).1 + C.derivPoints q A x (z y₀).2 = y₀ := congrArg Prod.snd (hz y₀)
    have h16 := (hfin.sub hy).norm
    rw [h15, sub_self, norm_zero] at h16
    obtain ⟨n, hn⟩ := (h16.eventually (gt_mem_nhds hε)).exists
    rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg (h6 n).le, inv_mul_lt_iff₀ (h6 n),
      mul_comm] at hn
    exact (h11 n).not_gt hn
  · have h15 := (tendsto_inv_smul_zero h6 hlim h8).add (hzy.fst_nhds.sub_const (z y₀).1)
    rw [sub_self, add_zero] at h15
    have h16 := (continuous_enorm.tendsto _).comp h15
    rw [enorm_zero] at h16
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h16 (fun _ => zero_le)
      fun n => eLpNorm_sub_le hO (Z := (r n)⁻¹ • K n) (t := (r n)⁻¹) ?_ ?_ (h9 n)
    · simp only [Function.comp_apply, map_smul, Prod.smul_fst]
      module
    · filter_upwards [(h3 n).ae_eq, Lp.coeFn_smul (r n)⁻¹ (K n).1.1] with p hp hp' hpO
      refine (congrArg Prod.fst hp').trans ?_
      rw [Pi.smul_apply, hp hpO]
      rfl
  · have h15 := (tendsto_inv_smul_zero h6 hlim h10).add hzy.snd_nhds
    rw [zero_add] at h15
    refine h15.congr fun n => ?_
    rw [Function.comp_apply, map_smul, Prod.smul_snd, ← smul_add, sub_add_cancel]

/-- **The conditions near a regular solution** change as the linearised problem says. -/
theorem IsInsertionLinearization.exists_isConditionModel (h : IsInsertionLinearization P C A x D l)
    (hC : C.IsAdmissible P)
    (hrun : ∀ i k, ∀ y ∈ (C.path i k).source, ∀ s, (C.path i k).point (s, y) ∈ C.region i)
    (ht : IsTwist e q) (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    (hK₀ : IsEmbedded he q K₀) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    {z : (ι → ℍ[ℝ] × Φ) →L[ℝ] TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ])}
    (hz : ∀ y, border D l (C.derivPoints q A x) (z y) = (0, y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, IsConditionModel he A C (fun v i => frameShift e (x i) (v i)) z ε δ := by
  obtain ⟨δ₁, hδ₁, h1⟩ := h.exists_norm_value_sub_le hC hrun ht hA hm hK₀ hd hz hε
  obtain ⟨δ₂, hδ₂, h2⟩ := h.exists_norm_deriv_sub_le hC hrun ht hA hm hK₀ hd hz hε
  have hl := min_le_left δ₁ δ₂
  have hr := min_le_right δ₁ δ₂
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun hJ hJ' hw hw' h3 h4 h5 h6 h7 h8 h9 h10 h11 => ?_,
    fun hJ hw hu h3 h4 h5 h6 h7 h8 h9 => ?_⟩
  · exact h1 _ _ _ _ _ _ _ _ _ hJ hJ' hw hw' (h3.trans hl) (h4.trans hl) (h5.trans hl)
      (h6.trans hl) h7 h8 (h9.trans (by gcongr)) h10 (h11.trans (by gcongr))
  · exact h2 _ _ _ _ _ _ _ _ _ hJ hw hu (h3.trans hr) (h4.trans hr) h5 h6
      (h7.trans (by gcongr)) h8 (h9.trans (by gcongr))

end FurtherProofs.PropertyP
