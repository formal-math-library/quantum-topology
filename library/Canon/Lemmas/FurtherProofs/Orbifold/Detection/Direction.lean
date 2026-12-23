/-
Terms which vanish near the critical connections of a perturbation.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.GaugeSequence
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Isolated
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Basic

/-!
# Perturbations which do not change the critical connections

If the function of a slice term vanishes near a connection, then it vanishes near all its gauge
transforms, and so does its gradient.  So a term whose function vanishes near one critical
connection of each class is a direction in which the perturbation can move while the critical
connections stay.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.toFun_eq_zero`: the gradient.
* `FurtherProofs.Orbifold.SliceTerm.isDirection_of_function_eq_zero`: the directions.
* `FurtherProofs.Orbifold.SliceTerm.IsRegular.exists_finite_isCritical`: the classes.
-/

open scoped Manifold Topology Quaternion RealInnerProductSpace
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {S R : SliceTerm F} {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **The gradient** of a slice term is zero where the function vanishes nearby. -/
theorem toFun_eq_zero (hA : F.IsConnection A) {r : ℝ} (hr : 0 < r)
    (h : ∀ B, F.IsConnection B → (∀ x, ‖B x - A x‖ ≤ r) → R.function B = 0) : R.toFun A = 0 := by
  have ha := isConnection (S := R) hA
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn ha.1.continuous_norm.continuousOn
  have h1 (x : N) : _root_.deriv (fun s : ℝ => (A + s • R.toFun A) x) 0 = R.toFun A x :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (R.toFun A x)).const_add (A x)).deriv.trans (one_smul ℝ _)
  have h2 := R.hasDerivAt_function 0 (hA.line ha)
  simp only [h1, zero_smul, add_zero, real_inner_self_eq_norm_sq] at h2
  have h3 : ∀ᶠ s : ℝ in 𝓝 0, R.function (A + s • R.toFun A) = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < r / (|C| + 1) by positivity)] with s hs
    refine h _ ((hA.line ha).isConnection s) fun x => ?_
    rw [mem_ball_zero_iff, lt_div_iff₀ (by positivity)] at hs
    rw [Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, norm_smul]
    have h4 : ‖R.toFun A x‖ ≤ C := by simpa using hC x trivial
    nlinarith [norm_nonneg s, le_abs_self C]
  have h4 := h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h3)
  have hc : Continuous fun x => ‖R.toFun A x‖ ^ 2 := ha.1.continuous_norm.pow 2
  have h5 := (hc.ae_eq_iff_eq T.volume continuous_const).1 ((integral_eq_zero_iff_of_nonneg
    (fun x => sq_nonneg _) (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).1 h4)
  exact funext fun x => norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (congrFun h5 x))

/-- **Terms whose functions vanish near one critical connection of each class** do not change the
critical connections. -/
theorem isDirection_of_function_eq_zero {Γ : Set (N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])}
    (hΓ : Γ.Finite) (hΓS : ∀ X, S.IsCritical X → ∃ γ ∈ Γ, F.IsGaugeEquivalent X γ)
    (hR : R.IsSmoothTerm) (h : ∀ γ ∈ Γ, ∃ ε > 0, ∀ B, F.IsConnection B →
      (∀ x, ‖B x - γ x‖ ≤ ε) → R.function B = 0) : S.IsDirection R := by
  obtain ⟨ε, hε, hε'⟩ : ∃ ε > 0, ∀ γ ∈ Γ, ∀ B, F.IsConnection B →
      (∀ x, ‖B x - γ x‖ ≤ ε) → R.function B = 0 := by
    have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ γ ∈ Γ, ∀ B, F.IsConnection B →
        (∀ x, ‖B x - γ x‖ ≤ ε) → R.function B = 0 := by
      refine (eventually_all_finite hΓ).2 fun γ hγ => ?_
      obtain ⟨ε, hε, hγ⟩ := h γ hγ
      filter_upwards [Ioo_mem_nhdsGT hε] with r hr B hB hBγ
      exact hγ B hB fun x => (hBγ x).trans hr.2.le
    exact (h1.and self_mem_nhdsWithin).exists.imp fun ε h => ⟨h.2, h.1⟩
  have key {X B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hX : S.IsCritical X) (hB : F.IsConnection B)
      (hXB : ∀ x, ‖B x - X x‖ ≤ ε) : R.function B = 0 := by
    obtain ⟨γ, hγ, u, hu, rfl⟩ := hΓS X hX
    rw [← R.function_gaugeTransform hB hu]
    exact hε' _ hγ _ (hB.gaugeTransform hu) fun x =>
      (QuaternionBundle.norm_gaugeTransform_sub_gaugeTransform (hu.2 x) B X).trans_le (hXB x)
  refine ⟨hR, ⟨ε / 2, half_pos hε, fun X A hX hA hXA => toFun_eq_zero hA (half_pos hε)
    fun B hB hBA => key hX hB fun x => ?_⟩, fun X Y hX hY => ?_⟩
  · exact (norm_sub_le_norm_sub_add_norm_sub _ (A x) _).trans
      ((add_le_add (hBA x) (hXA x)).trans_eq (add_halves ε))
  · rw [key hX hX.1 fun x => by simpa using hε.le, key hY hY.1 fun x => by simpa using hε.le]

/-- **Finitely many critical connections** represent all classes if they are non-degenerate. -/
theorem IsRegular.exists_finite_isCritical [T2Space N] [ConnectedSpace N] (hS : S.IsRegular) :
    ∃ Γ : Set (N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]), Γ.Finite ∧ (∀ γ ∈ Γ, S.IsCritical γ) ∧
      ∀ X, S.IsCritical X → ∃ γ ∈ Γ, F.IsGaugeEquivalent X γ := by
  have := S.finite_criticalClass hS
  refine ⟨range fun c : S.CriticalClass => c.out.1, finite_range _,
    forall_mem_range.2 fun c => c.out.2, fun X hX => ⟨_, mem_range_self ⟦⟨X, hX⟩⟧, ?_⟩⟩
  have h : F.IsGaugeEquivalent (⟦⟨X, hX⟩⟧ : S.CriticalClass).out.1 X :=
    Quotient.mk_out (s := S.criticalSetoid) ⟨X, hX⟩
  exact h.symm

end FurtherProofs.Orbifold.SliceTerm
