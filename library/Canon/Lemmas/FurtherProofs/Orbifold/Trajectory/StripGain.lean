/-
The velocity of a gradient line on strips gains derivatives.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.EllipticOrder
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.StripTerm

/-!
# The velocity of a gradient line gains a derivative

The velocity of a gradient line solves a linear elliptic equation.  So its derivatives of order
`m + 1` are bounded in `L²` on a strip by the derivatives of order `m` on a longer strip.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.exists_eLpNorm_velocity_succ_le`.
-/

open scoped Manifold ContDiff Quaternion NNReal Topology
open Set Manifold MeasureTheory Module Filter

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (isClosed_strip isCompact_strip isDiracSymbol_valueSymbol
  mem_strip norm_headForm norm_tailForm_le pathForm pathVelocity strip strip_subset_interior
  strip_subset_strip valueSymbol)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [I.Boundaryless] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

namespace SliceTerm

variable {S : SliceTerm F} {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {s : Set ℝ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [I.Boundaryless] in
/-- Translated paths. -/
theorem _root_.FurtherProofs.Orbifold.QuaternionBundle.IsConnectionPath.comp_add
    (hA : F.IsConnectionPath A) (c : ℝ) : F.IsConnectionPath fun t => A (t + c) where
  isSmooth k := (hA.isSmooth k).comp
    ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd).contMDiffOn fun _ hp => hp
  re_eq_zero t := hA.re_eq_zero (t + c)

omit [I.Boundaryless] in
/-- Translated gradient lines. -/
theorem IsFlowLine.comp_add (h : S.IsFlowLine s A) (c : ℝ) :
    S.IsFlowLine ((· + c) ⁻¹' s) fun t => A (t + c) where
  isConnectionPath := h.isConnectionPath.comp_add c
  hasDerivAt t ht x := (h.hasDerivAt (t + c) ht x).comp_add_const t c

variable [CompactSpace N] [T2Space N]

/-- The equation of the velocity. -/
theorem IsFlowLine.sum_valueSymbol_velocity (h : S.IsFlowLine s A) {p : ℝ × N} (hp : s ∈ 𝓝 p.1) :
    ∑ i, valueSymbol ℍ[ℝ] i (F.cylinder.forms.deriv i (pathForm (pathVelocity A)) p) =
      (-1 : ℝ) • S.zeroTerm A (pathVelocity A) p := by
  have h1 := h.deformation_velocity hp p.2
  rw [QuaternionBundle.deformation_eq, ← eq_sub_iff_add_eq] at h1
  rw [h1, neg_one_smul, zeroTerm, neg_add_rev, ← sub_eq_add_neg]
  exact congrArg (· - _) (PiLp.ext (Fin.cases neg_zero.symm fun i => rfl))

/-- **The velocity gains a derivative** on the strip at time zero. -/
private theorem exists_eLpNorm_velocity_succ_le_zero (S : SliceTerm F) (hE : finrank ℝ E = 3)
    (m : ℕ) (Λ : ℝ≥0) : ∃ D : ℝ≥0, ∀ (A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (Q : ℝ≥0),
      S.IsFlowLine (Ioo (-3) 3) A → Q ≠ 0 →
      (∀ p ∈ strip N 2 0, ‖A p.1 p.2‖ₑ ≤ Λ ∧ ‖pathVelocity A p.1 p.2‖ₑ ≤ Q) →
      F.forms.stripSize m (fun p => A p.1 p.2) 3 0 ≤ Λ →
      F.forms.stripSize m (fun p => pathVelocity A p.1 p.2) 3 0 ≤ Q →
      F.forms.stripSize (m + 1) (fun p => pathVelocity A p.1 p.2) 1 0 ≤ D * Q := by
  have : SecondCountableTopology N := OrbifoldSpace.secondCountableTopology_quotient I N
  obtain ⟨C, hC⟩ := F.cylinder.isParallelSymbol_valueSymbol.exists_eLpNorm_orderSize_succ_le
    isDiracSymbol_valueSymbol (isCompact_strip (N := N) (r := 1) (s := 0))
      (strip_subset_interior (s := 0) (r' := 2) (by norm_num)) m
  obtain ⟨D, hD⟩ := S.exists_eLpNorm_zeroTerm_le hE m Λ
  refine ⟨C * (1 + D), fun A Q h hQ h0 h1 h2 => ?_⟩
  have hv := h.isConnectionPath.velocity
  refine (eLpNorm_mono_enorm fun p => F.toMetricBundle.isParallel_tailForm.orderSize_le
    norm_tailForm_le (m + 1) hv.isConnection_pathForm.1 p).trans
      ((hC _ hv.isConnection_pathForm.1).trans ?_)
  rw [ENNReal.coe_mul, ENNReal.coe_add, mul_assoc, add_mul, ENNReal.coe_one, one_mul]
  refine mul_le_mul' le_rfl (add_le_add ?_ ?_)
  · refine (eLpNorm_mono_measure _ (Measure.restrict_mono (strip_subset_strip (by norm_num))
      le_rfl)).trans ((eLpNorm_mono_enorm fun p => ?_).trans h2)
    exact F.toMetricBundle.isParallel_headForm.orderSize_le (fun v => (norm_headForm v).le) m
      hv.isSmooth p
  · refine le_trans ?_ (hD A _ Q h.isConnectionPath hv hQ h0 h1 h2)
    refine eLpNorm_mono_enorm_ae ((ae_restrict_iff' isClosed_strip.measurableSet).2
      (ae_of_all _ fun p hp => le_of_eq ?_))
    rw [enorm_eq_self, enorm_eq_self]
    refine (MetricBundle.orderSize_congr_of_eventuallyEq m ?_).trans
      ((MetricBundle.orderSize_const_smul m (isSmooth_zeroTerm (S := S) h.isConnectionPath hv)
        (-1) p).trans (by simp))
    have h4 : Ioo (-3 : ℝ) 3 ∈ 𝓝 p.1 := by
      rw [mem_strip, sub_zero, abs_le] at hp
      exact Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [continuous_fst.continuousAt.eventually (eventually_mem_nhds_iff.2 h4)] with q hq
    exact h.sum_valueSymbol_velocity hq

/-- **The velocity of a gradient line gains a derivative.** -/
theorem exists_eLpNorm_velocity_succ_le (S : SliceTerm F) (hE : finrank ℝ E = 3) (m : ℕ) (Λ : ℝ≥0) :
    ∃ D : ℝ≥0, ∀ (A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (s : ℝ) (Q : ℝ≥0),
      S.IsFlowLine (Ioo (s - 3) (s + 3)) A → Q ≠ 0 →
      (∀ p ∈ strip N 2 s, ‖A p.1 p.2‖ₑ ≤ Λ ∧ ‖pathVelocity A p.1 p.2‖ₑ ≤ Q) →
      F.forms.stripSize m (fun p => A p.1 p.2) 3 s ≤ Λ →
      F.forms.stripSize m (fun p => pathVelocity A p.1 p.2) 3 s ≤ Q →
      F.forms.stripSize (m + 1) (fun p => pathVelocity A p.1 p.2) 1 s ≤ D * Q := by
  have : SecondCountableTopology N := OrbifoldSpace.secondCountableTopology_quotient I N
  refine (S.exists_eLpNorm_velocity_succ_le_zero hE m Λ).imp fun D hD A s Q h hQ h0 h1 h2 => ?_
  have hv : pathVelocity (fun t => A (t + s)) = fun t => pathVelocity A (t + s) :=
    funext fun t => funext fun x => deriv_comp_add_const (fun t => A t x) s t
  have h3 := hD (fun t => A (t + s)) Q (by convert h.comp_add s using 1; ext t; simp) hQ
  simp only [hv] at h3
  have hs := h.isConnectionPath.velocity.isSmooth
  rw [MetricBundle.stripSize_add h.isConnectionPath.isSmooth, MetricBundle.stripSize_add hs,
    MetricBundle.stripSize_add hs, zero_add] at h3
  refine h3 (fun p hp => h0 (p.1 + s, p.2) ?_) h1 h2
  rwa [mem_strip, add_sub_cancel_right, ← sub_zero p.1, ← mem_strip]

end SliceTerm

end FurtherProofs.Orbifold
