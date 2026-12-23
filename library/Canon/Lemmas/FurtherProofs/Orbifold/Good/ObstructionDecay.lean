/-
Exponential decay of the obstructions of the linearised equation, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.TimeSeparation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TimeReversal
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.SymmetricTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Good.AdjointEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.VariationDecay

/-!
# Obstructions over orbifolds decay

With reversed time the obstructions of the linearised equation along a path of connections solve
this equation along the reversed path.  So they decay exponentially with all their derivatives if
the path tends to non-degenerate connections.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.HasNondegenerateEnds.comp_neg`: reversed paths.
* `FurtherProofs.Orbifold.SliceTerm.HasNondegenerateEnds.exists_orderSize_obstruction_le`:
  the decay.
-/

open scoped Manifold ContDiff Quaternion NNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot
  (consForm imaginary integrable_exp_neg_mul_abs norm_headForm pairsIn pathForm timeSlice valuesIn)

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N] [BorelSpace N]
  [CompactSpace N] [SecondCountableTopology N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {S : SliceTerm F} {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {ψ : ℝ × N → FormSpace}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
  [SecondCountableTopology N] in
private theorem isConnection_comp_neg [I.Boundaryless] {b : ℝ × N → FormSpace}
    (hb : F.cylinder.IsConnection b) : F.cylinder.IsConnection fun p => b (-p.1, p.2) :=
  ⟨MetricBundle.isSmooth_forms_comp_neg (F := F.toMetricBundle) hb.1, fun p => hb.2 (-p.1, p.2)⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
  [SecondCountableTopology N] in
private theorem orderSize_comp_neg [I.Boundaryless] {b : ℝ × N → FormSpace}
    (hb : F.cylinder.IsConnection b) (m : ℕ) (p : ℝ × N) :
    F.cylinder.forms.orderSize m (fun p => b (-p.1, p.2)) p =
      F.cylinder.forms.orderSize m b (-p.1, p.2) :=
  MetricBundle.orderSize_forms_comp_neg (F := F.toMetricBundle) hb.1 m p

omit [SecondCountableTopology N] in
/-- **Connections with reversed time** have non-degenerate ends. -/
theorem HasNondegenerateEnds.comp_neg [I.Boundaryless] {A : ℝ × N → FormSpace}
    (h : S.HasNondegenerateEnds A) : S.HasNondegenerateEnds fun p => A (-p.1, p.2) where
  isConnection := isConnection_comp_neg h.isConnection
  orderSize_le m := (h.orderSize_le m).imp fun K hK p =>
    (orderSize_comp_neg h.isConnection m p).trans_le (hK (-p.1, p.2))
  exists_end σ hσ := by
    obtain ⟨X, hX, hk, hR⟩ := h.exists_end (-σ) (by rwa [abs_neg])
    refine ⟨X, hX, hk, fun η hη => (hR η hη).imp fun R hR p hp => hR (-p.1, p.2) ?_⟩
    rwa [neg_mul_neg]

omit [CompactSpace N] in
private theorem memLp_comp_neg [I.Boundaryless] {b : ℝ × N → FormSpace}
    (h : MemLp b 2 T.cylinder.volume) : MemLp (fun p => b (-p.1, p.2)) 2 T.cylinder.volume := by
  refine h.comp_measurePreserving (f := fun p : ℝ × N => (-p.1, p.2)) ?_
  rw [MetricFrame.volume_cylinder]
  exact (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id _)

/-- The linearised equation with reversed time. -/
private theorem deformation_add_deriv_comp_neg [T2Space N] [I.Boundaryless]
    (ha : F.IsConnectionPath a) (hψ : S.line.IsObstruction (pathForm a) ψ) (p : ℝ × N) :
    F.cylinder.deformation (pathForm fun t => a (-t)) (fun p => ψ (-p.1, p.2)) p +
      S.line.deriv (pathForm fun t => a (-t)) (fun p => ψ (-p.1, p.2)) p = 0 := by
  have hc := isConnection_of_isObstruction hψ
  have ha' : F.IsConnectionPath fun t => a (-t) :=
    ⟨ha.isSmooth.comp_neg, fun t => ha.re_eq_zero (-t)⟩
  have hb := isConnection_comp_neg hc
  have h1 : F.imaginaryPairs.cylinder.deriv 0 hb.pair p =
      -F.imaginaryPairs.cylinder.deriv 0 hc.pair (-p.1, p.2) :=
    MetricBundle.cylinder_deriv_zero_comp_neg hc.isSmooth_pair p
  have h2 := DFunLike.congr_fun (hessian_path_of_isObstruction ha hψ hc (-p.1)) p.2
  rw [← consForm_deriv_add_hessian_path ha' hb, h1]
  refine (congrArg (fun v : pairsIn imaginary (valuesIn 3 imaginary) => consForm 3 ℍ[ℝ] v.1)
    (neg_add_eq_zero.2 h2.symm)).trans (map_zero _)

/-- **Obstructions decay exponentially** with all their derivatives. -/
theorem HasNondegenerateEnds.exists_orderSize_obstruction_le [T2Space N] [I.Boundaryless]
    (ha : F.IsConnectionPath a) (h : S.HasNondegenerateEnds (pathForm a))
    (hψ : S.line.IsObstruction (pathForm a) ψ) :
    ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ p, F.cylinder.forms.orderSize m ψ p ≤
      C * ENNReal.ofReal (Real.exp (-δ * |p.1|)) := by
  have hc := isConnection_of_isObstruction hψ
  obtain ⟨δ, hδ, h2⟩ := (h.comp_neg.isVariation (isConnection_comp_neg hc)
    (deformation_add_deriv_comp_neg ha hψ) (memLp_comp_neg hψ.memLp)).exists_orderSize_le
  refine ⟨δ, hδ, fun m => (h2 m).imp fun C hC p => ?_⟩
  have h3 := hC (-p.1, p.2)
  rw [orderSize_comp_neg hc, abs_neg, neg_neg] at h3
  exact h3

/-- **The products of a slice term with a form which decays exponentially.** -/
theorem integral_inner_line [I.Boundaryless] {A : ℝ × N → FormSpace}
    (hA : F.cylinder.IsConnection A) (hψ : F.cylinder.IsConnection ψ) {δ K : ℝ} (hδ : 0 < δ)
    (h : ∀ p, ‖ψ p‖ ≤ K * Real.exp (-δ * |p.1|)) : ∫ p, ⟪ψ p, S.line.toFun A p⟫ ∂T.cylinder.volume =
      ∫ t, ∫ y, ⟪S.toFun (timeSlice A t) y, timeSlice ψ t y⟫ ∂T.volume := by
  have h1 : Integrable (fun p => ⟪ψ p, S.line.toFun A p⟫) (volume.prod T.volume) := by
    refine (((integrable_exp_neg_mul_abs hδ).const_mul (K * S.bound)).comp_fst T.volume).mono'
      ?_ (.of_forall fun p => ?_)
    · have h2 : F.cylinder.values.IsSmooth ψ := F.toMetricBundle.cylinder_values ▸ hψ.1
      exact (MetricFrame.volume_cylinder (T := T)) ▸
        (h2.contMDiff_inner (S.line.isSmooth hA)).continuous.aestronglyMeasurable
    · have h2 : ‖S.toFun (timeSlice A p.1) p.2‖ ≤ S.bound :=
        enorm_le_coe.1 (S.enorm_le p.2 (hA.isConnectionPath_timeSlice.isConnection p.1))
      refine (norm_inner_le_norm _ _).trans ?_
      rw [line_toFun, norm_headForm, mul_right_comm]
      exact mul_le_mul (h p) h2 (norm_nonneg _) ((norm_nonneg _).trans (h p))
  rw [MetricFrame.volume_cylinder, integral_prod _ h1]
  simp only [line_toFun]
  exact integral_congr_ae (.of_forall fun t => integral_congr_ae (.of_forall fun y =>
    (real_inner_comm _ _).trans (QuaternionBundle.End.inner_liftForm _ _)))

end FurtherProofs.Orbifold.SliceTerm
