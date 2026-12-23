/-
The linearised equation over a cylinder gains derivatives at connections with critical limits.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CylindricalAfter
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SobolevEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.EndSplitting
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OntoAlong
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Operator
import Canon.Lemmas.FurtherProofs.SingularSigns.OntoLimits

/-!
# The gain of derivatives along paths of connections

Over the cylinder on a three-orbifold the linearised equation of anti-self-duality gains one
derivative in the Sobolev norms of all orders, at every connection that tends exponentially to
non-degenerate critical connections.  Trajectories between such connections tend exponentially to
them.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.pathForm_sub_mem_decayingForms`: trajectories.
* `FurtherProofs.Orbifold.SliceDatum.isGaining_operator`: **the gain.**
* `FurtherProofs.Orbifold.SliceDatum.isOntoAlong_iff_limitSpace`: regular trajectories.
-/

open scoped Manifold Quaternion NNReal Topology
open Set MeasureTheory Module Filter
open FurtherProofs.InstantonKnot (headForm norm_headForm pathForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

variable {N : SliceDatum (𝓡 3)} {X Y : {B // N.term.IsCritical B}}
  {A : ℝ × N.Slice → FormSpace} {a b : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- Paths which are constant at both ends. -/
theorem pathForm_mem_constant (hb : N.bundle.IsConnectionPath b) {R : ℝ} (hX : ∀ t ≤ -R, b t = X.1)
    (hY : ∀ t, R ≤ t → b t = Y.1) :
    pathForm b ∈ N.cylinder.constant fun | .inl _ => X | .inr _ => Y := by
  refine ⟨hb.isConnection_pathForm, R, fun k t y ht => ?_⟩
  rcases k with k | k
  · change R < -1 * t at ht
    exact congrArg (fun c : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => liftForm (c y))
      (hX (t + -1) (by linarith))
  · change R < 1 * t at ht
    exact congrArg (fun c : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => liftForm (c y))
      (hY (t + 1) (by linarith))

/-- **Trajectories tend exponentially to their limits.** -/
theorem pathForm_sub_mem_decayingForms (h : N.term.IsTrajectory X.1 Y.1 a)
    (hb : N.bundle.IsConnectionPath b) {R : ℝ} (hX : ∀ t ≤ -R, b t = X.1)
    (hY : ∀ t, R ≤ t → b t = Y.1) : pathForm a - pathForm b ∈ N.cylinder.decayingForms := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have ha := h.isFlowLine.isConnectionPath
  have hs : N.bundle.cylinder.IsConnection (pathForm a - pathForm b) :=
    ha.isConnection_pathForm.sub hb.isConnection_pathForm
  -- far out on an end the difference is that with the limit
  have key {Z : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hZ : N.bundle.IsConnection Z) {m : ℕ}
      {q : ℝ × N.Slice} (hq : ∀ᶠ t in 𝓝 q.1, b t = Z) :
      N.bundle.cylinder.forms.orderSize m (pathForm a - pathForm b) q ≤
        N.bundle.forms.cylinder.orderSize m (fun p => a p.1 p.2 - Z p.2) q := by
    refine (MetricBundle.orderSize_congr_of_eventuallyEq m ?_).trans_le
      (N.bundle.toMetricBundle.isParallel_headForm.orderSize_le (fun v => (norm_headForm v).le) m
        (ha.isSmooth.sub hZ.1.comp_snd) q)
    filter_upwards [continuous_fst.continuousAt.eventually hq] with p hp
    rw [Pi.sub_apply, map_sub, ← hp]
    rfl
  refine ⟨hs, (exists_orderSize_le_exp_iff hs.1).2 fun k => ?_⟩
  rcases k with k | k
  · obtain ⟨hX', δ, hδ, h1⟩ := h.exists_orderSize_left_le hE
    refine ⟨δ, hδ, fun m => ?_⟩
    obtain ⟨C, hC⟩ := h1 m
    refine ⟨C, |R|, fun p hp => ?_⟩
    change |R| ≤ -1 * p.1 at hp
    have h2 := le_abs_self R
    refine (key (q := (p.1 + -1, p.2)) hX'.1 ?_).trans ((hC (p.1 + -1, p.2) ?_).trans ?_)
    · filter_upwards [Iio_mem_nhds (show p.1 + -1 < -R by linarith)] with t ht using hX t ht.le
    · show p.1 + -1 ≤ 0
      linarith [abs_nonneg R]
    · refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      show -δ * |p.1 + -1| ≤ -δ * (-1 * p.1)
      rw [abs_of_neg (by linarith [abs_nonneg R])]
      nlinarith
  · obtain ⟨hY', δ, hδ, h1⟩ := h.exists_orderSize_right_le hE
    refine ⟨δ, hδ, fun m => ?_⟩
    obtain ⟨C, hC⟩ := h1 m
    refine ⟨C, |R|, fun p hp => ?_⟩
    change |R| ≤ 1 * p.1 at hp
    have h2 := le_abs_self R
    refine (key (q := (p.1 + 1, p.2)) hY'.1 ?_).trans ((hC (p.1 + 1, p.2) ?_).trans ?_)
    · filter_upwards [Ioi_mem_nhds (show R < p.1 + 1 by linarith)] with t ht using hY t ht.le
    · show 0 ≤ p.1 + 1
      linarith [abs_nonneg R]
    · refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      show -δ * |p.1 + 1| ≤ -δ * (1 * p.1)
      rw [abs_of_pos (by linarith [abs_nonneg R])]
      nlinarith

/-- **The linearised equation gains one derivative** at a connection which tends exponentially to
non-degenerate critical connections. -/
theorem isGaining_operator (hN : N.term.IsRegular)
    (hA : N.bundle.cylinder.theory.IsField A) (hb : N.bundle.IsConnectionPath b) {R : ℝ}
    (hX : ∀ t ≤ -R, b t = X.1) (hY : ∀ t, R ≤ t → b t = Y.1)
    (hd : A - pathForm b ∈ N.cylinder.decayingForms) :
    IsGaining N.cylinder.formJet N.cylinder.valueClass N.cylinder.formSize N.cylinder.valueSize
      (N.operator A) := by
  obtain ⟨C₀, hC₀⟩ := N.frame.exists_isSobolevPiece_cylinder
  obtain ⟨h1, r, h2⟩ := pathForm_mem_constant hb hX hY
  rw [operator_eq hA (N.bundle.cylinder.imaginaryForms.isEmbedded hC₀)]
  refine QuaternionBundle.Ends.isGaining (R := max r 0) (fun k => ?_) (fun k B hB t y ht => ?_)
    (fun k => ?_) h1 (fun k t y ht => h2 k t y ((le_max_left _ _).trans_lt ht)) hA.1 hd hA.2 _
  · rcases k with k | k <;> exact hN
  · exact (N.isCylindricalAfter_family (Λ := Unit)).isSliceTermAfter k B hB t y
      ((le_max_right _ _).trans_lt ht)
  · rcases k with k | k
    exacts [X.2, Y.2]

/-- **A trajectory is regular** exactly when its linearised equation over the cylinder is onto
between the Sobolev spaces of the orders `k + 1` and `k`. -/
theorem isOntoAlong_iff_limitSpace [Nonempty N.Slice] (hN : N.term.IsRegular)
    (h : N.term.IsTrajectory X.1 Y.1 a) (hb : N.bundle.IsConnectionPath b) {R : ℝ}
    (hX : ∀ t ≤ -R, b t = X.1) (hY : ∀ t, R ≤ t → b t = Y.1) (k : ℕ) :
    N.term.IsOntoAlong h.isFlowLine.isConnectionPath ↔
      ∀ y ∈ limitSpace N.cylinder.valueClass (N.cylinder.valueSize k),
        ∃ x ∈ limitSpace N.cylinder.formJet (N.cylinder.formSize (k + 1)),
          N.operator (pathForm a) x = y := by
  have : SecondCountableTopology N.Slice :=
    OrbifoldSpace.secondCountableTopology_quotient (𝓡 3) N.Slice
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hA := isField_pathForm hE h
  obtain ⟨C₀, hC₀⟩ := N.frame.exists_isSobolevPiece_cylinder
  have hC := N.bundle.cylinder.imaginaryForms.isEmbedded hC₀
  rw [← (isGaining_operator hN hA hb hX hY (pathForm_sub_mem_decayingForms h hb hX hY)
    ).surjective_iff k, operator_eq hA hC]
  exact h.isOntoAlong_iff_surjective hE hN hA.2 hC

end FurtherProofs.Orbifold.SliceDatum
