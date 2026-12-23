/-
Signs of monopole trajectories with conditions from the signs near their limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.GaugeSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SeveralEquations
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.FlowLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.NearLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Velocity

/-!
# Signs of trajectories with conditions

An orientation of the linearised monopole equations over a cylinder gives a sign to each trajectory
with as many conditions as its index.  If the orientation comes from signs of operators, this is
their sign, up to the orientation which the conditions give to the solutions.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.sgn_eq_of_isGivenBy`: the signs of trajectories.
-/

open scoped Manifold ContDiff
open Set Filter Manifold MeasureTheory MonopoleFloer Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum}

/-- The linearised equations in the direction of the fields. -/
private theorem fieldOperator_eq {x y : MonopoleFloer.Field D.Slice} (hx : D.IsNondegenerate x)
    (hy : D.IsNondegenerate y) {v : ℝ × D.Slice → PairSpace} (hv : D.spinc.theory.IsField v)
    (ha : SpincBundle.IsAsymptotic D.cylinder.toEnd v fun
      | .inl _ => x
      | .inr _ => y) :
    ((D.family Unit).problem fun _ _ => ()).fieldOperator ((), v) = D.operator v := by
  obtain ⟨L, hL, -⟩ := hasDimension_family (l := ()) (C := fun _ _ => ())
    (D.spinc.theory.isCondition_of_contDiff contDiff_const) hx hy ha
  exact (hL.fieldOperator_eq hv).trans
    (ContinuousLinearMap.ext fun J => fst_linearization_apply hx hy ha hL J)

variable {x y : D.Monopole} {z : ℝ → MonopoleFloer.Field D.Slice}

/-- Trajectories are solutions near their limits. -/
private theorem mem_solutions_near (hD : D.IsRegular)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z) :
    ((), D.pathEquiv (0, z)) ∈ ((D.family Unit).problem fun _ _ => ()).solutions
      {z | z.1 ∈ univ ∧ z.2 ∈ D.cylinder.near fun
        | .inl _ => x
        | .inr _ => y} := by
  have hN (x : D.Monopole) : D.IsNondegenerate x.1 :=
    hD.isNondegenerate x.2.toIsMonopole
  have ha := isAsymptotic_flowLine hz (hN x) (hN y)
  have h1 := hD.mem_between (Λ := Unit) (C := fun _ _ => ()) (l := ()) x.isRepresentedBy
    y.isRepresentedBy hz
  exact ⟨⟨h1.1, h1.2.1, rfl⟩, mem_univ _, SpincBundle.IsAsymptotic.mem_near
    ⟨ha.1, Sum.rec (fun _ => ha.2 (.inl ())) fun _ => ha.2 (.inr ())⟩⟩

/-- **The sign of a trajectory with conditions**, from the signs near its limits. -/
theorem sgn_eq_of_isGivenBy (hD : D.IsRegular)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z) {o : D.Signs}
    {𝒟 : Set (D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume)}
    {σ : BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (ho : (D.cylinder.nearSigns o univ fun
      | .inl _ => x
      | .inr _ => y).IsGivenBy (fun _ => 𝒟) fun _ => σ) {Φ : Type*} [NormedAddCommGroup Φ]
    [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] {k : ℕ} (φ : Basis (Fin k) ℝ Φ)
    {C : Unit → (ℝ × D.Slice → PairSpace) → Φ}
    {L : Unit × D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume × Φ}
    (hL : ((D.family Unit).problem C).IsLinearization ((), D.pathEquiv (0, z)) L)
    (hLi : L.IsInvertible) {S : D.spinc.pairs.jets × (Fin 0 → ℝ) →L[ℝ]
      Lp PairSpace 2 D.metric.cylinder.volume × (Fin k → ℝ)}
    (hS : corner S = D.operator (D.pathEquiv (0, z))) (hSi : S.IsInvertible)
    {J : Fin k → D.spinc.pairs.jets} (hJ : ∀ j, D.operator (D.pathEquiv (0, z)) (J j) = 0)
    (h0 : 0 < (Matrix.of fun i j => (S (J j, 0)).2 i).det) :
    (o (limits x.toClass y.toClass)).sgn ((), D.pathEquiv (0, z)) L =
      frameSign φ * SignType.sign (φ.det fun j => (L ((), J j)).2) * σ S := by
  have hN (x : D.Monopole) : D.IsNondegenerate x.1 :=
    hD.isNondegenerate x.2.toIsMonopole
  have ha := isAsymptotic_flowLine hz (hN x) (hN y)
  have h1 := mem_solutions_near hD hz
  have h2 := fieldOperator_eq (hN x) (hN y) h1.1.isField ha
  have h3 := SpincBundle.Ends.sgn_nearSigns (o := o) (x := limits x.toClass y.toClass)
    (funext (Sum.rec (fun _ => rfl) fun _ => rfl)) h1 L
  have h4 : .fst ℝ _ Φ ∘L L ∘L .inr ℝ Unit D.spinc.pairs.jets =
      ((D.family Unit).problem fun _ _ => ()).fieldOperator ((), D.pathEquiv (0, z)) :=
    (ContinuousLinearMap.ext fun J => fst_linearization_apply (hN x) (hN y) ha hL J).trans h2.symm
  have h5 := Orientation.signOf_eq_mul_sign_det (D.cylinder.nearSigns o univ _) φ
    (z := ⟨((), D.pathEquiv (0, z)), h1⟩) h4 hLi (hS.trans h2.symm) hSi
      (fun j => (congrArg (· (J j)) h2).trans (hJ j)) h0
  exact (h3.symm.trans (dif_pos h1)).trans (h5.trans (congrArg (_ * ·)
    (ho.sign_eq (y := ⟨((), D.pathEquiv (0, z)), h1⟩) (hS.trans h2.symm) hSi)))

end FurtherProofs.MonopoleKnot.SliceDatum
