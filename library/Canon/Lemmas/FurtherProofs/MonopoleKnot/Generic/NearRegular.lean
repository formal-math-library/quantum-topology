/-
Regular equations near equations which are regular in small dimensions.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Persistence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.ExistsRegular

/-!
# Regular equations near given ones

Let the monopoles of dimension zero on a four-manifold with ends be regular, and let there be none
of slightly negative dimension.  Small self-dual forms make the monopoles of all dimensions regular
and do not change the numbers of those of dimension zero.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.exists_isRegularOver_number_eq`: regular equations
  with the same numbers.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Ends

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum} {ε : κ → ℝ}

/-- **Regular equations with the same numbers** near equations which are regular in dimension zero
and without monopoles of slightly negative dimension.  The flow of trajectories which are lost at
the end `k` is at most `B k`. -/
theorem exists_isRegularOver_number_eq (hE : finrank ℝ E = 4) (hN : ∀ k, (N k).IsRegular)
    (hA : ∀ k, (N k).allowed = univ) {B : κ → ℕ} (hB : ∀ k, (N k).IsFlowBound (B k))
    {W : S.Ends N ε} {P : S.Family Unit} (hP : P.IsOver W)
    (hM : ∀ t U, IsClopen U → U.Nonempty → ∃ x ∈ U, t < W.time x)
    (h1 : ∀ x d, -2 * ∑ k, (B k : ℤ) ≤ d → d < 0 → ∀ z, z ∉
      (P.problem fun _ _ => ()).solutions (W.ofDimension (P.problem fun _ _ => ()) x d))
    (h0 : ∀ x, ∀ z ∈ (P.problem fun _ _ => ()).solutions
      (W.ofDimension (P.problem fun _ _ => ()) x 0), (P.problem fun _ _ => ()).IsRegular z) :
    ∃ P' : S.Family Unit, ∃ hP' : P'.IsOver W, P'.IsRegularOver W (fun _ _ => ()) univ 0 ∧
      ∀ {r d o₀} (σ : W.SignSystem r d o₀) x,
        σ.number hP'.isCylindrical univ x = σ.number hP.isCylindrical univ x := by
  have hu {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] :
      S.theory.IsCondition fun (_ : Λ) _ => () :=
    S.theory.isCondition_of_contDiff (f := fun _ : Λ => ()) contDiff_const
  obtain ⟨R, hR, -, -, -, hRP, -, hr⟩ := hP.exists_near_isRegularTo hN (hM 0) (f := fun _ => ())
    contDiff_const (fun _ _ _ => ⟨0, rfl⟩) (k := 0) isOpen_univ isClosed_closure.isCompact
      isOpen_empty frontier_univ.le fun _ _ hz => hz.2.2.elim
  obtain ⟨n, hn⟩ := (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).eventually
      (eventually_number_eq hB hE (hR.hasRegularEnds hN (Family.keepsAllowed_of_eq_univ hA) hM hu)
        (hP.hasRegularEnds hN (Family.keepsAllowed_of_eq_univ hA) hM hu) (hRP ()) h1 h0) |>.exists
  have hP' : (R.comp (f := fun l : Unit => (l, (n + 1 : ℝ)⁻¹)) (by fun_prop)).IsOver W :=
    hR.comp (by fun_prop)
  exact ⟨_, hP', ⟨hP'.hasRegularEnds hN (Family.keepsAllowed_of_eq_univ hA) hM hu, isOpen_univ,
    isClosed_closure.isCompact, hr n, by simp⟩, hn hP'.isCylindrical
      (R.agreesAt_comp (f := fun l : Unit => (l, (n + 1 : ℝ)⁻¹)) (by fun_prop) ()).symm⟩

end FurtherProofs.MonopoleKnot.SpincBundle.Ends
