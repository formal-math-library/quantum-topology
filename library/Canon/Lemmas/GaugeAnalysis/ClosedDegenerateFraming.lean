/-
Framings of the operators of all connections, degenerate ones included.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.OrientationFredholm
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PathOperatorTerm
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.EndFraming

/-!
# Orientation data without non-degeneracy

The orientation sections decay at some rate late and grow more slowly than every exponential
early, and the operator of a connection has gaps of weights beside zero at both ends, whether its
Hessian is injective or not.  So it has a framing on these sections, and orientation data exist
for every perturbation, with prescribed representatives.

## Main results

* `GaugeAnalysis.exists_isFraming_endOperator_of_isConnection`: the framing.
* `GaugeAnalysis.exists_orientationData_rep`: orientation data with given representatives.
-/

open Set Module UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace GaugeAnalysis

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  (P : PerturbationFamily e) (π : P.Element)

/-- **The operator of every connection has a framing** on the sections of the orientations. -/
theorem exists_isFraming_endOperator_of_isConnection {α : Form M} (hA : IsConnection α) :
    ∃ b : Border (PairPath M) (PairPath M), b.IsFraming (endOperator P π α)
      (orientationSections e) (orientationSections e) (evalForms M) := by
  set s : ℝ → ℝ := fun t => Real.smoothTransition (-t)
  have hs0 : ∀ t, 0 ≤ t → s t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 ht)
  have hs1 : ∀ t, t ≤ -1 → s t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (le_neg.1 ht)
  have hs : ∀ j, IsBddSmooth j s := isBddSmooth_of_eventually_const (p := 1) (q := 0)
    (Real.smoothTransition.contDiff.comp contDiff_neg) (fun t ht => hs1 t ht.le)
    fun t ht => hs0 t (zero_le_one.trans ht.le)
  have hdiff : ∃ B, IsZeroOrderPath hA (fun _ => hessianEnd P π hA - hessianEnd P π hA) B := by
    obtain ⟨_, hI⟩ := (isJetBounded_pairIEnd (e := e)).exists_isZeroOrderPath hA
    obtain ⟨B, hB⟩ := hI.exists_smul (s := fun _ => (0 : ℝ)) fun j =>
      isBddSmooth_of_eventually_const contDiff_const (fun _ _ => rfl) (fun _ _ => rfl) j
    exact ⟨B, by convert hB using 1; simp⟩
  obtain ⟨B, hB⟩ := exists_isZeroOrderPath_deformed P π (fun _ => hA) hdiff hs
  have hD := pathOperator_eq_deformedTerm P π hA (A := fun _ => α) (fun _ => hA) s
  obtain ⟨γp, hγp, hgp⟩ := exists_isEndGap_constant P π hA
  obtain ⟨Bc, I, -, hBc, hgap⟩ := exists_isEndGap_complexEnd P π hA hA
  obtain ⟨γ, hγ, hle⟩ := exists_gap_eigenvalues
    (solvableOperator_complexPart_hessianEnd P π hA).toRegularOperator
  have hBp : ∀ t, 0 ≤ t → B t = -(isJetBounded_gradientDerivEnd P π hA).extension := fun t ht =>
    ContinuousLinearMap.coeFn_injective (eq_of_forall_coe (by fun_prop) (by fun_prop) fun u => by
      rw [hB.apply_coe, neg_apply, IsJetBounded.extension_coe, ← Completion.coe_neg]
      congr 1
      simp [deformedTerm, hessianEnd, hs0 t ht])
  have hBm : ∀ t, t ≤ -1 → B t = Bc := fun t ht =>
    ContinuousLinearMap.coeFn_injective (eq_of_forall_coe (by fun_prop) (by fun_prop) fun u => by
      rw [hB.apply_coe, hBc]
      simp only [deformedTerm, hs1 t ht, one_smul, LinearMap.add_apply, LinearMap.sub_apply]
      congr 1
      abel)
  obtain ⟨hmaps, hker, hcok⟩ := hB.exists_finite_orientation (D := endOperator P π α) (κ := 1)
    (C := (‖B‖ + ‖Bc‖) * Real.exp 1) (Bp := -(isJetBounded_gradientDerivEnd P π hA).extension)
    (Bm := Bc) (fun u t => hD u t) one_pos (fun t ht => by
      rw [hBp t ht, sub_self, ContinuousLinearMap.opNorm_zero]
      positivity)
    (fun t ht => by
      rcases le_or_gt t (-1) with h | h
      · rw [hBm t h, sub_self, ContinuousLinearMap.opNorm_zero]
        positivity
      · refine ((norm_sub_le _ _).trans (add_le_add (B.norm_coe_le_norm t) le_rfl)).trans ?_
        rw [mul_assoc, ← Real.exp_add]
        exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by linarith)))
    (hgp γp ⟨hγp, le_rfl⟩).1 (γm := γ)
    (hgap γ γ hγ fun ν u h h0 => by
      rw [show -ν - γ = -(ν + γ) by ring, abs_neg]
      exact (hle ν u h h0).2)
  obtain ⟨b, hb⟩ := Cylinder.exists_isFraming
    (isLinearMap_pathOperator (fun _ => hA) s orientationSubmodule_le_smoothPaths) hmaps hker
    hcok (fun q hq => isLinearMap_evalForms _ hq) fun u _ hq => eq_zero_of_evalForms hq
  exact ⟨b, by rw [coe_orientationSubmodule] at hb; exact hb⟩

variable {P π}

/-- **Orientation data with given representatives.** -/
theorem exists_orientationData_rep
    (R : IrreducibleCriticalClass P π → IrreducibleCriticalPoint P π)
    (hR : ∀ a, IrreducibleCriticalClass.mk (R a) = a) :
    ∃ d : OrientationData P π, ∀ a, d.rep a = (R a).1 := by
  choose b hb using fun a => exists_isFraming_endOperator_of_isConnection P π (R a).2.1.1
  exact ⟨{ representative := fun a => ⟨(R a).1, R a, rfl, hR a⟩
           orientation := fun a => ⟨b a, hb a⟩ }, fun _ => rfl⟩

end GaugeAnalysis

end
