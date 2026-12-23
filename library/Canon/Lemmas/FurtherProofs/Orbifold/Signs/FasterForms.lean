/-
Slow paths of pairs over an orbifold which decay faster, as forms over the cylinder.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CylindricalAfter
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SobolevEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OntoAlong
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlowOperators

/-!
# Faster paths as forms over the cylinder

Slow paths of pairs over a closed three-orbifold which decay faster than a weight decay
exponentially at both ends after this weight.  So they are one-forms over the cylinder which decay
exponentially.

## Main results

* `FurtherProofs.Orbifold.exp_smul_mem_weightedPaths`: an exponential factor changes the rates.
* `FurtherProofs.Orbifold.exists_decayingForm`: decaying paths of pairs as forms.
* `FurtherProofs.Orbifold.SlowOperators.isDecayingPath`: **faster paths decay after the weight.**
* `FurtherProofs.Orbifold.SlowOperators.exists_toPairs_symm_value`,
  `FurtherProofs.Orbifold.SlowOperators.exists_fasterForm`: faster paths as forms.
-/

open scoped Manifold ContDiff Topology
open Filter Set MeasureTheory UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open InstantonKnot (fasterPart fasterPart_le hasRates_mul imaginaryPair isDirac_neg weightedPaths
  weightedPaths_mono)

/-- An exponential factor changes the rates of a path. -/
theorem exp_smul_mem_weightedPaths {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : Module.End ℝ S} {hT : SolvableOperator T} {a b : ℝ} {p : ℝ → S}
    (hp : p ∈ weightedPaths hT a b) (c : ℝ) :
    (fun t => Real.exp (c * t) • p t) ∈ weightedPaths hT (a - c) (b - c) := fun n j => by
  have h0 {t : ℝ} (ht : 1 ≤ |t|) : Real.exp (c * t - weightExponent c c t) = 1 := by
    rw [Real.exp_eq_one_iff, weightExponent]
    rcases le_abs'.1 ht with h | h
    · rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith)]
      ring
    · rw [Real.smoothTransition.one_of_one_le h,
        Real.smoothTransition.zero_of_nonpos (by linarith)]
      ring
  have h1 : IsBddSmooth j fun t => Real.exp (c * t - weightExponent c c t) :=
    isBddSmooth_of_eventually_const (p := 1) (q := 1)
      ((contDiff_const.mul contDiff_id).sub (contDiff_weightExponent c c)).exp
      (fun t ht => h0 (le_abs'.2 (.inl ht.le))) (fun t ht => h0 (le_abs'.2 (.inr ht.le))) j
  refine Eq.mp (congrArg _ (funext fun t => ?_)) (h1.bilinear (hp n j) (.lsmul ℝ ℝ))
  have h3 := weightExponent_add (a - c) (b - c) c c t
  rw [sub_add_cancel, sub_add_cancel] at h3
  simp only [ContinuousLinearMap.lsmul_apply, ← map_smul, smul_smul, ← Real.exp_add, h3]
  ring_nf

variable {N : SliceDatum (𝓡 3)}

/-- **Decaying paths of pairs** are decaying forms over the cylinder. -/
theorem exists_decayingForm {q : ℝ → SmoothSection N.bundle.imaginaryPairs}
    (hq : N.bundle.imaginaryPairs.IsDecayingPath fun t => q t) : ∃ w : N.cylinder.decayingForms,
      (∀ p, w.1 p = InstantonKnot.toForm (imaginaryPair.symm (q p.1 p.2))) ∧
      N.bundle.imaginaryPairs.sliceEquiv (N.bundle.imaginaryPairs.cylinder.jetValue
        (N.bundle.toPairJets (N.cylinder.formJet w))) =ᵐ[volume] fun t => (q t : Completion _) := by
  obtain ⟨hs, δ, hδ, h⟩ := hq
  have hL := IsParallel.symm N.bundle.isParallel_imaginaryPair
  have h1 := hL.isSmooth hs
  refine ⟨⟨_, QuaternionBundle.isConnection_toForm h1, δ, hδ, fun m => ?_⟩, fun _ => rfl, ?_⟩
  · obtain ⟨C, hC⟩ := h m
    refine ⟨C, fun p => (QuaternionBundle.isParallel_toForm.orderSize_le
      (fun v => (InstantonKnot.toForm.norm_map v).le) m h1 p).trans ((hL.orderSize_le
        (fun v => (imaginaryPair.symm.norm_map v).le) m hs p).trans ((hC p).trans ?_))⟩
    have h2 : N.cylinder.time p ≤ |p.1| := (le_max_right _ _).trans
      ((N.max_time_cylinder p).trans_le (max_le (abs_nonneg _) (by linarith)))
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    nlinarith
  · refine (hs.coeFn_sliceEquiv ?_).trans (.of_forall fun t => rfl)
    refine (QuaternionBundle.isJet_toPairJets
      (QuaternionBundle.Ends.isJet_formJet _)).fst_ae_eq.trans (.of_forall fun p => ?_)
    exact (congrArg imaginaryPair (InstantonKnot.imaginaryPart_toForm _)).trans
      (imaginaryPair.apply_symm_apply _)

variable {v : N.UnitForm} {hv : v.IsSmooth} {X : Type*} [AddCommGroup X] [Module ℝ X]
  (𝒮 : SlowOperators hv X) {η : ℝ}

namespace SlowOperators

/-- **Faster paths** decay after the weight. -/
theorem isDecayingPath (hη : 0 < η) (u : fasterPart N.solvableOperator 𝒮.path η) :
    N.bundle.imaginaryPairs.IsDecayingPath fun t x =>
      (Real.exp (η * t) • 𝒮.path ⟨u, fasterPart_le u.2⟩ t) x := by
  obtain ⟨_, _, hd⟩ := QuaternionBundle.exists_isDirac_hessian N.bundle.isConnection_zero.1
  obtain ⟨w, hw, r, hr, h⟩ := u.2
  have h1 : (⟨u, fasterPart_le u.2⟩ : 𝒮.space) = w := Subtype.ext hw.symm
  refine (MetricBundle.isDecayingPath_iff (isDirac_neg hd)).2
    ⟨⟨min (η / 2) (r - η), lt_min (half_pos hη) (sub_pos.2 hr)⟩, ?_⟩
  rw [h1]
  refine weightedPaths_mono ?_ ?_ (exp_smul_mem_weightedPaths (h (η / 2) (half_pos hη)) η)
  · have h2 := min_le_left (η / 2) (r - η)
    linarith
  · exact min_le_right _ _

/-- **Faster paths** are square integrable forms over the cylinder after the weight. -/
theorem exists_toPairs_symm_value (hη : 0 < η) (u : fasterPart N.solvableOperator 𝒮.path η) :
    ∃ w : N.cylinder.decayingForms, (∀ p, w.1 p = InstantonKnot.toForm (imaginaryPair.symm
      ((Real.exp (η * p.1) • 𝒮.path ⟨u, fasterPart_le u.2⟩ p.1) p.2))) ∧
        (toPairs N.frame).symm ((𝒮.fasterSpaces hη).value u) =
          N.bundle.cylinder.imaginaryForms.jetValue (N.cylinder.formJet w) := by
  refine (exists_decayingForm (𝒮.isDecayingPath hη u)).imp fun w hw =>
    ⟨hw.1, (ContinuousLinearEquiv.symm_apply_eq _).2 ?_⟩
  rw [← QuaternionBundle.jetValue_toPairJets]
  refine N.bundle.imaginaryPairs.sliceEquiv.injective (Lp.ext (EventuallyEq.trans ?_ hw.2.symm))
  exact ((IsSlowSpace.isSquareSpace ((𝒮.isSlowSpace N.solvableOperator).faster hη.le) hη
    (hasRates_mul η)).coeFn_sliceEquiv_value (hasRates_mul η).contDiff u).trans
      (.of_forall fun t => (Completion.coe_smul _ _).symm)

/-- **Faster paths** are forms over the cylinder after the weight. -/
theorem exists_fasterForm (hη : 0 < η) (u : fasterPart N.solvableOperator 𝒮.path η)
    {J : N.bundle.imaginaryPairs.cylinder.jets}
    (hJ : (𝒮.fasterSpaces hη).incl J = (𝒮.fasterSpaces hη).value u) :
    ∃ w : N.cylinder.decayingForms, (∀ p, w.1 p = InstantonKnot.toForm (imaginaryPair.symm
      ((Real.exp (η * p.1) • 𝒮.path ⟨u, fasterPart_le u.2⟩ p.1) p.2))) ∧
        N.cylinder.formJet w = N.bundle.toPairJets.symm J := by
  refine (𝒮.exists_toPairs_symm_value hη u).imp fun w hw => ⟨hw.1, ?_⟩
  have h1 : N.bundle.imaginaryPairs.cylinder.jetValue (N.bundle.toPairJets (N.cylinder.formJet w)) =
      (𝒮.fasterSpaces hη).value u := (QuaternionBundle.jetValue_toPairJets _).trans <|
    (congrArg (toPairs N.frame) hw.2.symm).trans ((toPairs N.frame).apply_symm_apply _)
  exact (ContinuousLinearEquiv.eq_symm_apply _).2
    (N.bundle.imaginaryPairs.cylinder.injective_jetValue (h1.trans hJ.symm))

end SlowOperators

end FurtherProofs.Orbifold
