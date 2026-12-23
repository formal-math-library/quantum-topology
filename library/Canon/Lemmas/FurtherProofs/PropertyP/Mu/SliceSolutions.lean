/-
Solutions with insertions near a connection.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.ApproximateCount

/-!
# Solutions with insertions in a slice

Let there be exactly one small form in the slice of a connection which solves the equation and the
conditions of insertions.  Then this form gives all solutions with insertions which are close to the
connection modulo gauge transformations.

## Main result

* `FurtherProofs.PropertyP.exists_insertion_of_slice`: the solution with insertions.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {P : Perturbation (I := I) e q} {A₀ A : Fin 4 → M → ℍ[ℝ]} [BoundarylessManifold I M]
  {ι κ Φ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  {C : Insertions e G ι κ Φ} [SigmaCompactSpace M] [T2Space M] [Fintype G] {K₀ : ℝ≥0}
  {ψ : (ι → ℍ[ℝ]) → ι → M}

/-- **The solution with insertions near a connection.** -/
theorem exists_insertion_of_slice (ht : IsTwist e q) (hK₀ : IsEmbedded he q K₀)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) {N : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) {τ : M → ℝ} (hτ : IsExhaustion e τ)
    {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K)
    (hA : IsConnection I q A) (hnear : IsNear e A A₀)
    (hE : Integrable (energyDensity he A) (frameVolume e))
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) {T η : ℝ≥0}
    (hT : IsSliceBound he P A T) (hCT : K₀ ≤ T) (hη : 0 < η) (hC : C.IsAdmissible P)
    (hψ : ∀ v, ‖v‖ ≤ η → ∀ i, ψ v i ∈ C.domain i)
    (hF : MemLp (selfDualForm (selfDualCurvature he A + P.toFun A)) 2 (frameVolume e))
    (hε : eLpNorm (selfDualForm (selfDualCurvature he A + P.toFun A)) 2 (frameVolume e) ≤
      sliceRadius T η)
    (hreg : ∀ J : TwistedJets (twistForm q) imaginaryForms he, ‖J‖ ≤ η →
      sliceMap P ht hA hm hK₀ hd J = -errorForm ht hA hF →
        ∃ w, IsSmoothJet J w ∧ ∃ K, ∀ x, ‖w x‖ ≤ K)
    (hex : ∃ z : TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ]), ‖z‖ ≤ η ∧
      sliceMap P ht hA hm hK₀ hd z.1 = -errorForm ht hA hF ∧
      (∀ w, IsSmoothJet z.1 w → C.value q (A + components w) (ψ z.2) = 0) ∧
      ∀ z' : TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ]), ‖z'‖ ≤ η →
        sliceMap P ht hA hm hK₀ hd z'.1 = -errorForm ht hA hF →
        (∀ w, IsSmoothJet z'.1 w → C.value q (A + components w) (ψ z'.2) = 0) → z' = z) :
    ∃ (J : TwistedJets (twistForm q) imaginaryForms he) (w : M → FormSpace) (v : ι → ℍ[ℝ]),
      (IsSmoothJet J w ∧ ‖J‖ ≤ η ∧ ‖v‖ ≤ η ∧ sliceEquation he P A w = 0 ∧
        (A + components w, ψ v) ∈ insertionsNear he P C A₀) ∧
      ∀ y ∈ insertionsNear he P C A₀, ∀ B v', IsGaugeEquivalent e q y.1 B → ‖v'‖ ≤ η →
        y.2 = ψ v' → eLpNorm (toForm (B - A)) 2 (frameVolume e) ≤ sliceRadius T η →
        eLpNorm (toForm (B - A)) 4 (frameVolume e) ≤ sliceRadius T η →
        IsGaugeEquivalent e q y.1 (A + components w) ∧ y.2 = ψ v := by
  choose! w hw hwb using hreg
  obtain ⟨z, hz, hzS, hz0, hzu⟩ := hex
  have hz1 := (norm_fst_le z).trans hz
  have hzw := hw _ hz1 hzS
  have hzw0 := hzw.sliceEquation_eq_zero ht hA hm hK₀ hd hF hzS
  have hBnear : IsNear e (A + components (w z.1)) A₀ := by
    have h1 : toForm (A + components (w z.1) - A) = w z.1 := by
      rw [add_sub_cancel_left]
      rfl
    refine IsNear.trans ⟨?_, ?_⟩ hnear
    · rw [h1]
      refine ⟨hzw.contMDiff.continuous.aestronglyMeasurable, hzw.eLpNorm_two_le.trans_lt ?_⟩
      exact enorm_lt_top
    · rw [h1]
      exact hwb _ hz1 hzS
  refine ⟨z.1, w z.1, z.2, ⟨hzw, hz1, (norm_snd_le z).trans hz, hzw0, ⟨?_, hBnear⟩,
    hψ _ ((norm_snd_le z).trans hz), hz0 _ hzw⟩, fun y hy _ v ⟨u, hu, h1⟩ hv hyv h2 h4 => ?_⟩
  · obtain ⟨K, hK⟩ := hnear.exists_norm_le_of_bounded hA₀
    exact hzw.isSolution_add hA hK₀ hE hN hK hzw0
  subst h1
  have hB := hy.1.1.gaugeTransform hu ht
  obtain ⟨J, b, u', hJ, hJb, hbu, -, hJS⟩ := hT.exists_sliceMap_eq ht hχ hτ hA hm hK₀ hCT hd hη hε
    hB.isLimitSolution (isWeakTransform_toForm he hB.isConnection hA
      (h2.trans_lt ENNReal.coe_lt_top)) h2 h4
  have hJS' : sliceMap P ht hA hm hK₀ hd J = -errorForm ht hA hF := by
    refine Subtype.ext (Lp.ext (hJS.trans ?_))
    filter_upwards [Lp.coeFn_neg hF.toLp, hF.coeFn_toLp] with x h2 h3
    exact (h2.trans (congrArg Neg.neg h3)).symm
  have hJw := hw J hJ hJS'
  have h5 : IsGaugeEquivalent e q y.1 (A + components (w J)) := by
    refine .trans ⟨u, hu, rfl⟩ (hbu.isGaugeEquivalent ht hB.isConnection hA hJw.contMDiff
      (hJb.symm.trans ?_))
    filter_upwards [hJw.ae_eq] with x hx
    rw [hx]
  have h6 : (J, v) = z := hzu (J, v) (norm_prod_le_iff.2 ⟨hJ, hv⟩) hJS' fun w' hw' => by
    obtain ⟨g, hg, hgA⟩ := h5
    rw [hw'.eq hJw, ← hgA, ← hyv, hC.value_gaugeTransform ht he hy.1.1.isConnection hg, hy.2.2,
      map_zero]
  rw [← h6]
  exact ⟨h5, hyv⟩

end FurtherProofs.PropertyP
