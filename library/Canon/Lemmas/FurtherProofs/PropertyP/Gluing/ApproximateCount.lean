/-
The number of solutions from approximate solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.NearSolution

/-!
# The number of solutions from approximate solutions

Let finitely many connections solve the perturbed equation of anti-self-duality up to small errors,
with invertible linearised equations and with common constants.  If every solution is close to one
of them modulo gauge transformations, and if they are not close to each other, then the number of
solutions is the sum of the signs of their linearised equations.

## Main result

* `FurtherProofs.PropertyP.solutionCount_eq_sum_complexSign`: the number.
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
  {P : Perturbation (I := I) e q} {A₀ : Fin 4 → M → ℍ[ℝ]} [BoundarylessManifold I M]
  [SigmaCompactSpace M] [T2Space M] [Fintype G]

/-- **The number of solutions from approximate solutions.** -/
theorem solutionCount_eq_sum_complexSign {ι : Type*} [Fintype ι] {A : ι → Fin 4 → M → ℍ[ℝ]}
    (ht : IsTwist e q) {s : M → ℍ[ℝ]} (hs : IsComplexField he G s) {C : ℝ≥0}
    (hC : IsEmbedded he q C) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    (hP : P.HasCompactDomain) {N : ℝ} (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    {τ : M → ℝ} (hτ : IsExhaustion e τ) {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ)
    (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K) (hA : ∀ k, IsConnection I q (A k))
    (hnear : ∀ k, IsNear e (A k) A₀)
    (hE : ∀ k, Integrable (energyDensity he (A k)) (frameVolume e))
    (hm : ∀ k, MemLp (deformationPotential he (A k)) ∞ (frameVolume e)) {T η κ : ℝ≥0}
    (hT : ∀ k, IsSliceBound he P (A k) T) (hCT : C ≤ T) (hη : 0 < η)
    {L : ι → TwistedJets (twistForm q) imaginaryForms he ≃L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hL : ∀ k, sliceDeriv P ht (hA k) (hm k) hC hd 0 = L k) {c : ℝ≥0} (hc : 0 < c)
    (hLc : ∀ k w, ‖(L k).symm w‖ ≤ c * ‖w‖) (hη' : 4 * (c * sliceBound P C * η) ≤ 1)
    (hκ : ∀ k, eLpNorm (selfDualForm (selfDualCurvature he (A k) + P.toFun (A k))) 2
      (frameVolume e) ≤ κ) (hκr : κ ≤ sliceRadius T η) (hκη : 2 * (c * κ) ≤ η)
    (hreg : ∀ k J, ‖J‖ ≤ η → (sliceMap P ht (hA k) (hm k) hC hd J).1 =ᵐ[frameVolume e]
      (fun x => -selfDualForm (selfDualCurvature he (A k) + P.toFun (A k)) x) →
        ∃ w, IsSmoothJet J w ∧ ∃ K, ∀ x, ‖w x‖ ≤ K)
    (hclose : ∀ B, IsSolution he P B → IsNear e B A₀ → ∃ k B', IsGaugeEquivalent e q B B' ∧
      eLpNorm (toForm (B' - A k)) 2 (frameVolume e) ≤ sliceRadius T η ∧
      eLpNorm (toForm (B' - A k)) 4 (frameVolume e) ≤ sliceRadius T η)
    (hsep : ∀ k l, k ≠ l → ∀ u ∈ gaugeGroup I q,
      (4 * (c * κ) : ℝ≥0) < eLpNorm (toForm (gaugeTransform e u (A k) - A l)) 2 (frameVolume e)) :
    solutionCount P A₀ ht hs = ∑ k, complexSign (leftJets ht hs) (leftLp q hs)
      (sliceDeriv P ht (hA k) (hm k) hC hd 0) := by
  have hF : ∀ k, MemLp (selfDualForm (selfDualCurvature he (A k) + P.toFun (A k))) 2
      (frameVolume e) := fun k => (hA k).memLp_selfDualForm (hκ k)
  have hFκ : ∀ k, 2 * (c * ‖errorForm ht (hA k) (hF k)‖) ≤ 2 * (c * κ) := fun k => by
    gcongr
    exact norm_errorForm_le ht (hA k) (hF k) (hκ k)
  -- the solutions near the approximate ones
  have h1 : ∀ k, ∃ J w, ‖J‖ ≤ 2 * (c * κ) ∧ IsSmoothJet J w ∧ (∃ K, ∀ x, ‖w x‖ ≤ K) ∧
      sliceEquation he P (A k) w = 0 ∧ InjOn (sliceMap P ht (hA k) (hm k) hC hd) {J | ‖J‖ ≤ η} :=
    fun k => by
      obtain ⟨hinj, J, hJ, h⟩ := exists_sliceMap_eq_neg_errorForm ht (hA k) (hm k) hC hd (hL k)
        c.coe_nonneg (hLc k) (by exact_mod_cast hη') (hF k)
        ((hFκ k).trans (by exact_mod_cast hκη))
      have hJs : (sliceMap P ht (hA k) (hm k) hC hd J).1 =ᵐ[frameVolume e] fun x =>
          -selfDualForm (selfDualCurvature he (A k) + P.toFun (A k)) x := by
        have h1 : (sliceMap P ht (hA k) (hm k) hC hd J).1 = -(hF k).toLp := congrArg Subtype.val h
        rw [h1]
        filter_upwards [Lp.coeFn_neg (hF k).toLp, (hF k).coeFn_toLp] with x h2 h3
        rw [h2, Pi.neg_apply, h3]
      obtain ⟨w, hw, hwb⟩ := hreg k J ((hJ.trans (hFκ k)).trans (by exact_mod_cast hκη)) hJs
      exact ⟨J, w, hJ.trans (hFκ k), hw, hwb,
        hw.sliceEquation_eq_zero ht (hA k) (hm k) hC hd (hF k) h, hinj⟩
  choose J w hJ hw hwb hsol hinj using h1
  have hη1 : ∀ k, ‖J k‖ ≤ η := fun k => (hJ k).trans (by exact_mod_cast hκη)
  set B : ι → Fin 4 → M → ℍ[ℝ] := fun k => A k + components (w k)
  have hw2 : ∀ k, eLpNorm (w k) 2 (frameVolume e) ≤ (2 * (c * κ) : ℝ≥0) := fun k =>
    (hw k).eLpNorm_two_le.trans (by
      rw [enorm_eq_nnnorm]
      exact_mod_cast (hJ k : (‖J k‖₊ : ℝ) ≤ (2 * (c * κ) : ℝ≥0)))
  have hBA : ∀ k, toForm (B k - A k) = w k := fun k => by
    simp only [B, add_sub_cancel_left]
    rfl
  have hBnear : ∀ k, IsNear e (B k) A₀ := fun k => by
    refine IsNear.trans ⟨?_, ?_⟩ (hnear k)
    · rw [hBA]
      exact ⟨(hw k).contMDiff.continuous.aestronglyMeasurable,
        (hw2 k).trans_lt ENNReal.coe_lt_top⟩
    · rw [hBA]
      exact hwb k
  have hbdd : ∀ {A : Fin 4 → M → ℍ[ℝ]}, IsNear e A A₀ → ∃ K, ∀ i x, ‖A i x‖ ≤ K := fun h =>
    h.exists_norm_le_of_bounded hA₀
  have hBsol : ∀ k, IsSolution he P (B k) := fun k => by
    obtain ⟨K, hK⟩ := hbdd (hnear k)
    exact (hw k).isSolution_add (hA k) hC (hE k) hN
      hK (hsol k)
  have hsign : ∀ k, solutionSign P (B k) ht hs = complexSign (leftJets ht hs) (leftLp q hs)
      (sliceDeriv P ht (hA k) (hm k) hC hd 0) := fun k => by
    obtain ⟨K, hK⟩ := hbdd (hBnear k)
    refine (solutionSign_add ht (hA k) (hm k) hC hd (hw k) hτ hs hP
      (memLp_top_deformationPotential (fun i => (hBsol k).isConnection i |>.1.continuous)
        hN hK) (hL k)
      (NNReal.coe_pos.2 hc) (hLc k) ?_).2
    have h1 : (4 * (c * sliceBound P C * η) : ℝ) ≤ 1 := by exact_mod_cast hη'
    have h2 : (c : ℝ) * (sliceBound P C * ‖J k‖) ≤ c * (sliceBound P C * η) := by
      gcongr
      exact hη1 k
    linarith
  have hinjB : ∀ k l, IsGaugeEquivalent e q (B k) (B l) → k = l := fun k l ⟨u, hu, huB⟩ => by
    by_contra hkl
    refine (hsep k l hkl u hu).not_ge ?_
    have h1 : toForm (gaugeTransform e u (A k) - A l) =
        toForm (gaugeTransform e u (A k) - gaugeTransform e u (B k)) + toForm (B l - A l) := by
      rw [huB]
      funext x
      ext i : 1
      exact (sub_add_sub_cancel _ _ _).symm
    have h2 : eLpNorm (toForm (gaugeTransform e u (A k) - gaugeTransform e u (B k))) 2
        (frameVolume e) = eLpNorm (w k) 2 (frameVolume e) := by
      rw [← hBA k]
      refine eLpNorm_congr_norm_ae (ae_of_all _ fun x => ?_)
      rw [norm_toForm_gaugeTransform_sub hu.2.1, toForm_sub, toForm_sub, Pi.sub_apply, Pi.sub_apply,
        norm_sub_rev]
    have hc' : ∀ {A B : Fin 4 → M → ℍ[ℝ]}, IsConnection I q A → IsConnection I q B →
        AEStronglyMeasurable (toForm (A - B)) (frameVolume e) := fun hA hB =>
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
        ((hA.sub hB) i).1.continuous)).aestronglyMeasurable
    rw [h1]
    refine (eLpNorm_add_le (hc' ((hA k).gaugeTransform ht he hu)
      ((hBsol k).isConnection.gaugeTransform ht he hu)) (hc' (hBsol l).isConnection (hA l))
      one_le_two).trans ?_
    rw [h2, hBA]
    refine (add_le_add (hw2 k) (hw2 l)).trans_eq ?_
    rw [← ENNReal.coe_add]
    congr 1
    ring
  rw [solutionCount_eq_sum ht hs hC hd hP hN hτ hA₀ (R := Finset.univ) (f := B)
    (fun k _ => ⟨hBsol k, hBnear k⟩) fun A' hA' => ?_]
  · exact Finset.sum_congr rfl fun k _ => hsign k
  · obtain ⟨k, B', hB', h2, h4⟩ := hclose A' hA'.1 hA'.2
    have h5 : IsGaugeEquivalent e q A' (B k) := by
      obtain ⟨u, hu, rfl⟩ := hB'
      exact .trans ⟨u, hu, rfl⟩ ((hT k).isGaugeEquivalent ht hχ hτ (hA k) (hm k) hC hCT hd hη (hw k)
        (hη1 k) (hsol k) (hinj k) ((hκ k).trans (by exact_mod_cast hκr))
        (hA'.1.gaugeTransform hu ht) h2 h4)
    exact ⟨k, ⟨Finset.mem_univ k, h5⟩, fun l hl => hinjB _ _ (hl.2.symm.trans h5)⟩

end FurtherProofs.PropertyP
