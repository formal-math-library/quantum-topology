/-
Integrals of expressions in smoothing operators over compact sets of parameters: bounds.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Expression
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Superposition

/-!
# Integrals of expressions

We integrate an expression in smoothing operators over a compact set of its parameters, for any
measure.  The integral is bounded in the Sobolev spaces of paths, and so are its differences.

## Main results

* `FurtherProofs.MonopoleKnot.IsExpression.exists_setIntegral_le`: the bound.
* `FurtherProofs.MonopoleKnot.IsExpression.exists_setIntegral_sub_le`: the bound of differences.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.IsExpression

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  [MeasurableSpace L] [BorelSpace L] {m : Measure L} [IsFiniteMeasureOnCompacts m] {K : Set L}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
  {S : Finset ℕ} {F : L → (ℕ → Y → W) → Y → W} {ρ : Measure (ℝ × Y)} [IsFiniteMeasure ρ]
  {D : Finset (Option (Fin 3))} {c j k : ℕ}
include he

omit [CompleteSpace W] [MeasurableSpace L] [BorelSpace L] in
/-- Expressions are smooth in their parameters and the parameters of the functions together. -/
theorem isSmoothFunctionFamily_prod (hF : IsExpression e S F) {z : P → ℕ → Y → W}
    (hz : ∀ i, IsSmoothFunctionFamily fun p => z p i) :
    IsSmoothFunctionFamily fun p : P × L => F p.2 (z p.1) :=
  hF.isSmoothFunctionFamily he contDiff_snd fun i => (hz i).comp_left contDiff_fst

/-- Integrals of expressions are smooth. -/
theorem isSmoothFunctionFamily_setIntegral (hF : IsExpression e S F) (hK : IsCompact K)
    {z : P → ℕ → Y → W} (hz : ∀ i, IsSmoothFunctionFamily fun p => z p i) :
    IsSmoothFunctionFamily fun p y => ∫ s in K, F s (z p) y ∂m :=
  MonopoleKnot.isSmoothFunctionFamily_setIntegral hK (u := fun s p => F s (z p))
    (hF.isSmoothFunctionFamily_prod he hz)

/-- **Integrals of expressions are bounded.** -/
theorem exists_setIntegral_le (hF : IsExpression e S F) (hK : IsCompact K)
    (hρ : IsScale e W ρ D c) (hjk : j ≤ k) (hck : c ≤ k) (R : ℝ≥0) (i₀ : ℕ) :
    ∃ C : ℝ≥0, ∀ z : ℕ → ℝ → Y → W, (∀ i, IsSmoothFunctionFamily (z i)) →
      pathSize e ρ D k (z 0) ≤ R →
      pathSize e ρ D (if i₀ ∈ S then j else k) (fun t y => ∫ s in K, F s (fun i => z i t) y ∂m) ≤
        C * ∏ i ∈ S, pathSize e ρ D (if i = i₀ then j else k) (z i) := by
  obtain ⟨C, hC⟩ := hF.exists_pathSize_le he hρ hK hjk hck R i₀
  have hm : ((m K).toNNReal : ℝ≥0∞) = m K := ENNReal.coe_toNNReal hK.measure_lt_top.ne
  refine ⟨(m K).toNNReal * (m K).toNNReal * C, fun z hz hR => ?_⟩
  refine (pathSize_setIntegral_le he hK _ (u := fun s t => F s fun i => z i t)
    (hF.isSmoothFunctionFamily_prod he (z := fun t i => z i t) hz)).trans ?_
  refine (mul_le_mul' le_rfl (setLIntegral_mono' hK.measurableSet fun s hs =>
    hC s hs z hz hR)).trans_eq ?_
  rw [lintegral_const, Measure.restrict_apply_univ]
  push_cast
  rw [hm]
  ring

/-- **Differences of integrals of expressions are bounded** by the difference `z i` of the
arguments. -/
theorem exists_setIntegral_sub_le (hF : IsExpression e S F) (hK : IsCompact K)
    (hρ : IsScale e W ρ D c) (hjk : j ≤ k) (hck : c ≤ k) (R : ℝ≥0) {i₀ i : ℕ} (hi : i ≠ 0)
    (hiS : i ∉ S) (hi₀ : i ≠ i₀) (h0 : 0 ∉ S) :
    ∃ C : ℝ≥0, ∀ z : ℕ → ℝ → Y → W, (∀ i, IsSmoothFunctionFamily (z i)) →
      pathSize e ρ D k (z 0) ≤ R → pathSize e ρ D k (z i) ≤ R →
      pathSize e ρ D (if i₀ ∈ S then j else k) (fun t y =>
        ∫ s in K, F s (Function.update (fun l => z l t) 0 fun y => z 0 t y + z i t y) y ∂m -
          ∫ s in K, F s (fun l => z l t) y ∂m) ≤
        C * (pathSize e ρ D k (z i) *
          ∏ l ∈ S, pathSize e ρ D (if l = i₀ then j else k) (z l)) := by
  obtain ⟨F', hF', hd⟩ := hF.exists_deriv he hi hiS
  obtain ⟨C₀, hC₀⟩ := exists_pathSize_clm_le (ρ := ρ) (D := D) he (isCompact_Icc (a := (0 : ℝ))
    (b := 1)) k (B := fun r (_ : Y) => r • ContinuousLinearMap.id ℝ W) (contMDiff_fst.smul
      contMDiff_const)
  obtain ⟨C, hC⟩ := hF'.exists_setIntegral_le he (m := m) hK hρ hjk hck (2 * (R + C₀ * R)) i₀
  refine ⟨C, fun z hz hR hR' => ?_⟩
  -- the path from one argument to the other
  set Z : ℝ → ℝ → ℕ → Y → W := fun r t =>
    Function.update (fun l => z l t) 0 fun y => z 0 t y + r • z i t y with hZ
  have hZ0 : ∀ r t, Z r t 0 = fun y => z 0 t y + r • z i t y := fun r t => Function.update_self ..
  have hZl : ∀ r t, ∀ l ≠ 0, Z r t l = z l t := fun r t l hl => Function.update_of_ne hl _ _
  have hZs : ∀ l, IsSmoothFunctionFamily fun p : ℝ × ℝ => Z p.2 p.1 l := fun l => by
    rcases eq_or_ne l 0 with rfl | hl
    · simp only [hZ0]
      exact ((hz 0).comp_left contDiff_fst).add (IsSmoothFunctionFamily.smul
        (f := fun (p : ℝ × ℝ) _ => p.2) (contDiff_snd.contMDiff.comp contMDiff_fst)
          ((hz i).comp_left contDiff_fst))
    · simp only [hZl _ _ l hl]
      exact (hz l).comp_left contDiff_fst
  have h1 := pathSize_sub_le (ρ := ρ) (D := D) he (if i₀ ∈ S then j else k)
    (u := fun r t y => ∫ s in K, F s (Z r t) y ∂m)
    (hF.isSmoothFunctionFamily_setIntegral he hK (z := fun p : ℝ × ℝ => Z p.2 p.1) hZs)
    (C := C * (pathSize e ρ D k (z i) * ∏ l ∈ S, pathSize e ρ D (if l = i₀ then j else k) (z l)))
    fun r hr => ?_
  · simpa [hZ] using h1
  -- the derivative along the path
  have h2 : ∀ t y, deriv (fun r => ∫ s in K, F s (Z r t) y ∂m) r =
      ∫ s in K, F' s (Z r t) y ∂m := fun t y => by
    have hs : IsSmoothFunctionFamily fun p : ℝ × L => F p.2 (Z p.1 t) :=
      hF.isSmoothFunctionFamily_prod he (z := fun r => Z r t) fun l =>
        (hZs l).comp_left (contDiff_const.prodMk contDiff_id)
    refine (congrFun (congrFun (pathDeriv_setIntegral (e := e) (m := m) hK (u := fun s r =>
      F s (Z r t)) hs none) r) y).trans (integral_congr_ae (ae_of_all _ fun s => ?_))
    have h3 := hd s (Z r t) (fun l => ((hZs l).comp_left (g := fun _ : ℝ => (t, r))
      contDiff_const).contMDiff 0) y
    have h4 : ∀ σ : ℝ, Function.update (Z r t) 0 (fun y => Z r t 0 y + σ • Z r t i y) =
        Z (r + σ) t := fun σ => by
      rw [hZ0, hZl _ _ i hi, hZ]
      simp only [Function.update_idem, add_assoc, ← add_smul]
    simp only [h4] at h3
    have h5 := deriv_comp_const_add (fun r => F s (Z r t) y) r 0
    rw [add_zero] at h5
    exact h5.symm.trans h3
  simp only [h2]
  have h5 := hC (fun l t => Z r t l) (fun l => (hZs l).comp_left (g := fun t : ℝ => (t, r))
    (contDiff_id.prodMk contDiff_const)) ?_
  · have h6 : i₀ ∈ insert i S ↔ i₀ ∈ S := by simp [hi₀.symm]
    simp only [h6] at h5
    refine h5.trans_eq ?_
    rw [Finset.prod_insert hiS, if_neg hi₀]
    simp only [hZl _ _ i hi]
    refine congrArg _ (congrArg _ (Finset.prod_congr rfl fun l hl => ?_))
    simp only [hZl _ _ l fun h => h0 (h ▸ hl)]
  · simp only [hZ0]
    push_cast
    refine (pathSize_add_le he k (hz 0) (v := fun t y => r • z i t y) ?_).trans ?_
    · exact IsSmoothFunctionFamily.smul (f := fun _ _ => r) contMDiff_const (hz i)
    · gcongr
      exact (hC₀ r hr (z i) (hz i)).trans (by gcongr)

end FurtherProofs.MonopoleKnot.IsExpression
