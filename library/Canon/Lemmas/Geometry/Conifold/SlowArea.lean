/-
Forms of the resolved conifold whose discrepancy grows, but more slowly than the cone form.
-/
import Canon.Lemmas.Geometry.Conifold.StandardForm
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Area forms that grow more slowly than the cone form

A form of the resolved conifold may be asymptotic to the cone form although its discrepancy is not
bounded in the symplectisation coordinate: it only has to grow more slowly than the cone form, by
some exponential rate.  The examples are the standard forms with the power `r < 1` of `c + |W|²` as
the coefficient of the area form of the line, `|W|²` the squared norm of the fibre coordinates and
`c ≥ 0`.  For `c > 0` such a form is smooth, and its discrepancy does not vanish near the zero
section: only its behaviour at infinity counts.

## Main results

* `pullback_conifoldDiscrepancy`: the discrepancy on the level `e^s`, moved to the unit cosphere
  bundle.
* `standardForm_add_rpow_isAsymptotic`, `standardForm_rpow_isAsymptotic`.
-/

namespace ConifoldTransition.ResolvedConifoldTest

noncomputable section

open scoped ContDiff
open Real

/-- The iterated derivatives of a smooth function in one of two variables are bounded on a product
of compact sets. -/
theorem exists_norm_iteratedFDeriv_slice_le {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : ℝ × E → G} {U : Set (ℝ × E)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) {T : Set ℝ} {K : Set E} (hT : IsCompact T) (hK : IsCompact K)
    (hTK : T ×ˢ K ⊆ U) (k : ℕ) :
    ∃ C, ∀ u ∈ T, ∀ a ∈ K, ‖iteratedFDeriv ℝ k (fun y => F (u, y)) a‖ ≤ C := by
  have hk : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  obtain ⟨C, hC⟩ := (hT.prod hK).exists_bound_of_continuousOn
    ((hF.continuousOn_iteratedFDerivWithin hk hU.uniqueDiffOn).mono hTK)
  refine ⟨C, fun u hu a ha => ?_⟩
  have hua : (u, a) ∈ U := hTK ⟨hu, ha⟩
  have hV : IsOpen {z | (u, 0) + z ∈ U} := hU.preimage (by fun_prop)
  have hW := hV.preimage (ContinuousLinearMap.inr ℝ ℝ E).continuous
  have h := (ContinuousLinearMap.inr ℝ ℝ E).iteratedFDerivWithin_comp_right
    (f := fun z => F ((u, 0) + z)) (s := {z | (u, 0) + z ∈ U}) (x := a) (i := k)
    (hF.comp (contDiff_const.add contDiff_id).contDiffOn fun _ hz => hz) hV.uniqueDiffOn
    hW.uniqueDiffOn (by simpa using hua) hk
  rw [iteratedFDerivWithin_of_isOpen k hW (by simpa using hua),
    iteratedFDerivWithin_of_isOpen k hV (by simpa using hua), iteratedFDeriv_comp_add_left] at h
  have e : (fun z => F ((u, 0) + z)) ∘ ContinuousLinearMap.inr ℝ ℝ E = fun y => F (u, y) := by
    funext y
    simp
  rw [← e, h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 := hC (u, a) ⟨hu, ha⟩
  rw [iteratedFDerivWithin_of_isOpen k hU hua] at h1
  have h2 : ∏ _i : Fin k, ‖ContinuousLinearMap.inr ℝ ℝ E‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => ContinuousLinearMap.norm_inr_le_one ..
  have h3 : ((u, 0) + ContinuousLinearMap.inr ℝ ℝ E a : ℝ × E) = (u, a) := by simp
  rw [h3]
  exact (mul_le_of_le_one_right (norm_nonneg _) h2).trans h1

/-- The discrepancy of a standard form whose coefficient is a function of the squared norm of the
fibre coordinates, moved by the Liouville flow from the level `e^s`. -/
theorem pullback_conifoldDiscrepancy (f : ℝ → ℝ) (s : ℝ)
    {y : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (hy : y ∈ regularSet) :
    pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy fun x =>
      standardForm (f (∑ i, ∑ j, Complex.normSq (x.2 i j))) x) y =
      f (4 * exp s * ‖(cotangentRetraction y).2‖) • linePart 1 y := by
  obtain ⟨hR, hflow⟩ := liouvilleFlow_regularSet s y
  have hf : ∑ i, ∑ j, Complex.normSq ((retractedMap (liouvilleFlow s y)).2 i j) =
      4 * exp s * ‖(cotangentRetraction y).2‖ := by
    rw [retractedMap, sum_normSq_conifoldMap (cotangentRetraction_mem (hflow hy).1)
      (hflow hy).2, hR, liouvilleFlow, norm_smul, norm_eq_abs, abs_exp, mul_assoc]
  have e : conifoldDiscrepancy (fun x =>
      standardForm (f (∑ i, ∑ j, Complex.normSq (x.2 i j))) x) (liouvilleFlow s y) =
      conifoldDiscrepancy (standardForm
        (f (∑ i, ∑ j, Complex.normSq ((retractedMap (liouvilleFlow s y)).2 i j))))
          (liouvilleFlow s y) := by
    unfold conifoldDiscrepancy pullbackTwoForm retractedMap
    rfl
  rw [← linePart_liouvilleFlow 1 s y hy]
  refine twoForm_ext fun u v => ?_
  simp only [pullbackTwoForm_apply, ContinuousAlternatingMap.smul_apply]
  rw [e, conifoldDiscrepancy_standardForm _ _ (hflow hy), hf]
  simp [linePart]

/-- The standard form whose coefficient of the area form of the line is the power `r` of `c ≥ 0`
plus the squared norm of the fibre coordinates is asymptotic to the cone form if `r < 1`, although
for `r > 0` its discrepancy is unbounded at infinity. -/
theorem standardForm_add_rpow_isAsymptotic {c r : ℝ} (hc : 0 ≤ c) (hr : r < 1) :
    IsAsymptoticToConeForm fun x =>
      standardForm ((c + ∑ i, ∑ j, Complex.normSq (x.2 i j)) ^ r) x := by
  refine ⟨1 - r, sub_pos.2 hr, fun k => ?_⟩
  let N (y : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) : ℝ :=
    4 * ‖(cotangentRetraction y).2‖
  have hN {y} (hy : y ∈ regularSet) : 0 < N y ∧ ContDiffAt ℝ ∞ N y :=
    ⟨mul_pos four_pos (norm_pos_iff.2 hy.2), contDiffAt_const.mul
      ((contDiffAt_snd.comp y (contDiffAt_cotangentRetraction hy.1)).norm ℝ hy.2)⟩
  let F (p : ℝ × (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))) :=
    (p.1 * c + N p.2) ^ r • linePart 1 p.2
  let U := Prod.snd ⁻¹' regularSet ∩ (fun p => p.1 * c + N p.2) ⁻¹' Set.Ioi 0
  have hU : IsOpen U := ContinuousOn.isOpen_inter_preimage (fun p hp =>
    ((continuousAt_fst.mul continuousAt_const).add (ContinuousAt.comp (hN hp).2.continuousAt
      continuousAt_snd)).continuousWithinAt) (isOpen_regularSet.preimage continuous_snd) isOpen_Ioi
  have hF : ContDiffOn ℝ ∞ F U := fun p hp =>
    ((((contDiffAt_fst.mul contDiffAt_const).add
      ((hN hp.1).2.comp p contDiffAt_snd)).rpow_const_of_ne hp.2.ne').smul
        ((contDiffAt_linePart 1 p.2 hp.1).comp p contDiffAt_snd)).contDiffWithinAt
  have hreg {a} (ha : a ∈ cotangentSphere) (hp : ‖a.2‖ = 1) : a ∈ regularSet :=
    mem_regularSet a ha fun h => by simp [h] at hp
  have hK : IsCompact {a | a ∈ cotangentSphere ∧ ‖a.2‖ = 1} := by
    refine ((isCompact_sphere 0 1).prod (isCompact_sphere 0 1)).of_isClosed_subset ?_
      fun a ha => ⟨by simpa using ha.1.1, by simpa using ha.2⟩
    exact ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hTK : Set.Icc (0 : ℝ) 1 ×ˢ {a | a ∈ cotangentSphere ∧ ‖a.2‖ = 1} ⊆ U := fun p hp =>
    ⟨hreg hp.2.1 hp.2.2, add_pos_of_nonneg_of_pos (mul_nonneg hp.1.1 hc)
      (hN (hreg hp.2.1 hp.2.2)).1⟩
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_slice_le hU hF isCompact_Icc hK hTK k
  refine ⟨C, fun s hs a ha hp => ?_⟩
  have heq : pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy fun x =>
      standardForm ((c + ∑ i, ∑ j, Complex.normSq (x.2 i j)) ^ r) x) =ᶠ[nhds a]
      exp (r * s) • fun y => F (exp (-s), y) := by
    filter_upwards [isOpen_regularSet.mem_nhds (hreg ha hp)] with y hy
    rw [pullback_conifoldDiscrepancy (fun t => (c + t) ^ r) s hy]
    have h : c + 4 * exp s * ‖(cotangentRetraction y).2‖ = exp s * (exp (-s) * c + N y) := by
      rw [mul_add, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
      simp only [N]
      ring
    rw [h, mul_rpow (exp_pos s).le (add_nonneg (mul_nonneg (exp_pos _).le hc) (hN hy).1.le),
      ← exp_mul, mul_comm s r, mul_smul]
    rfl
  have hs : exp (-s) ∈ Set.Icc (0 : ℝ) 1 := ⟨(exp_pos _).le, exp_le_one_iff.2 (neg_nonpos.2 hs)⟩
  have hsU : (exp (-s), a) ∈ U := hTK ⟨hs, ha, hp⟩
  have hsa : ContDiffAt ℝ k (fun y => F (exp (-s), y)) a :=
    ((hF.contDiffAt (hU.mem_nhds hsU)).comp a (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (by exact_mod_cast le_top)
  rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_const_smul_apply hsa, norm_smul,
    norm_eq_abs, abs_exp, sub_sub_cancel, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC _ hs a ⟨ha, hp⟩) (exp_pos _).le

/-- The standard form whose coefficient of the area form of the line is the power `r` of the
squared norm of the fibre coordinates is asymptotic to the cone form if `r < 1`, although for
`r > 0` its discrepancy is unbounded at infinity. -/
theorem standardForm_rpow_isAsymptotic {r : ℝ} (hr : r < 1) :
    IsAsymptoticToConeForm fun x =>
      standardForm ((∑ i, ∑ j, Complex.normSq (x.2 i j)) ^ r) x := by
  simpa using standardForm_add_rpow_isAsymptotic le_rfl hr

end

end ConifoldTransition.ResolvedConifoldTest
