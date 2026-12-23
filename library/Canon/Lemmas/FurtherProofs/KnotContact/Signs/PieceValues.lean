/-
Values of the solutions of problems with one end.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.EndInclusion
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Framings
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FamilyBounds
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Border
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Values

/-!
# Values of solutions

A problem with one end that is invertible in the weighted spaces has solutions whose values are
bounded by their right-hand sides, if these vanish far out.  The bounds depend on those of the
problem alone.

## Main results

* `ScaledHalfPlane.BorderedOperator.IsInvertible.norm_le`: solutions of the added equations.
* `KnotContact.EndProblem.IsPiece.reindex`: the order of the unknowns and equations.
* `KnotContact.EndProblem.IsPiece.exists_norm_le`: values of solutions.
-/

open MeasureTheory Set Filter Topology Bornology Asymptotics
open scoped ContDiff ENNReal

noncomputable section

namespace ScaledHalfPlane.BorderedOperator

open KnotContact (upperHalf)

variable {d N : ℕ} {U Q : Type*} [Fintype U] [Fintype Q] {P : BorderedOperator d U Q} {C M : ℝ}

/-- **Solutions** for which the added equations are zero are bounded by their right-hand sides. -/
theorem IsInvertible.norm_le (h : P.IsInvertible M) (hP : P.IsAdmissible N C)
    {ξ : sections P.marks P.weight P.boundary} {v : ℂ → Fin d → ℂ} {y : U → ℝ}
    (hv : ContinuousOn v (upperHalf \ P.marks))
    (hξ : (fun z => (ξ.1 z).1) =ᵐ[area P.marks P.weight] v)
    (h0 : ∀ i, ((P.form i).sum fun z ℓ => ℓ (v z)) = 0) {c : ℝ} (hc : 0 ≤ c)
    (hle : eLpNorm (fun z => operator P.marks P.weight P.boundary P.term ξ z +
      scale P.marks z • ∑ j, y j • P.vector j z) 4 (area P.marks P.weight) ≤ ENNReal.ofReal c) :
    ‖ξ‖ ≤ M * c := by
  obtain ⟨e, hM, he₁, he₂⟩ := h
  obtain ⟨-, E, -, hE, -⟩ := exists_border
    ⟨P.marks, P.weight, P.boundary, P.term, Fin.elim0, P.form⟩ hP.isMarking hP.isWeight
    (fun j => j.elim0) hP.form_mem
  let T : sections P.marks P.weight P.boundary →L[ℝ] (Q → ℝ) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (e.toContinuousLinearMap.comp (.inl ℝ _ _))
  have hT : T = E := sections_ext fun v hv ξ hξ => funext fun i => (he₂ v hv ξ hξ 0 i).trans
    (hE ξ v (hv.contDiffOn.continuousOn.mono sdiff_subset)
      (hξ.mono fun z hz => congrArg Prod.fst hz) i).symm
  have h1 : (e (0, y)).2 = 0 := funext fun i => by
    rw [he₂ 0 isTest_zero 0 ?_ y i]
    · simp
    · filter_upwards [Lp.coeFn_zero ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4
        (area P.marks P.weight)] with z hz
      exact hz.trans (by simp [jet, Prod.zero_eq_mk])
  have h2 : (e (ξ, y)).2 = 0 := by
    have h3 : e (ξ, y) = e (ξ, 0) + e (0, y) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have h4 : (e (ξ, 0)).2 = E ξ := congrFun (congrArg DFunLike.coe hT) ξ
    rw [h3, Prod.snd_add, h1, add_zero, h4]
    exact funext fun i => (hE ξ v hv hξ i).trans (h0 i)
  have h3 : ‖(e (ξ, y)).1‖ ≤ c := by
    rw [Lp.norm_def, eLpNorm_congr_ae (he₁ (ξ, y))]
    exact ENNReal.toReal_le_of_le_ofReal hc hle
  have h4 := (e.symm : Lp (Fin d → ℂ) 4 (area P.marks P.weight) × (Q → ℝ) →L[ℝ]
      sections P.marks P.weight P.boundary × (U → ℝ)).le_of_opNorm_le hM (e (ξ, y))
  have h5 : ‖e (ξ, y)‖ = ‖(e (ξ, y)).1‖ := by
    rw [Prod.norm_def, h2, norm_zero, max_eq_left (norm_nonneg _)]
  have hM0 : 0 ≤ M := (ContinuousLinearMap.opNorm_nonneg _).trans hM
  refine (norm_fst_le (ξ, y)).trans ?_
  have h6 : (e.symm : Lp (Fin d → ℂ) 4 (area P.marks P.weight) × (Q → ℝ) →L[ℝ]
      sections P.marks P.weight P.boundary × (U → ℝ)) (e (ξ, y)) = (ξ, y) := e.symm_apply_apply _
  rw [h6, h5] at h4
  exact h4.trans (mul_le_mul_of_nonneg_left h3 hM0)

end ScaledHalfPlane.BorderedOperator

namespace KnotContact.EndProblem

open Gluing (endWeight)
open ScaledHalfPlane (BorderedOperator IsMarking IsWeight area scale jet)

variable {Z Z' : EndProblem} {r : Vec} {X : Finset ℂ} {N N' : ℕ} {A A' M M' δ : ℝ}

theorem IsPiece.mono (h : Z.IsPiece N A M δ) (hN : N ≤ N') (hA : A ≤ A') (hM : M ≤ M') :
    Z.IsPiece N' A' M' δ :=
  let ⟨hu, hq, X, f, a, b, hX, hF, ha, hb, hi, hf, hfZ, hadm, hinv⟩ := h
  ⟨hu.trans hN, hq.trans hN, X, f, a, b, fun x hx => ⟨(hX x hx).1, (hX x hx).2.trans hA⟩,
    hF.mono hA, ha, hb, fun j z hz hzA => hi j z hz (hA.trans hzA), fun i z hz => ⟨(hf i z hz).1,
      (hf i z hz).2.trans hA⟩, hfZ, hadm.mono hN hA, hinv.mono hM⟩

theorem IsPiece.exists_image_far (h : Z.IsPiece N A M δ) :
    ∃ R : ℝ, ∀ j, ∀ z ∈ upperHalf, R ≤ ‖z‖ → Z.image j z = 0 :=
  let ⟨_, _, _, _, _, _, _, _, _, _, hi, _⟩ := h
  ⟨A, hi⟩

theorem IsPiece.form_mem (h : Z.IsPiece N A M δ) (i : Fin Z.equations) :
    Z.form i ∈ discForms (Fin.elim0 : Fin 0 → ℝ) := by
  obtain ⟨-, -, X, f, a, b, -, -, -, -, -, hf, hfZ, -⟩ := h
  rw [funext (hfZ i)]
  exact sum_mem_discForms fun z hz => ⟨(hf i z hz).1, fun i => i.elim0⟩

/-- The order of the added unknowns and equations of a piece does not matter. -/
theorem IsPiece.reindex (h : Z.IsPiece N A M δ) (u : Fin Z'.unknowns ≃ Fin Z.unknowns)
    (q : Fin Z'.equations ≃ Fin Z.equations) (hF : Z'.frame = Z.frame)
    (hB : Z'.potential = Z.potential) (hu : ∀ j, Z'.image j = Z.image (u j))
    (hq : ∀ i, Z'.form i = Z.form (q i)) : Z'.IsPiece N A M δ := by
  obtain ⟨hu', hq', X, f, a, b, hX, hF', ha, hb, hi, hf, hfZ, hadm, hinv⟩ := h
  refine ⟨(Fin.equiv_iff_eq.1 ⟨u⟩).trans_le hu', (Fin.equiv_iff_eq.1 ⟨q⟩).trans_le hq', X, f ∘ q,
    a ∘ u, b ∘ q, hX, hF ▸ hF', fun j => ha _, fun i => hb _, fun j => hu j ▸ hi _, fun i => hf _,
    fun i => hq i ▸ hfZ _, ?_⟩
  simp only [hF, hB, hu]
  exact ⟨hadm.reindex u q, hinv.reindex u q⟩

/-- An admitted section lies in the weighted spaces if the marked points are not real. -/
theorem exists_section (hX : IsMarking X) (hX' : ∀ a ∈ X, a.im < 0) (hδ : 0 < δ) {v : ℂ → Vec}
    (hv : v ∈ (Z.problem r).sections) :
    ∃ ξ : ScaledHalfPlane.sections X (endWeight X δ 0) (fun s => (Z.frame s).range),
      (ξ.1 : ℂ → _) =ᵐ[area X (endWeight X δ 0)] jet X v := by
  have hP : (Z.problem r).IsMarkedBy X := ⟨hX, fun a =>
    ⟨fun ha => ((hX' _ ha).ne (Complex.ofReal_im a)).elim, fun ⟨i, _⟩ => i.elim0⟩⟩
  obtain ⟨-, hvs, hvF, -, a, hvt⟩ := hv
  have hvs' : ContDiffOn ℝ ∞ v (upperHalf \ X) := hP.sdiff_eq ▸ hvs
  refine ScaledHalfPlane.exists_section hX hvs' (fun s _ => hvF s fun i => i.elim0)
    (hP.memLp_endWeight (ScaledHalfPlane.continuousOn_jet hX hvs') fun e => ?_)
  cases e with
  | some i => exact i.elim0
  | none =>
    obtain ⟨R, hR⟩ := hP.exists_norm_jet_le hvs' none
    obtain ⟨R', hR'⟩ := exists_contDiffOn_top hvs
    obtain ⟨N, hN⟩ := (hvt.prodMk_fderivWithin (hR'.sub contDiffOn_const)).exists_norm_lt one_pos
    refine ⟨0, by rw [Option.elim_none]; linarith, 2 * (1 + ‖a • (Z.problem r).radial‖), max R N,
      fun w hw hw' => (hR w hw (le_of_max_le_left hw')).trans ?_⟩
    rw [neg_zero, zero_mul, Real.exp_zero, mul_one, endPoint_none]
    have h1 := hN w hw (le_of_max_le_right hw')
    rw [fderivWithin_sub_const] at h1
    have h2 := norm_add_le (v (Complex.exp w) - a • (Z.problem r).radial,
      fderivWithin ℝ (fun w => v (Complex.exp w)) endStrip w)
      (a • (Z.problem r).radial, 0)
    rw [Prod.mk_add_mk, sub_add_cancel, add_zero, Prod.norm_mk (a • _), norm_zero,
      max_eq_left (norm_nonneg _)] at h2
    linarith

/-- Bounded functions that vanish far out have bounded norms. -/
theorem eLpNorm_scale_smul_le (hX : IsMarking X) (hδ : δ < 1 / 2) {A R η : ℝ}
    (hA : ∀ a ∈ X, ‖a‖ ≤ A) (hR : 0 ≤ R) (hη : 0 ≤ η) {g : ℂ → Vec}
    (hg : ∀ z ∈ upperHalf, ‖g z‖ ≤ η)
    (hg0 : ∀ z ∈ upperHalf, R < ‖z‖ → g z = 0) :
    eLpNorm (fun z => scale X z • g z) 4 (area X (endWeight X δ 0)) ≤
      ENNReal.ofReal ((volume.real (Metric.closedBall (0 : ℂ) R)) ^ (1 / 4 : ℝ) *
        (R + A) ^ (1 / 2 - δ) * η) := by
  obtain ⟨C, hw⟩ := Gluing.isWeight_endWeight hX δ 0
  obtain ⟨a, ha⟩ := hX.1
  have h0 : 0 ≤ volume.real (Metric.closedBall (0 : ℂ) R) ^ (1 / 4 : ℝ) :=
    Real.rpow_nonneg measureReal_nonneg _
  rw [ScaledHalfPlane.eLpNorm_area hX hw]
  have hRA : 0 ≤ R + A := add_nonneg hR ((norm_nonneg a).trans (hA a ha))
  set c : ℝ := (R + A) ^ (1 / 2 - δ) * η
  have h1 : ∀ᵐ z ∂volume.restrict upperHalf,
      ‖(endWeight X δ 0 z * (√(scale X z))⁻¹) • scale X z • g z‖ ≤
        ‖(Metric.closedBall (0 : ℂ) R).indicator (fun _ => c) z‖ := by
    filter_upwards [ScaledHalfPlane.ae_restrict_mem_diff X] with z hz
    by_cases hzR : R < ‖z‖
    · rw [hg0 z hz.1 hzR, smul_zero, smul_zero, norm_zero]
      exact norm_nonneg _
    have hs := ScaledHalfPlane.scale_pos hX.1 (z := z) hz.2
    have h2 : scale X z ≤ R + A := (ScaledHalfPlane.scale_le ha
      (by rintro rfl; exact hz.2 ha)).trans
      ((norm_sub_le _ _).trans (add_le_add (not_lt.1 hzR) (hA a ha)))
    have h3 : endWeight X δ 0 z * (√(scale X z))⁻¹ * scale X z = scale X z ^ (1 / 2 - δ) := by
      rw [endWeight, Real.rpow_zero, mul_one, Real.sqrt_eq_rpow, ← Real.rpow_neg hs.le,
        ← Real.rpow_add hs, ← Real.rpow_add_one hs.ne']
      congr 1
      ring
    rw [indicator_of_mem (mem_closedBall_zero_iff.2 (not_lt.1 hzR)), smul_smul, h3, norm_smul,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (Real.rpow_le_rpow hs.le h2 (by linarith)) (hg z hz.1) (norm_nonneg _)
      (Real.rpow_nonneg (hs.le.trans h2) _)
  refine (eLpNorm_mono_ae h1).trans ?_
  rw [eLpNorm_indicator_const Metric.isClosed_closedBall.measurableSet (by simp) (by simp),
    Real.enorm_of_nonneg (by positivity), mul_assoc, mul_comm (_ ^ (1 / 4 : ℝ)),
    ENNReal.ofReal_mul (p := c) (by positivity), ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg
      (by norm_num), ofReal_measureReal measure_closedBall_lt_top.ne, ENNReal.toReal_ofNat]
  exact mul_le_mul_right (ENNReal.rpow_le_rpow (Measure.restrict_apply_le _ _) (by norm_num)) _

/-- **Values of solutions** of invertible problems are bounded by their right-hand sides, if these
vanish far out. -/
theorem IsPiece.exists_norm_le (N : ℕ) (A M R : ℝ) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) : ∃ c : ℝ,
    ∀ {Z : EndProblem} {r : Vec} {v : ℂ → Vec} {p : Fin Z.unknowns → ℝ} {η : ℝ},
      Z.IsPiece N A M δ → v ∈ (Z.problem r).sections → 0 ≤ η →
      (∀ z ∈ upperHalf, ‖((Z.problem r).operator v + ∑ j, p j • Z.image j) z‖ ≤ η) →
      (∀ z ∈ upperHalf, R < ‖z‖ → ((Z.problem r).operator v + ∑ j, p j • Z.image j) z = 0) →
      (∀ i, Z.form i v = 0) → ∀ z ∈ upperHalf, ‖z‖ ≤ R → ‖v z‖ ≤ c * η := by
  obtain ⟨c, hc, h⟩ := ScaledHalfPlane.exists_norm_value_sub_le 3 N A
  refine ⟨c * (M * (volume.real (Metric.closedBall (0 : ℂ) R) ^ (1 / 4 : ℝ) *
    (R + A) ^ (1 / 2 - δ))) * (R + A) ^ δ, fun {Z r v p η} hZ hv hη hle h0 hform z hz hzR => ?_⟩
  obtain ⟨-, -, X, f, a, b, hX', hF, ha, hb, -, hf, hfZ, hadm, hinv⟩ := hZ
  have hX : IsMarking X := hadm.isMarking
  have hzX : ∀ z ∈ upperHalf, z ∈ upperHalf \ (X : Set ℂ) := fun z hz =>
    ⟨hz, fun h => (hX' z h).1.not_ge hz⟩
  have hR : 0 ≤ R := (norm_nonneg z).trans hzR
  obtain ⟨ξ, hξ⟩ := exists_section hX (fun a ha => (hX' a ha).1) hδ.1 hv
  have hvc : ContinuousOn v (upperHalf \ X) :=
    hv.2.1.continuousOn.mono fun z hz => ⟨hz.1, fun i => i.elim0⟩
  have hξ' : (fun z => (ξ.1 z).1) =ᵐ[area X (endWeight X δ 0)] v :=
    hξ.mono fun z hz => congrArg Prod.fst hz
  have h1 := hinv.norm_le hadm (y := fun j => (a j)⁻¹ * p j) hvc hξ' (fun i => ?_)
    (c := volume.real (Metric.closedBall (0 : ℂ) R) ^ (1 / 4 : ℝ) * (R + A) ^ (1 / 2 - δ) * η) ?_
    (le_of_eq_of_le (eLpNorm_congr_ae ?_)
      (eLpNorm_scale_smul_le hX hδ.2 (fun a ha => (hX' a ha).2) hR hη hle h0))
  · obtain ⟨a₀, ha₀⟩ := hX.1
    have hs := ScaledHalfPlane.scale_pos hX.1 (z := z) (hzX z hz).2
    have h2 : scale X z ≤ R + A := (ScaledHalfPlane.scale_le ha₀
      (by rintro rfl; exact (hzX _ hz).2 ha₀)).trans
      ((norm_sub_le _ _).trans (add_le_add hzR (hX' a₀ ha₀).2))
    have h3 := (h X _ hX hadm.card_le hadm.isWeight _ ξ v hvc hξ' z (hzX z hz)).1
    have h4 : 1 ≤ (R + A) ^ δ * endWeight X δ 0 z := by
      rw [endWeight, Real.rpow_zero, mul_one, Real.rpow_neg hs.le, ← div_eq_mul_inv,
        one_le_div (by positivity)]
      exact Real.rpow_le_rpow hs.le h2 hδ.1.le
    calc ‖v z‖ ≤ (R + A) ^ δ * (endWeight X δ 0 z * ‖v z‖) := by
          rw [← mul_assoc]
          exact le_mul_of_one_le_left (norm_nonneg _) h4
      _ ≤ (R + A) ^ δ * (c * (M * (volume.real (Metric.closedBall (0 : ℂ) R) ^ (1 / 4 : ℝ) *
          (R + A) ^ (1 / 2 - δ) * η))) :=
          mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h1 hc))
            (Real.rpow_nonneg (hs.le.trans h2) _)
      _ = _ := by ring
  · change ((b i • f i).sum fun z ℓ => ℓ (v z)) = 0
    rw [Finsupp.sum_smul_index' fun _ => rfl]
    have h2 := (hfZ i v).symm.trans (hform i)
    simp only [smul_apply, ← Finsupp.smul_sum, h2, smul_zero]
  · obtain ⟨a₀, ha₀⟩ := hX.1
    have h2 := (norm_nonneg a₀).trans (hX' a₀ ha₀).2
    positivity
  · have hB := ScaledHalfPlane.isBoundedField_symbol (w := endWeight X δ 0) hX
      hadm.continuousOn_term hadm.norm_term_le
    filter_upwards [ScaledHalfPlane.coeFn_operator hB ξ, hξ,
      ScaledHalfPlane.ae_mem_area X (endWeight X δ 0)] with z h₁ h₂ hz
    have h3 : ∀ j, ((a j)⁻¹ * p j) • (a j • Z.image j) z = (p j • Z.image j) z := fun j => by
      rw [Pi.smul_apply, smul_smul, mul_right_comm, inv_mul_cancel₀ (ha j).ne', one_mul,
        Pi.smul_apply]
    have h4 : (Z.problem r).operator v z = fderivWithin ℝ v upperHalf z 1 +
        Complex.I • fderivWithin ℝ v upperHalf z Complex.I + Z.potential z (v z) :=
      if_pos ⟨hz.1, fun i => i.elim0⟩
    rw [h₁, h₂, ScaledHalfPlane.symbol_apply, Pi.add_apply, h4, Finset.sum_apply]
    simp only [jet, smul_add, smul_comm Complex.I, h3]
    abel

end KnotContact.EndProblem

end
