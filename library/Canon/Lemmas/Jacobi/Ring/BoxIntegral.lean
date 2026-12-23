/-
Elementary integrals over boxes for the sectors of a thin ring.
-/
import Canon.Lemmas.Jacobi.Invariance.Orthant
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Boxes with one small coordinate

Of the product of some coordinates equal to a small number, one is left out as the quotient `e`.
Where `e ≤ b`, the integral of `e` divided by another of the coordinates is at most `b` times the
volume in the remaining ones, and a box with one side `η` has volume at most a multiple of `η`.

## Main results

* `Jacobi.ThinRing.lintegral_quotient_le`
* `Jacobi.ThinRing.volume_slab_le`
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Jacobi.ThinRing

open Invariance (coordSplit coordSplit_apply measurePreserving_coordSplit)

/-- The integral of `a / x²` over the `x` with `a / x ≤ b` is at most `b`. -/
theorem lintegral_inv_sq_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ x in {x : ℝ | 0 < x ∧ a / x ≤ b}, ENNReal.ofReal (a / x / x) ≤ ENNReal.ofReal b := by
  have hset : {x : ℝ | 0 < x ∧ a / x ≤ b} = Ici (a / b) := by
    ext x
    simp only [mem_ofPred_eq, mem_Ici]
    constructor
    · rintro ⟨hx, h⟩
      rw [div_le_iff₀ hb]
      rw [div_le_iff₀ hx] at h
      linarith [mul_comm b x]
    · intro h
      have hx : 0 < x := (div_pos ha hb).trans_le h
      refine ⟨hx, ?_⟩
      rw [div_le_iff₀ hx]
      rw [div_le_iff₀ hb] at h
      linarith [mul_comm b x]
  have hab : (0 : ℝ) < a / b := div_pos ha hb
  have heq : EqOn (fun x : ℝ => a / x / x) (fun x => a * x ^ (-2 : ℝ)) (Ioi (a / b)) :=
      fun x hx => by
    have hx0 : 0 < x := hab.trans hx
    change a / x / x = a * x ^ (-2 : ℝ)
    rw [Real.rpow_neg hx0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have hint : IntegrableOn (fun x : ℝ => a / x / x) (Ioi (a / b)) :=
    IntegrableOn.congr_fun (Integrable.const_mul (integrableOn_Ioi_rpow_of_lt
      (a := (-2 : ℝ)) (by norm_num) hab) a) heq.symm measurableSet_Ioi
  rw [hset, setLIntegral_congr Ioi_ae_eq_Ici.symm,
    ← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ fun x hx => by
        have := hab.trans hx
        positivity))]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) hab]
  norm_num [Real.rpow_neg hab.le]
  field_simp

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- The integral of the quotient over a coordinate of the product. -/
theorem lintegral_quotient_le (k : H) {Q : ({i // i ≠ k} → ℝ) → ℝ} (hQ : Measurable Q)
    {T : Set ({i // i ≠ k} → ℝ)} (hT : MeasurableSet T) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ x in {x : H → ℝ | 0 < x k ∧ 0 < Q (fun i => x i.1) ∧
        a / (Q (fun i => x i.1) * x k) ≤ b ∧ (fun i : {i // i ≠ k} => x i.1) ∈ T},
        ENNReal.ofReal (a / (Q (fun i => x i.1) * x k) / x k) ≤
      ENNReal.ofReal b * volume T := by
  set U : Set (ℝ × ({i // i ≠ k} → ℝ)) :=
    {q | 0 < q.1 ∧ 0 < Q q.2 ∧ a / (Q q.2 * q.1) ≤ b ∧ q.2 ∈ T} with hU
  have hUm : MeasurableSet U :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const (hQ.comp measurable_snd)).inter
        ((measurableSet_le ((measurable_const.div
          ((hQ.comp measurable_snd).mul measurable_fst))) measurable_const).inter
            (measurable_snd hT)))
  set f : ℝ × ({i // i ≠ k} → ℝ) → ℝ≥0∞ :=
    fun q => ENNReal.ofReal (a / (Q q.2 * q.1) / q.1) with hf
  have hfm : Measurable f := ENNReal.measurable_ofReal.comp
    ((measurable_const.div ((hQ.comp measurable_snd).mul measurable_fst)).div measurable_fst)
  change ∫⁻ x in coordSplit k ⁻¹' U, f (coordSplit k x) ≤ _
  rw [(measurePreserving_coordSplit k).setLIntegral_comp_preimage hUm hfm,
    ← lintegral_indicator hUm, Measure.volume_eq_prod,
    lintegral_prod_symm _ (hfm.indicator hUm).aemeasurable]
  calc ∫⁻ y, ∫⁻ x, U.indicator f (x, y) ≤ ∫⁻ y, T.indicator (fun _ => ENNReal.ofReal b) y := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ T ∧ 0 < Q y
        · rw [indicator_of_mem hy.1]
          refine le_trans (le_of_eq ?_) (lintegral_inv_sq_le (div_pos ha hy.2) hb)
          have hm : MeasurableSet {x : ℝ | 0 < x ∧ a / Q y / x ≤ b} :=
            (measurableSet_lt measurable_const measurable_id).inter
              (measurableSet_le (measurable_const.div measurable_id) measurable_const)
          rw [← lintegral_indicator hm]
          refine lintegral_congr fun x => ?_
          by_cases hx : 0 < x ∧ a / Q y / x ≤ b
          · rw [indicator_of_mem (show x ∈ {x : ℝ | 0 < x ∧ a / Q y / x ≤ b} from hx),
              indicator_of_mem (show (x, y) ∈ U from ⟨hx.1, hy.2, by rw [← div_div]; exact hx.2,
                hy.1⟩), hf]
            simp only [div_div]
          · rw [indicator_of_notMem (show x ∉ {x : ℝ | 0 < x ∧ a / Q y / x ≤ b} from hx),
              indicator_of_notMem fun h : (x, y) ∈ U => hx ⟨h.1, by rw [div_div]; exact h.2.2.1⟩]
        · refine le_trans (le_of_eq ?_) zero_le
          rw [← lintegral_zero (μ := (volume : Measure ℝ))]
          refine lintegral_congr fun x => indicator_of_notMem ?_ _
          exact fun h => hy ⟨h.2.2.2, h.2.1⟩
    _ = ENNReal.ofReal b * volume T := by rw [lintegral_indicator hT, setLIntegral_const]

omit [DecidableEq H] in
/-- A box with one short side is small. -/
theorem volume_slab_le {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η) (m : H) :
    volume {x : H → ℝ | (∀ i, |x i| ≤ B) ∧ x m ∈ Ioc 0 η} ≤
      ENNReal.ofReal (η * (2 * B + 1) ^ Fintype.card H) := by
  classical
  refine (measure_mono (t := univ.pi (Function.update (fun _ => Icc (-B) B) m (Ioc 0 η)))
    fun x hx i _ => ?_).trans ?_
  · rcases eq_or_ne i m with rfl | hi
    · rw [Function.update_self]
      exact hx.2
    · rw [Function.update_of_ne hi]
      exact abs_le.1 (hx.1 i)
  rw [volume_pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ m), Function.update_self,
    Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul hη]
  refine mul_le_mul' le_rfl ?_
  rw [ENNReal.ofReal_pow (by positivity), ← Finset.card_univ, ← Finset.prod_const,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ m)]
  calc ∏ i ∈ Finset.univ.erase m, volume (Function.update (fun _ => Icc (-B) B) m (Ioc 0 η) i)
      ≤ ∏ _i ∈ Finset.univ.erase m, ENNReal.ofReal (2 * B + 1) :=
        Finset.prod_le_prod' fun i hi => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi), Real.volume_Icc]
          exact ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ _ := le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 (by linarith))

end Jacobi.ThinRing

end
