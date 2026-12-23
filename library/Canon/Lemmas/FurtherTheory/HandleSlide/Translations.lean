/-
Isotopies of the plane that translate some sets.
-/
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Moving sets of the plane by translations

Finitely many sets of the plane which stay apart are moved by translations in a continuous family.
The motion extends to an isotopy of the plane, which is composed of small moves, each the identity
away from the sets.

## Main results

* `FurtherTheory.exists_translationFamily`: the isotopy, for a family of motions.
-/

open Function Metric
open scoped unitInterval NNReal

noncomputable section

namespace FurtherTheory

variable {ι : Type} [Fintype ι] {R : ι → Set (ℝ × ℝ)} {O : Set (ℝ × ℝ)} {δ : ℝ}

/-- **A small move**: sets which are apart are translated a little by bijections of the plane. -/
theorem exists_smallTranslations {X : Type} [TopologicalSpace X] (hR : ∀ i, (R i).Nonempty)
    (hδ : 0 < δ) (a v : C(X, ι → ℝ × ℝ)) (hv : ∀ x, ∑ i, ‖v x i‖ ≤ δ / 2)
    (hsep : ∀ x i j, i ≠ j → ∀ p ∈ R i, ∀ q ∈ R j, δ ≤ dist (p + a x i) (q + a x j))
    (hout : ∀ x i, ∀ p ∈ R i, ∀ q ∉ O, δ ≤ dist (p + a x i) q) :
    ∃ E : C(X × (ℝ × ℝ), ℝ × ℝ), (∀ x, Bijective fun p => E (x, p)) ∧
      (∀ x, v x = 0 → ∀ p, E (x, p) = p) ∧ (∀ x, ∀ p ∉ O, E (x, p) = p) ∧
      ∀ x i, ∀ p ∈ R i, E (x, p + a x i) = p + a x i + v x i := by
  classical
  let χ : ι → X → ℝ × ℝ → ℝ := fun i x p => max (1 - infDist (p - a x i) (R i) / δ) 0
  let w : X → ℝ × ℝ → ℝ × ℝ := fun x p => ∑ i, χ i x p • v x i
  have hχc : ∀ i, Continuous fun z : X × (ℝ × ℝ) => χ i z.1 z.2 := fun i =>
    (continuous_const.sub (((continuous_infDist_pt (R i)).comp (continuous_snd.sub
      ((continuous_apply i).comp (a.continuous.comp continuous_fst)))).div_const δ)).max
        continuous_const
  have hwc : Continuous fun z : X × (ℝ × ℝ) => w z.1 z.2 := continuous_finsetSum _ fun i _ =>
    (hχc i).smul ((continuous_apply i).comp (v.continuous.comp continuous_fst))
  have hχ0 : ∀ {i x p}, (∀ q ∈ R i, δ ≤ dist p (q + a x i)) → χ i x p = 0 := fun {i x p} h => by
    refine max_eq_right (sub_nonpos.2 ((one_le_div hδ).2 ((le_infDist (hR i)).2 fun q hq => ?_)))
    rw [← dist_add_right _ _ (a x i), sub_add_cancel]
    exact h q hq
  have hχL : ∀ i x p q, |χ i x p - χ i x q| ≤ dist p q / δ := fun i x p q => by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have h : |infDist (q - a x i) (R i) - infDist (p - a x i) (R i)| ≤ dist p q := by
      have := (lipschitz_infDist_pt (R i)).dist_le_mul (q - a x i) (p - a x i)
      rwa [Real.dist_eq, NNReal.coe_one, one_mul, dist_sub_right, dist_comm q p] at this
    rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hδ]
    exact div_le_div_of_nonneg_right h hδ.le
  have hwL : ∀ x p q, dist (w x p) (w x q) ≤ 1 / 2 * dist p q := fun x p q => by
    rw [dist_eq_norm, ← Finset.sum_sub_distrib]
    calc ‖∑ i, (χ i x p • v x i - χ i x q • v x i)‖
        ≤ ∑ i, dist p q / δ * ‖v x i‖ := norm_sum_le_of_le _ fun i _ => by
          rw [← sub_smul, norm_smul]
          exact mul_le_mul_of_nonneg_right (hχL i x p q) (norm_nonneg _)
      _ = dist p q / δ * ∑ i, ‖v x i‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ dist p q / δ * (δ / 2) := mul_le_mul_of_nonneg_left (hv x) (by positivity)
      _ = 1 / 2 * dist p q := by field_simp
  refine ⟨⟨fun z => z.2 + w z.1 z.2, continuous_snd.add hwc⟩,
    fun x => ⟨fun p q e => ?_, fun q => ?_⟩, fun x hx p => ?_, fun x p hp => ?_,
    fun x i p hp => ?_⟩
  · have e' : p - q = w x q - w x p := by
      have e : p + w x p = q + w x q := e
      rw [sub_eq_sub_iff_add_eq_add, e, add_comm]
    have h := hwL x q p
    rw [dist_eq_norm (w x q), ← e', ← dist_eq_norm, dist_comm q p] at h
    exact dist_le_zero.1 (by linarith)
  · have hc : ContractingWith (1 / 2) fun p => q - w x p := ⟨by
      rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun p p' => by
        rw [dist_sub_left]
        simpa using hwL x p p'⟩
    exact ⟨hc.fixedPoint, eq_sub_iff_add_eq.1 hc.fixedPoint_isFixedPt.symm⟩
  · show p + w x p = p
    simp [w, hx]
  · show p + w x p = p
    have h : ∀ i, χ i x p = 0 := fun i =>
      hχ0 fun q hq => (hout x i q hq p hp).trans_eq (dist_comm _ _)
    simp [w, h]
  · show p + a x i + w x (p + a x i) = _
    have h1 : χ i x (p + a x i) = 1 := by
      show max (1 - infDist (p + a x i - a x i) (R i) / δ) 0 = 1
      rw [add_sub_cancel_right, infDist_zero_of_mem hp]
      norm_num
    have h0 : ∀ j, j ≠ i → χ j x (p + a x i) = 0 := fun j hj =>
      hχ0 fun q hq => hsep x i j hj.symm p hp q hq
    rw [show w x (p + a x i) = v x i from
      (Finset.sum_eq_single i (fun j _ hj => by rw [h0 j hj, zero_smul]) (by simp)).trans
        (by rw [h1, one_smul])]

/-- **Translations in a family**: sets of the plane which are translated continuously, and stay
apart and inside `O`, are moved by an isotopy of the plane which is constant outside `O`. -/
theorem exists_translationFamily (hR : ∀ i, (R i).Nonempty) (hδ : 0 < δ)
    (u : C(I × I, ι → ℝ × ℝ)) (hu : ∀ s, u (s, 0) = 0)
    (hsep : ∀ x i j, i ≠ j → ∀ p ∈ R i, ∀ q ∈ R j, δ ≤ dist (p + u x i) (q + u x j))
    (hout : ∀ x i, ∀ p ∈ R i, ∀ q ∉ O, δ ≤ dist (p + u x i) q) :
    ∃ Φ : C((I × I) × (ℝ × ℝ), ℝ × ℝ), (∀ x, Bijective fun p => Φ (x, p)) ∧
      (∀ s p, Φ ((s, 0), p) = p) ∧ (∀ x, ∀ p ∉ O, Φ (x, p) = p) ∧
      ∀ x i, ∀ p ∈ R i, Φ (x, p) = p + u x i := by
  obtain ⟨ε, hε, huε⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous u.continuous)
    (δ / (2 * (Fintype.card ι + 1))) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  let stop : ℕ → C(I × I, I × I) := fun k =>
    ⟨fun x => (x.1, ⟨min x.2 (k / (N + 1)), le_min x.2.2.1 (by positivity),
      (min_le_left _ _).trans x.2.2.2⟩), by fun_prop⟩
  have stop0 : ∀ k s, stop k (s, 0) = (s, 0) := fun k s =>
    Prod.ext rfl (Subtype.ext (min_eq_left (by positivity)))
  have key : ∀ k : ℕ, ∃ Φ : C((I × I) × (ℝ × ℝ), ℝ × ℝ), (∀ x, Bijective fun p => Φ (x, p)) ∧
      (∀ s p, Φ ((s, 0), p) = p) ∧ (∀ x, ∀ p ∉ O, Φ (x, p) = p) ∧
      ∀ x i, ∀ p ∈ R i, Φ (x, p) = p + u (stop k x) i := fun k => by
    induction k with
    | zero =>
      refine ⟨ContinuousMap.snd, fun x => bijective_id, fun _ _ => rfl, fun _ _ _ => rfl,
        fun x i p _ => ?_⟩
      have e : stop 0 x = (x.1, 0) := Prod.ext rfl (Subtype.ext
        ((congrArg (min (x.2 : ℝ)) (by simp)).trans (min_eq_right x.2.2.1)))
      rw [e, hu]
      exact (add_zero p).symm
    | succ k ih =>
      obtain ⟨Φ, hb, h0, ho, ht⟩ := ih
      have hv : ∀ x, ∑ i, ‖(u.comp (stop (k + 1)) - u.comp (stop k)) x i‖ ≤ δ / 2 := fun x => by
        have hd : dist (stop (k + 1) x) (stop k x) < ε := by
          refine lt_of_le_of_lt (max_le ((dist_self x.1).le.trans (by positivity)) ?_) hN
          refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
          · rw [sub_self, abs_zero]
            positivity
          · rw [← sub_div, Nat.cast_succ, add_sub_cancel_left, abs_of_pos (by positivity)]
        calc ∑ i, ‖(u.comp (stop (k + 1)) - u.comp (stop k)) x i‖
            ≤ ∑ _i : ι, δ / (2 * (Fintype.card ι + 1)) := Finset.sum_le_sum fun i _ =>
              ((dist_eq_norm _ _).symm.trans_le (dist_le_pi_dist _ _ i)).trans (huε hd).le
          _ = Fintype.card ι * (δ / (2 * (Fintype.card ι + 1))) := by simp
          _ ≤ (Fintype.card ι + 1) * (δ / (2 * (Fintype.card ι + 1))) := by gcongr; simp
          _ = δ / 2 := by field_simp
      obtain ⟨E, Eb, E0, Eo, Et⟩ := exists_smallTranslations (O := O) hR hδ (u.comp (stop k))
        (u.comp (stop (k + 1)) - u.comp (stop k)) hv (fun x => hsep _) fun x => hout _
      refine ⟨⟨fun z => E (z.1, Φ z), by fun_prop⟩, fun x => (Eb x).comp (hb x), fun s p => ?_,
        fun x p hp => ?_, fun x i p hp => ?_⟩
      · show E ((s, 0), Φ ((s, 0), p)) = p
        rw [h0, E0]
        show u (stop (k + 1) (s, 0)) - u (stop k (s, 0)) = 0
        rw [stop0, stop0, sub_self]
      · show E (x, Φ (x, p)) = p
        rw [ho x p hp, Eo x p hp]
      · show E (x, Φ (x, p)) = _
        rw [ht x i p hp]
        exact (Et x i p hp).trans (by
          show p + u (stop k x) i + (u (stop (k + 1) x) i - u (stop k x) i) = _
          abel)
  obtain ⟨Φ, hb, h0, ho, ht⟩ := key (N + 1)
  refine ⟨Φ, hb, h0, ho, fun x i p hp => ?_⟩
  have e : stop (N + 1) x = x := Prod.ext rfl (Subtype.ext (min_eq_left (x.2.2.2.trans_eq (by
    push_cast
    exact (div_self (by positivity)).symm))))
  rw [ht x i p hp, e]

end FurtherTheory

end
