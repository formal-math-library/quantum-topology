/-
Uniform bounds for families of tame perturbations.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Concentration
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.LinearFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.TameFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Norms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PathNorm

/-!
# Bounds for families of tame perturbations

A family of tame perturbations depends linearly on a parameter in a Banach space, so bounds for
each parameter are uniform: the values grow at most linearly in the spinor, and if the
perturbations vanish at a pair they are bounded by the distance from it in `L²_1`.

## Main results

* `FurtherProofs.MonopoleKnot.TameFamily.exists_fieldNorm_le`: linear growth.
* `FurtherProofs.MonopoleKnot.TameFamily.exists_fieldNorm_add_le`: the bound by the distance.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x} [MeasurableSpace Y] [BorelSpace Y]

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Multiples of smooth pairs are smooth. -/
theorem isSmoothField_smul {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) (r : ℝ) :
    IsSmoothField (r • x) :=
  ⟨(r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hx.1,
    (r • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hx.2⟩

/-- The norms grow with the order. -/
theorem fieldNorm_zero_le_one (x : MonopoleFloer.Field Y) : fieldNorm e 0 x ≤ fieldNorm e 1 x := by
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.sum_range_succ _ 1]
  exact le_add_of_nonneg_right (integral_nonneg fun y => add_nonneg (derivNormSq_nonneg _ _ _)
    (Finset.sum_nonneg fun i _ => derivNormSq_nonneg _ _ _))

variable [CompactSpace Y]

include he

/-- The triangle inequality for the norms of smooth pairs. -/
theorem fieldNorm_add_le (k : ℕ) {x y : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (hy : IsSmoothField y) : fieldNorm e k (x + y) ≤ fieldNorm e k x + fieldNorm e k y := by
  simpa only [pathNormNat_const] using (pathNormNat_const k (x + y)).symm.trans_le
    (pathNormNat_add_le he k (isSmoothFamily_const hx) (isSmoothFamily_const hy))

/-- The norms of multiples of a smooth pair. -/
theorem fieldNorm_smul (k : ℕ) {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) (r : ℝ) :
    fieldNorm e k (r • x) = |r| * fieldNorm e k x := by
  simpa only [pathNormNat_const] using (pathNormNat_const k (r • x)).symm.trans
    (pathNormNat_smul he k (isSmoothFamily_const hx) r)

/-- The spinor in square mean. -/
theorem sqrt_integral_spinor_le {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) ≤ fieldNorm e 0 x := by
  rw [← Real.sqrt_sq (show 0 ≤ fieldNorm e 0 x from Real.sqrt_nonneg _), fieldNorm_zero_sq]
  have h := hx.2.continuous.norm.pow 2
  exact Real.sqrt_le_sqrt (integral_mono (integrable_frameVolume he h) (integrable_frameVolume he
    (h.add (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hx.1.continuous).pow 2)))
    fun y => le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _))

variable {he} [T2Space Y]

section Zero

variable {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hq : IsTame he u q)
  {x : MonopoleFloer.Field Y} (hx : IsSmoothField x)

include hq hx

/-- The derivatives of a tame perturbation at the pairs near `x` are uniformly bounded. -/
theorem exists_forall_fieldNorm_fieldDerivative_le : ∃ C, 0 ≤ C ∧ ∃ r > 0, ∀ w, IsSmoothField w →
    fieldNorm e 1 w < r → ∀ h, IsSmoothField h →
      fieldNorm e 0 (fieldDerivative q ![h] (x + w)) ≤ C * fieldNorm e 1 h := by
  obtain ⟨C, hC⟩ := hq.derivative_slice x hx
  refine ⟨1 + |C|, by positivity, ?_⟩
  by_contra! hne
  choose w hw hwn h hh hlt using fun n : ℕ => hne (1 / (n + 1)) Nat.one_div_pos_of_nat
  -- the pair and the points near it in turn
  set s : ℕ → ℝ := fun n => if Even n then 0 else 1
  have hs : ∀ n, |s n| ≤ 1 := fun n => by
    simp only [s]
    split_ifs <;> simp
  have hlim : Tendsto (fun p : ℕ × ℕ => fieldNorm e 1 (x + s p.1 • w p.1 - (x + s p.2 • w p.2)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun p : ℕ × ℕ => 1 / ((p.1 : ℝ) + 1) + 1 / ((p.2 : ℝ) + 1)) atTop
        (𝓝 (0 + 0)) := by
      rw [← prod_atTop_atTop_eq]
      exact (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_fst).add
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_snd)
    rw [add_zero] at h1
    refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun p => ?_) h1
    have h2 : ∀ n, fieldNorm e 1 (s n • w n) ≤ 1 / ((n : ℝ) + 1) := fun n => by
      rw [fieldNorm_smul he 1 (hw n)]
      exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (hs n)).trans (hwn n).le
    have h3 : x + s p.1 • w p.1 - (x + s p.2 • w p.2) = s p.1 • w p.1 + (-s p.2) • w p.2 := by
      module
    have h5 := h2 p.2
    rw [fieldNorm_smul he 1 (hw _), ← abs_neg, ← fieldNorm_smul he 1 (hw _)] at h5
    rw [h3]
    exact (fieldNorm_add_le he 1 (isSmoothField_smul (hw _) _) (isSmoothField_smul (hw _) _)).trans
      (add_le_add (h2 _) h5)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hq.derivative_slice_continuous (fun n => x + s n • w n)
    (fun n => isSmoothField_add_smul hx (hw n) (s n)) hlim 1 one_pos)
  have h1 := hN (2 * (N.1 + N.2) + 1, 2 * (N.1 + N.2)) ⟨by simp; omega, by simp; omega⟩ _
    (hh (2 * (N.1 + N.2) + 1))
  have h2 : s (2 * (N.1 + N.2)) = 0 := if_pos (even_two_mul _)
  have h3 : s (2 * (N.1 + N.2) + 1) = 1 := if_neg (by simp)
  set v := w (2 * (N.1 + N.2) + 1)
  set k := h (2 * (N.1 + N.2) + 1)
  have hk : IsSmoothField k := hh _
  simp only [h2, h3, one_smul, zero_smul, add_zero] at h1
  have h4 := isSmoothField_fieldDerivative hq.smooth hx hk
  have h5 := isSmoothField_fieldDerivative hq.smooth (x := x + v) ⟨hx.1.add (hw _).1,
    hx.2.add (hw _).2⟩ hk
  have h6 := fieldNorm_add_le he 0 (x := fieldDerivative q ![k] (x + v) - fieldDerivative q ![k] x)
    ⟨h5.1.sub h4.1, h5.2.sub h4.2⟩ h4
  rw [sub_add_cancel] at h6
  have h7 := mul_le_mul_of_nonneg_right (le_abs_self C)
    (show 0 ≤ fieldNorm e 1 k from Real.sqrt_nonneg _)
  linarith [hlt (2 * (N.1 + N.2) + 1), hC k hk]

/-- A tame perturbation which vanishes at a pair is bounded by the distance from it. -/
theorem exists_fieldNorm_add_le (hx0 : q x = 0) : ∃ C : ℝ, ∀ w, IsSmoothField w →
    fieldNorm e 0 (q (x + w)) ≤ C * fieldNorm e 1 w := by
  obtain ⟨B, hB, r, hr, hb⟩ := exists_forall_fieldNorm_fieldDerivative_le hq hx
  obtain ⟨C, hC⟩ := hq.linear_bound
  refine ⟨max (4 * B) (|C| * ((fieldNorm e 0 x + 1) / r + 1)), fun w hw => ?_⟩
  have hw0 : 0 ≤ fieldNorm e 1 w := Real.sqrt_nonneg _
  have hx0' : 0 ≤ fieldNorm e 0 x := Real.sqrt_nonneg _
  rcases lt_or_ge (fieldNorm e 1 w) r with hwr | hwr
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hw0)
    set z : ℝ → MonopoleFloer.Field Y := fun s => q (x + s • w)
    have hz : IsSmoothFamily z :=
      IsSmoothMap.isSmoothFamily hq.smooth (isSmoothFamily_add_smul hx hw)
    have hd : ∀ s, timeDeriv 1 z s = fieldDerivative q ![w] (x + s • w) := fun s => by
      have h1 := timeDeriv_shift z s 0
      rw [zero_add] at h1
      have h2 : (fun r => z (r + s)) = fun r => q (x + s • w + r • w) := funext fun r => by
        simp only [z, add_smul, add_assoc, add_comm (r • w)]
      rw [← h1, h2, timeDeriv_one]
      rfl
    have h1 := fieldNorm_sub_le_integral he hz (zero_le_one (α := ℝ))
    have h2 : z 1 - z 0 = q (x + w) := by simp [z, hx0]
    rw [h2] at h1
    rw [mul_assoc]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have h3 := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one (α := ℝ))
      ((continuous_fieldNorm_family he (MonopoleFloer.isSmoothFamily_timeDeriv hz 1)
        0).intervalIntegrable 0 1) (intervalIntegrable_const (c := B * fieldNorm e 1 w))
      fun s hs => by
        rw [hd]
        refine hb _ (isSmoothField_smul hw s) ?_ w hw
        rw [fieldNorm_smul he 1 hw, abs_of_nonneg hs.1]
        exact (mul_le_of_le_one_left hw0 hs.2).trans_lt hwr
    simpa using h3
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hw0)
    have hxw : IsSmoothField (x + w) := ⟨hx.1.add hw.1, hx.2.add hw.2⟩
    have h1 := (sqrt_integral_spinor_le he hxw).trans ((fieldNorm_add_le he 0 hx hw).trans
      (add_le_add_right (fieldNorm_zero_le_one w) _))
    have h2 : fieldNorm e 0 x + 1 ≤ (fieldNorm e 0 x + 1) / r * fieldNorm e 1 w := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      exact mul_le_mul_of_nonneg_left hwr (by positivity)
    refine (hC _ hxw).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
    linarith

end Zero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (Q : TameFamily he u E)

namespace TameFamily

omit [CompleteSpace E] in
/-- The perturbations take smooth pairs to smooth pairs. -/
theorem isSmoothField (ε : E) {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    IsSmoothField (Q.map ε x) :=
  isSmoothField_apply (Q.isTame ε).smooth hx

/-- Bounds of the values for each parameter are uniform. -/
theorem exists_forall_fieldNorm_le {ι : Type*} {x : ι → MonopoleFloer.Field Y}
    (hx : ∀ i, IsSmoothField (x i)) {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (h : ∀ ε, ∃ C : ℝ, ∀ i, fieldNorm e 0 (Q.map ε (x i)) ≤ C * a i) :
    ∃ C : ℝ, ∀ i ε, fieldNorm e 0 (Q.map ε (x i)) ≤ C * ‖ε‖ * a i := by
  let p : ι → Seminorm ℝ E := fun i =>
    .of (fun ε => fieldNorm e 0 (Q.map ε (x i)) / a i) (fun ε δ => by
      rw [← add_div, map_add]
      exact div_le_div_of_nonneg_right (fieldNorm_add_le he 0 (Q.isSmoothField ε (hx i))
        (Q.isSmoothField δ (hx i))) (ha i).le) fun r ε => by
      rw [map_smul, Real.norm_eq_abs, ← mul_div_assoc]
      exact congrArg (· / a i) (fieldNorm_smul he 0 (Q.isSmoothField ε (hx i)) r)
  have hp : ∀ i, Continuous (p i) := fun i => by
    obtain ⟨C, hC⟩ := Q.exists_pathNormNat_le 0 (fun _ => x i) (isSmoothFamily_const (hx i))
    refine Seminorm.continuous_of_le (q := (C / a i).toNNReal • normSeminorm ℝ E)
      (continuous_const.mul continuous_norm) fun ε => ?_
    have h1 := hC ε
    rw [pathNormNat_const] at h1
    refine (div_le_div_of_nonneg_right h1 (ha i).le).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg ε)
  obtain ⟨C, hC⟩ := exists_forall_seminorm_le p hp fun ε => (h ε).imp fun C hC i =>
    (div_le_iff₀ (ha i)).2 (hC i)
  exact ⟨C, fun i ε => (div_le_iff₀ (ha i)).1 (hC i ε)⟩

/-- **Linear growth**, uniformly in the parameter. -/
theorem exists_fieldNorm_le : ∃ C : ℝ, ∀ ε x, IsSmoothField x →
    fieldNorm e 0 (Q.map ε x) ≤ C * ‖ε‖ * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1) := by
  obtain ⟨C, hC⟩ := Q.exists_forall_fieldNorm_le
    (x := fun x : {x : MonopoleFloer.Field Y // IsSmoothField x} => x.1) (fun x => x.2)
    (a := fun x => √(∫ y, ‖x.1.2 y‖ ^ 2 ∂frameVolume e) + 1) (fun x => by positivity)
    fun ε => ((Q.isTame ε).linear_bound).imp fun C hC x => hC x.1 x.2
  exact ⟨C, fun ε x hx => hC ⟨x, hx⟩ ε⟩

/-- **The bound by the distance** from a pair where the perturbations vanish. -/
theorem exists_fieldNorm_add_le {x : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (h0 : ∀ ε, Q.map ε x = 0) : ∃ C : ℝ, ∀ ε w, IsSmoothField w →
      fieldNorm e 0 (Q.map ε (x + w)) ≤ C * ‖ε‖ * fieldNorm e 1 w := by
  obtain ⟨C, hC⟩ := Q.exists_forall_fieldNorm_le
    (x := fun w : {w : MonopoleFloer.Field Y // IsSmoothField w ∧ 0 < fieldNorm e 1 w} => x + w.1)
    (fun w => ⟨hx.1.add w.2.1.1, hx.2.add w.2.1.2⟩) (a := fun w => fieldNorm e 1 w.1)
    (fun w => w.2.2) fun ε => (FurtherProofs.MonopoleKnot.exists_fieldNorm_add_le (Q.isTame ε) hx
      (h0 ε)).imp fun C hC w => hC w.1 w.2.1
  refine ⟨C, fun ε w hw => ?_⟩
  rcases (show 0 ≤ fieldNorm e 1 w from Real.sqrt_nonneg _).eq_or_lt with h | h
  · obtain ⟨B, hB⟩ := FurtherProofs.MonopoleKnot.exists_fieldNorm_add_le (Q.isTame ε) hx (h0 ε)
    simpa [← h] using hB w hw
  · exact hC ⟨w, hw, h⟩ ε

end TameFamily

end FurtherProofs.MonopoleKnot
