/-
Slow paths which are moved in time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LocalLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SlowEquation

/-!
# Slow paths at other times

Slow paths stay slow when they are moved in time.  The forms that evaluate them at a point are
bounded by the largest value at its time.  If their rate is positive, they become small far away
even after a small exponential weight.

## Main results

* `FurtherProofs.MonopoleKnot.arePaths_slowSections`: moved paths.
* `FurtherProofs.MonopoleKnot.areLocalForms_evalForms`: evaluations.
* `FurtherProofs.MonopoleKnot.tendsto_exp_mul_largestValue`: slow paths far away.
-/

open Set Filter Topology Manifold MonopoleFloer
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- Evaluations at another time. -/
theorem comp_shift_mem_evalForms {Y : Type*} {l : ExtendedPath Y → ℝ} (hl : l ∈ evalForms Y)
    (c : ℝ) : (fun v => l (shift c v)) ∈ evalForms Y := by
  obtain ⟨p, a, w, z, rfl⟩ := hl
  exact ⟨(p.1 - c, p.2), a, w, z, rfl⟩

/-- Exponential bounds hold at moved times with another constant. -/
private theorem exists_le_exp_mul {ι : Type*} {f : ℝ → ι → ℝ} {a b C D : ℝ}
    (h : ∀ t ≥ 0, ∀ y, f t y ≤ C * Real.exp (-a * t))
    (h' : ∀ t ≤ 0, ∀ y, f t y ≤ D * Real.exp (-b * t)) (c : ℝ) :
    ∃ K : ℝ, ∀ t ≥ 0, ∀ y, f (t - c) y ≤ K * Real.exp (-a * t) := by
  refine ⟨|C| * Real.exp (a * c) + |D| * Real.exp ((|a| + |b|) * |c|), fun t ht y => ?_⟩
  rw [add_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  rcases le_total 0 (t - c) with h1 | h1
  · refine ((h _ h1 y).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)).trans
      ((le_of_eq ?_).trans (le_add_of_nonneg_right (by positivity)))
    ring_nf
  · refine ((h' _ h1 y).trans (mul_le_mul (le_abs_self D) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (abs_nonneg D))).trans (le_add_of_nonneg_left (by positivity))
    have h2 : |t| ≤ |c| := by
      rw [abs_of_nonneg ht, abs_of_nonneg (by linarith)]
      linarith
    have h3 : |t - c| ≤ |c| := by
      rw [abs_of_nonpos h1, abs_of_nonneg (by linarith)]
      linarith
    have h4 := (le_abs_self (a * t)).trans ((abs_mul a t).trans_le
      (mul_le_mul_of_nonneg_left h2 (abs_nonneg a)))
    have h5 := (neg_le_abs (b * (t - c))).trans ((abs_mul b (t - c)).trans_le
      (mul_le_mul_of_nonneg_left h3 (abs_nonneg b)))
    linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {δ : ℝ}

/-- **Moved slow paths** are slow. -/
private theorem exists_eq_shift (c : ℝ) (w : slowPaths Y δ) : ∃ v : slowPaths Y δ,
    v = shift c w.1 ∧ ∀ t, slowSections he δ v t = slowSections he δ w (t - c) := by
  obtain ⟨hw, ⟨r, hr, C, hC⟩, h0⟩ := (mem_range_slowSections_iff he δ).1 ⟨w, rfl⟩
  have h1 : (fun t => slowSections he δ w (t - c)) ∈ LinearMap.range (slowSections he δ) := by
    refine (mem_range_slowSections_iff he δ).2 ⟨hw.comp ((contMDiff_fst.sub
      contMDiff_const).prodMk contMDiff_snd), ⟨r, hr, ?_⟩, fun η hη => ?_⟩
    · obtain ⟨D, hD⟩ := h0 1 one_pos
      exact exists_le_exp_mul hC hD c
    · obtain ⟨D, hD⟩ := h0 η hη
      obtain ⟨K, hK⟩ := exists_le_exp_mul (f := fun t y => ‖slowSections he δ w (-t) y‖) (a := -η)
        (b := -r) (C := D) (D := C) (fun t ht y => by simpa using hD (-t) (by linarith) y)
        (fun t ht y => by simpa using hC (-t) (by linarith) y) (-c)
      refine ⟨K, fun t ht y => ?_⟩
      have h1 := hK (-t) (by linarith) y
      simpa [sub_eq_add_neg, add_comm] using h1
  obtain ⟨v, hv⟩ := h1
  exact ⟨v, funext fun t => extendedSection.injective (congrArg DFunLike.coe (congrFun hv t)),
    congrFun hv⟩

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- **Slow paths are moved in time.** -/
theorem arePaths_slowSections :
    ArePaths shift (slowSections he δ) (largestValue he SpinorPair) where
  injective := injective_slowSections he δ
  exists_move := exists_eq_shift
  continuous_size w := by
    let g : C(ℝ × Y, SpinorPair) :=
      ⟨fun p => slowSections he δ w p.1 p.2, (isSmoothFamily_slowSections w).continuous⟩
    exact g.curry.continuous.norm

/-- **Evaluations are bounded** by the largest value at one time. -/
theorem areLocalForms_evalForms :
    AreLocalForms (slowSections he δ) (largestValue he SpinorPair) (evalForms Y) := by
  intro l hl
  refine ⟨⟨fun v w => (isLinearMap_of_mem_evalForms hl).map_add v w,
    fun c v => (isLinearMap_of_mem_evalForms hl).map_smul c v⟩, ?_⟩
  obtain ⟨p, a, w, z, rfl⟩ := hl
  let L : (ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) →L[ℝ] ℝ := (ContinuousLinearMap.toSpanSingleton ℝ a).coprod
    ((∑ i, w i • ContinuousLinearMap.proj i).coprod (innerSL ℝ z))
  refine ⟨p.1, ‖L ∘L extendedValue.symm.toContinuousLinearMap‖, fun v => ?_⟩
  have h1 := (L ∘L extendedValue.symm.toContinuousLinearMap).le_opNorm
    (slowSections he δ v p.1 p.2)
  have h2 := (largestValue_le_iff (apply_nonneg _ _)).1
    (le_refl (largestValue he SpinorPair (slowSections he δ v p.1))) p.2
  refine (le_of_eq ?_).trans (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)))
  rw [coe_slowSections, extendedSection_eq]
  simp [L, mul_comm, add_assoc]

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- **Slow paths become small** far away, even after a small exponential weight. -/
theorem tendsto_exp_mul_largestValue (hδ : 0 < δ) (w : slowPaths Y δ) :
    Tendsto (fun t => Real.exp (δ * t) * largestValue he SpinorPair (slowSections he δ w t))
      (Bornology.cobounded ℝ) (𝓝 0) := by
  obtain ⟨-, ⟨r, hr, C, hC⟩, h0⟩ := (mem_range_slowSections_iff he δ).1 ⟨w, rfl⟩
  obtain ⟨D, hD⟩ := h0 (δ / 2) (half_pos hδ)
  have h1 {a K t : ℝ} (h : ∀ y, ‖slowSections he δ w t y‖ ≤ K * Real.exp (-a * t)) :
      Real.exp (δ * t) * largestValue he SpinorPair (slowSections he δ w t) ≤
        |K| * Real.exp ((δ - a) * t) := by
    rw [show (δ - a) * t = δ * t + -a * t by ring, Real.exp_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((largestValue_le_iff (by positivity)).2 fun y => (h y).trans
      (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le)) (Real.exp_pos _).le
  have h2 (K a : ℝ) {l : Filter ℝ} (hl : Tendsto (fun t => a * t) l atBot) :
      Tendsto (fun t => |K| * Real.exp (a * t)) l (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hl).const_mul |K|
  rw [IsOrderBornology.cobounded_eq, tendsto_sup]
  exact ⟨squeeze_zero' (.of_forall fun t => by positivity) ((eventually_le_atBot 0).mono fun t ht =>
    h1 (hD t ht)) (h2 _ _ (tendsto_id.const_mul_atBot (by linarith))),
      squeeze_zero' (.of_forall fun t => by positivity) ((eventually_ge_atTop 0).mono fun t ht =>
        h1 (hC t ht)) (h2 _ _ (tendsto_id.const_mul_atTop_of_neg (by linarith)))⟩

end FurtherProofs.MonopoleKnot
