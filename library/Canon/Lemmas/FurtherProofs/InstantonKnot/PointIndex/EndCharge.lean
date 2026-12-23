/-
The index of the linearised equation and the charge, over manifolds with ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.BoundedEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.ConstantEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.PointIndex.FarOut
import Canon.Lemmas.FurtherProofs.InstantonKnot.PointIndex.Sum

/-!
# Index and charge

Over a four-manifold with cylindrical ends let two connections be constant far out, with the same
non-degenerate limits.  The difference of the indices of the linearised equations at them is eight
times the difference of their charges.  For a gauge transformation far out carries one connection to
the other one there.  It extends to a section with finitely many zeros, all of them simple, and both
sides count these with signs.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.hasBoundedEnergy`: connections which are constant far
  out have bounded energy.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_index_eq_add`: index and charge for two
  operators which are carried to each other far out.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.index_sliceDeriv_sub`: index and charge.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {τ : M → ℝ}
  {Φ : κ → F.End J} {A B : M → FormSpace} {R : ℝ}

/-- Connections which are constant far out have bounded energy. -/
theorem IsEndSystem.hasBoundedEnergy [BoundarylessManifold I M]
    (h : IsEndSystem τ fun k => (Φ k).toEnd)
    (hA : F.IsConnection A) {a : ∀ k, (Φ k).toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : ∀ k, (Φ k).bundle.IsConnection (a k))
    (hAa : ∀ k t y, R < (Φ k).toEnd.sign * t → A ((Φ k).toEnd.map (t, y)) = liftForm (a k y)) :
    F.HasBoundedEnergy τ A := by
  obtain ⟨C, hC⟩ := h.exists_volume_Icc_le
  choose K hK0 hK using fun k => (ha k).exists_energyDensity_pathForm_le
  obtain ⟨K', hK'⟩ := (finite_range K).bddAbove
  refine ⟨K' ^ 2 * C, (eventually_gt_atTop ⌈max R 0⌉₊).mono fun n hn => ?_⟩
  have hn' : max R 0 < n := (Nat.le_ceil _).trans_lt (Nat.cast_lt.2 hn)
  have h2 : T.volume {x | τ x ∈ Icc (n : ℝ) (n + 1)} ≤ C := by
    refine (measure_mono fun x hx => ?_).trans ((hC n (n + 1)).trans_eq (by simp))
    exact ⟨((le_max_right _ _).trans_lt hn').trans_le hx.1, hx⟩
  refine (Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const (C := K' ^ 2)
    (h2.trans_lt ENNReal.coe_lt_top) fun x hx => ?_).trans ?_)
  · have hx' := max_lt_iff.1 (hn'.trans_le hx.1)
    obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq hx'.2
    rw [h.apply_map k p hp] at hx'
    rw [Real.norm_of_nonneg (F.energyDensity_nonneg A _),
      ← QuaternionBundle.energyDensity_comp (F' := (Φ k).bundle.cylinder) (Φ k).isIdentification hp
      (hA.1.isDiffAt _)]
    have h3 : (Φ k).bundle.cylinder.energyDensity (A ∘ (Φ k).toEnd.map) p =
        (Φ k).bundle.cylinder.energyDensity (pathForm fun _ => a k) p := by
      simp only [QuaternionBundle.energyDensity, QuaternionBundle.curvature_congr
        ((Φ k).comp_map_eventuallyEq (hAa k) hx'.1)]
    rw [h3]
    exact (Real.sqrt_le_left ((hK0 k).trans (hK' ⟨k, rfl⟩))).1
      ((hK k p).2.trans (hK' ⟨k, rfl⟩))
  · exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ENNReal.coe_ne_top h2) (sq_nonneg _)

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {P : Perturbation F} {C : ℝ≥0}

omit [Finite κ] in
/-- The linearised equation differs from the principal part of the deformation operator by a term of
lower order. -/
theorem IsEndSystem.isLowerTerm_sliceDeriv_sub (h : IsEndSystem τ fun k => (Φ k).toEnd)
    (hP : ∀ k, (Φ k).IsSliceTermAfter P.toFun R) (hA : F.IsConnection A)
    (hAb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C) :
    F.imaginaryForms.IsLowerTerm
      (P.sliceDeriv hA hAb hC 0 - F.imaginaryForms.diracOperator imaginarySymbol 0) := by
  obtain ⟨hm, e⟩ := P.exists_sliceDeriv_eq hA hC hAb
  have h1 : P.sliceDeriv hA hAb hC 0 - F.imaginaryForms.diracOperator imaginarySymbol 0 =
      (fieldMulL T.volume _ hm + P.valueDeriv hA hC) ∘L F.imaginaryForms.jetValue :=
    ContinuousLinearMap.ext fun K => by
      rw [e]
      exact sub_eq_of_eq_add' (MetricBundle.diracOperator_eq_add K)
  rw [h1]
  exact F.imaginaryForms.isLowerTerm_comp_jetValue h.contMDiff h.isCompact_le
    ((PropertyP.isLayered_fieldMulL hm τ).add (h.isLayered_valueDeriv (R := max R 1)
      (lt_max_of_lt_right one_pos) (fun k A hA t y ht => hP k A hA t y
        ((le_max_left _ _).trans_lt ht)) hA hC))

/-- **Index and charge** for two operators which are carried to each other far out, by each gauge
transformation which carries one connection to the other one there. -/
theorem QuaternionBundle.exists_index_eq_add [I.Boundaryless] (hE : finrank ℝ E = 4)
    (hτ : PropertyP.IsExhaustion T.frame τ) (hA : F.IsConnection A) (hB : F.IsConnection B)
    (hAb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hBb : ∃ K, ∀ x, ‖B x‖ ≤ K) {v : M → ℍ[ℝ]} (hv : F.IsSmooth v)
    {K : Set M} (hK : IsCompact K) (hvK : ∀ y ∉ K, ‖v y‖ = 1 ∧ F.gaugeTransform v A y = B y)
    {X Y : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hX : F.imaginaryForms.IsLowerTerm (X - F.imaginaryForms.diracOperator imaginarySymbol 0))
    (hY : F.imaginaryForms.IsLowerTerm (Y - F.imaginaryForms.diracOperator imaginarySymbol 0))
    (hX' : X.IsFredholm) (hY' : Y.IsFredholm)
    (hXY : ∀ w L, F.IsSmooth w → IsCompact L → (∀ x ∉ L, ‖w x‖ = 1) →
      (∀ x ∉ L, F.gaugeTransform w A x = B x) → F.IsConjugateFar w Y X)
    (hEA : F.HasBoundedEnergy τ A) (hEB : F.HasBoundedEnergy τ B)
    (hiA : Integrable (F.chargeDensity A) T.volume)
    (hiB : Integrable (F.chargeDensity B) T.volume) :
    ∃ k : ℤ, Y.toLinearMap.index = X.toLinearMap.index + 8 * k ∧ F.charge B - F.charge A = k := by
  -- the gauge transformation far out, as a section in general position
  obtain ⟨w, L, hw, hL, hwL, hr, hfin⟩ := F.exists_isRegularAt hE hv hK fun y hy =>
    norm_ne_zero_iff.1 ((hvK y hy).1.trans_ne one_ne_zero)
  have hS := hL.union hK
  have hwS : ∀ y ∉ L ∪ K, ‖w y‖ = 1 ∧ F.gaugeTransform w A y = B y := fun y hy => by
    obtain ⟨h1, h2⟩ := not_or.1 hy
    have h3 : w =ᶠ[𝓝 y] v := by
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds h1] with z hz using (hwL z hz).1
    rw [h3.self_of_nhds, QuaternionBundle.gaugeTransform_congr h3]
    exact hvK y h2
  have hwC : ∃ D : ℝ, ∀ y ∉ L ∪ K, ∀ i, ‖F.deriv i w y‖ ≤ D := by
    obtain ⟨a, ha⟩ := hAb
    obtain ⟨b, hb⟩ := hBb
    refine ⟨b + a, fun y hy i => ?_⟩
    obtain ⟨h1, h2⟩ := hwS y hy
    have h3 : F.deriv i w y = w y * B y i - A y i * w y := by
      rw [← h2, QuaternionBundle.gaugeTransform_apply, mul_assoc, ← mul_add,
        mul_inv_cancel_left₀ (norm_ne_zero_iff.1 (h1.trans_ne one_ne_zero)), add_sub_cancel_left]
    rw [h3]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, h1, one_mul]
      exact (PiLp.norm_apply_le _ i).trans (hb y)
    · rw [norm_mul, h1, mul_one]
      exact (PiLp.norm_apply_le _ i).trans (ha y)
  obtain ⟨D, hD⟩ := hwC
  have key := QuaternionBundle.index_eq_add_sum hE hw hr hfin hS (fun y hy => (hwS y hy).1) hD hX hY
    hX' hY' (hXY w _ hw hS (fun y hy => (hwS y hy).1) fun y hy => (hwS y hy).2)
  have hm (p : ℝ≥0∞) : MemLp (fun y => B y - F.gaugeTransform w A y) p
      (T.volume.restrict (L ∪ K)ᶜ) := by
    refine MemLp.zero.ae_eq ?_
    filter_upwards [ae_restrict_mem hS.measurableSet.compl] with y hy
    rw [(hwS y hy).2, sub_self]
    rfl
  have h1 := QuaternionBundle.integral_chargeDensity_sub_eq_sum hE hτ hA hB hw hr hfin hS
    (fun y hy => (hwS y hy).1) (hm 2) (hm 4) hEA hEB (hiB.sub hiA)
  rw [integral_sub hiB hiA] at h1
  refine ⟨_, key, ?_⟩
  rw [QuaternionBundle.charge, QuaternionBundle.charge, ← mul_sub, h1]
  push_cast
  field_simp

/-- **Index and charge**: the difference of the indices at two connections with the same limits is
eight times the difference of their charges. -/
theorem QuaternionBundle.Ends.index_sliceDeriv_sub [I.Boundaryless] (hE : finrank ℝ E = 4)
    {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε) (hN : ∀ k, (N k).term.IsRegular)
    (hP : ∃ R, ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R) (hA : F.IsConnection A)
    (hB : F.IsConnection B) (hAb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hBb : ∃ K, ∀ x, ‖B x‖ ≤ K)
    (hC : F.imaginaryForms.IsEmbedded C) {x : ∀ k, (N k).CriticalClass}
    (hAx : ∀ k, (W.toEnd k).IsConstantAfter A (x k) R)
    (hBx : ∀ k, (W.toEnd k).IsConstantAfter B (x k) R) :
    ((P.sliceDeriv hB hBb hC 0).toLinearMap.index : ℝ) -
      (P.sliceDeriv hA hAb hC 0).toLinearMap.index = 8 * (F.charge B - F.charge A) := by
  have h : IsEndSystem W.time fun k => (W.toEnd k).toEnd := W.isEndSystem
  obtain ⟨R', hR'⟩ := hP
  obtain ⟨v, K, hv, hK, hvK⟩ := h.exists_gaugeTransform_eq hAx hBx
  choose a ha hAa using hAx
  choose b hb hBb' using hBx
  have hF {A : M → FormSpace} (hA : F.IsConnection A) (hAb : ∃ K, ∀ x, ‖A x‖ ≤ K)
      {a : ∀ k, {a // (W.toEnd k).term.IsCritical a}}
      (hAa : ∀ k t y, R < (W.toEnd k).toEnd.sign * t →
        A ((W.toEnd k).toEnd.map (t, y)) = liftForm ((a k).1 y)) :
      (P.sliceDeriv hA hAb hC 0).IsFredholm :=
    h.isFredholm_sliceDeriv (R := max 1 (max R R')) (lt_max_of_lt_left one_pos)
      (fun k A hA t y ht =>
        hR' k A hA t y (((le_max_right _ _).trans (le_max_right _ _)).trans_lt ht))
      hA hC (b := fun k => (a k).1) (fun k => (a k).2.1) hAb
      (fun k t y ht => hAa k t y (((le_max_left _ _).trans (le_max_right _ _)).trans_lt ht))
      fun k v hv => hN k _ (a k).2 v hv
  obtain ⟨k, h1, h2⟩ := QuaternionBundle.exists_index_eq_add hE h.isExhaustion hA hB hAb hBb hv hK
    hvK (h.isLowerTerm_sliceDeriv_sub hR' hA hAb hC) (h.isLowerTerm_sliceDeriv_sub hR' hB hBb hC)
    (hF hA hAb hAa) (hF hB hBb hBb') (fun w L hw hL => h.isConjugateFar_sliceDeriv hR' hA hB hAb hBb
      hC hw hL) (h.hasBoundedEnergy hA (fun k => (a k).2.1) hAa)
    (h.hasBoundedEnergy hB (fun k => (b k).2.1) hBb')
    (h.integrable_chargeDensity hA (fun k => (a k).2.1) hAa)
    (h.integrable_chargeDensity hB (fun k => (b k).2.1) hBb')
  rw [h1, h2]
  push_cast
  ring

end FurtherProofs.InstantonKnot
