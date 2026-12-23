/-
The inequality of Sobolev on cylinders and on orbifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothFunction
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Piece

/-!
# The inequality of Sobolev on orbifolds with cylindrical ends

A cylinder is covered by the translates of a compact piece, so the inequality of Sobolev holds on
it.  An orbifold with cylindrical ends is covered by a compact set and parts of cylinders.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.exists_isSobolevPiece_cylinder`: cylinders.
* `FurtherProofs.Orbifold.IsEndSystem.exists_isSobolevPiece_univ`: orbifolds with ends.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open PropertyP (stepCutoff stepCutoff_eq_one stepCutoff_eq_zero)

private theorem enorm_sq_le {a b : ℝ} (h : |a| ≤ b) : ‖a‖ₑ ^ 2 ≤ (b.toNNReal ^ 2 : ℝ≥0) := by
  rw [ENNReal.coe_pow]
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [CompactSpace N] [T2Space N]
  [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]

/-- **The inequality of Sobolev on a cylinder.** -/
theorem MetricFrame.exists_isSobolevPiece_cylinder (T : MetricFrame I N 3) :
    ∃ C : ℝ≥0, T.cylinder.IsSobolevPiece univ C := by
  obtain ⟨C, hC⟩ := T.cylinder.exists_isSobolevPiece_of_isCompact
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod isCompact_univ)
  set f : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨D, hD⟩ := ((f.contDiff (n := (⊤ : ℕ∞))).continuous_deriv
    (by simp)).bounded_above_of_compact_support f.hasCompactSupport.deriv
  have hf (m : ℤ) : ContDiff ℝ ∞ fun t : ℝ => f (t - m) :=
    f.contDiff.comp (contDiff_id.sub contDiff_const)
  have hb (m : ℤ) (p : ℝ × N) : ‖f (p.1 - m)‖ₑ ^ 2 +
      ∑ i, ‖T.cylinder.frameDeriv i (fun p => f (p.1 - m)) p‖ₑ ^ 2 =
        ‖f (p.1 - m)‖ₑ ^ 2 + ‖deriv f (p.1 - m)‖ₑ ^ 2 := by
    have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
        (fun p : ℝ × Cover I N => f (p.1 - m)) (p.1, lift p.2) :=
      ((hf m).contMDiff.comp contMDiff_fst).mdifferentiableAt (by simp)
    have h2 : T.cylinder.frameDeriv 0 (fun p => f (p.1 - m)) p = deriv f (p.1 - m) :=
      (InstantonKnot.frameDeriv_cylinderFrame_zero (e := T.cover.frame) h1).trans
        (deriv_comp_sub_const (f := f) (m : ℝ) p.1)
    have h3 (i : Fin 3) : T.cylinder.frameDeriv i.succ (fun p => f (p.1 - m)) p = 0 :=
      (InstantonKnot.frameDeriv_cylinderFrame_succ (e := T.cover.frame) h1 i).trans
        (Manifold.frameDeriv_fun_const T.cover.frame i (f (p.1 - m)) (lift p.2))
    rw [Fin.sum_univ_succ, h2]
    simp [h3]
  refine ⟨_, IsSobolevPiece.of_cutoffs (κ := ℤ)
    (χ := fun (m : ℤ) (p : ℝ × N) => f (p.1 - m))
    (P := fun (m : ℤ) => {p : ℝ × N | p.1 - m ∈ Icc (-1 : ℝ) 1}) (C := C)
    (K := 2 * (1 + D.toNNReal ^ 2)) (fun m => (hf m).contMDiff.comp contMDiff_fst) (fun p _ => ?_)
    (fun p => ?_) (fun m => inter_subset_right.trans (closure_minimal (fun p hp => ?_) ?_))
    fun m => ?_⟩
  · refine ⟨round p.1, f.one_of_mem_closedBall ?_⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    exact abs_sub_round p.1
  · simp only [hb]
    have h0 (m : ℤ) (hm : m ∉ Finset.Icc ⌊p.1⌋ (⌊p.1⌋ + 1)) : f (p.1 - m) = 0 := by
      refine f.zero_of_le_dist ?_
      rw [dist_zero_right, Real.norm_eq_abs, le_abs]
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
      have h1 := Int.floor_le p.1
      have h2 := Int.lt_floor_add_one p.1
      rcases hm with hm | hm
      · have h3 : (m : ℝ) + 1 ≤ ⌊p.1⌋ := by exact_mod_cast hm
        left
        change 1 ≤ _
        linarith
      · have h3 : (⌊p.1⌋ : ℝ) + 1 + 1 ≤ m := by exact_mod_cast hm
        right
        change 1 ≤ _
        linarith
    have h2 (m : ℤ) (hm : m ∉ Finset.Icc ⌊p.1⌋ (⌊p.1⌋ + 1)) : deriv f (p.1 - m) = 0 :=
      IsLocalMin.deriv_eq_zero (Eventually.of_forall fun t => (h0 m hm).trans_le f.nonneg)
    rw [tsum_eq_sum (s := Finset.Icc ⌊p.1⌋ (⌊p.1⌋ + 1)) fun m hm => by simp [h0 m hm, h2 m hm]]
    refine (Finset.sum_le_card_nsmul _ _ ((1 + D.toNNReal ^ 2 : ℝ≥0) : ℝ≥0∞) fun m _ => ?_).trans ?_
    · rw [ENNReal.coe_add]
      refine add_le_add ((enorm_sq_le (b := 1) ?_).trans (by simp)) (enorm_sq_le (hD _))
      rw [abs_of_nonneg f.nonneg]
      exact f.le_one
    · rw [Int.card_Icc, nsmul_eq_mul, ENNReal.coe_mul]
      have h3 : (⌊p.1⌋ + 1 + 1 - ⌊p.1⌋).toNat = 2 := by omega
      rw [h3]
      simp
  · have h1 : dist (p.1 - m) 0 < 1 := by
      by_contra! h1
      exact hp (f.zero_of_le_dist h1)
    rw [dist_zero_right, Real.norm_eq_abs, abs_lt] at h1
    exact ⟨h1.1.le, h1.2.le⟩
  · exact isClosed_Icc.preimage (continuous_fst.sub continuous_const)
  · refine ((T.isIdentification_translate (-m)).isSobolevPiece hC).mono (fun p hp => ?_) le_rfl
    exact ⟨mem_univ p, hp, mem_univ _⟩

end Cylinder

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {n : ℕ} {T : MetricFrame I X (n + 1)}
  {κ : Type*} {Φ : κ → T.End J} {τ : X → ℝ} {k : κ} {x : X}

/-- A function of the time on one end, which vanishes elsewhere. -/
private def endCutoff (Φ : κ → T.End J) (τ : X → ℝ) (k : κ) : X → ℝ :=
  (Φ k).map.target.indicator fun x => 1 - stepCutoff (1 / 2) (τ x)

omit [I.Boundaryless] in
private theorem endCutoff_eventuallyEq (hx : x ∈ (Φ k).map.target) :
    endCutoff Φ τ k =ᶠ[𝓝 x] fun x => 1 - stepCutoff (1 / 2) (τ x) := by
  filter_upwards [(Φ k).map.open_target.mem_nhds hx] with y hy
  exact indicator_of_mem hy _

variable (h : IsEndSystem τ Φ)
include h

omit [I.Boundaryless] in
private theorem endCutoff_eventuallyEq_zero (hx : x ∉ (Φ k).map.target) :
    endCutoff Φ τ k =ᶠ[𝓝 x] fun _ => 0 := by
  rcases lt_or_ge (τ x) (1 / 2) with h1 | h1
  · filter_upwards [(isOpen_lt h.contMDiff.continuous continuous_const).mem_nhds h1] with y hy
    refine indicator_apply_eq_zero.2 fun _ => ?_
    rw [stepCutoff_eq_one (le_of_lt hy), sub_self]
  · obtain ⟨l, hl⟩ := mem_iUnion.1 (h.iUnion_target.symm ▸ (one_half_pos.trans_le h1 : 0 < τ x) :
      x ∈ ⋃ l, (Φ l).map.target)
    have hkl : l ≠ k := fun hkl => hx (hkl ▸ hl)
    filter_upwards [(Φ l).map.open_target.mem_nhds hl] with y hy
    exact indicator_of_notMem (disjoint_left.1 (h.disjoint hkl) hy) _

private theorem isBoundedCutoff_endCutoff (k : κ) : T.IsBoundedCutoff (endCutoff Φ τ k) := by
  have h1 := h.isExhaustion.isBoundedCutoff_one_sub_step (1 / 2)
  obtain ⟨C, hC⟩ := h1.exists_bound
  refine ⟨isSmoothFunction_iff.2 fun x => ?_, C, fun x => ?_⟩
  · by_cases hx : x ∈ (Φ k).map.target
    · exact (h1.contMDiff.isSmoothFunctionAt x).congr_of_eventuallyEq (endCutoff_eventuallyEq hx)
    · exact ((isSmoothFunction_const 0).isSmoothFunctionAt x).congr_of_eventuallyEq
        (endCutoff_eventuallyEq_zero h hx)
  · by_cases hx : x ∈ (Φ k).map.target
    · rw [(endCutoff_eventuallyEq hx).self_of_nhds]
      refine ⟨(hC x).1, fun i => ?_⟩
      rw [T.frameDeriv_congr i (endCutoff_eventuallyEq hx)]
      exact (hC x).2 i
    · have h2 := endCutoff_eventuallyEq_zero h hx
      have h3 : 0 ≤ C := (abs_nonneg _).trans (hC x).1
      refine ⟨by rwa [h2.self_of_nhds, abs_zero], fun i => ?_⟩
      rwa [T.frameDeriv_congr i h2, T.frameDeriv_fun_const, abs_zero]

end Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I X 4} {κ : Type*} [Finite κ]
  {Φ : κ → T.End J} {τ : X → ℝ}

/-- **The inequality of Sobolev on an orbifold with cylindrical ends.** -/
theorem IsEndSystem.exists_isSobolevPiece_univ (h : IsEndSystem τ Φ) :
    ∃ C : ℝ≥0, T.IsSobolevPiece univ C := by
  refine MetricFrame.IsSobolevPiece.exists_of_cutoffs
    (χ := fun o : Option κ => o.elim (fun x => stepCutoff 2 (τ x)) (endCutoff Φ τ))
    (Option.rec (h.isExhaustion.isBoundedCutoff_step 2) fun k => isBoundedCutoff_endCutoff h k)
    (fun x _ => ?_) (Option.rec ?_ fun k => ?_)
  · rcases le_or_gt (τ x) 2 with h1 | h1
    · exact ⟨none, stepCutoff_eq_one h1⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (h.iUnion_target.symm ▸ (two_pos.trans h1 : 0 < τ x) :
        x ∈ ⋃ l, (Φ l).map.target)
      have h2 : stepCutoff (1 / 2) (τ x) = 0 := stepCutoff_eq_zero (by linarith)
      exact ⟨some k, (endCutoff_eventuallyEq hk).self_of_nhds.trans (sub_eq_self.2 h2)⟩
  · obtain ⟨C, hC⟩ := T.exists_isSobolevPiece_of_isCompact (h.isCompact_le 3)
    refine ⟨C, hC.mono (closure_minimal (fun x hx => ?_)
      (isClosed_le h.contMDiff.continuous continuous_const)) le_rfl⟩
    by_contra h1
    have h2 : 3 < τ x := not_le.1 h1
    exact hx (stepCutoff_eq_zero (by linarith))
  · obtain ⟨C, hC⟩ := (Φ k).frame.exists_isSobolevPiece_cylinder
    refine ⟨C, ((Φ k).isIdentification.symm.isSobolevPiece hC).mono (fun x hx => ?_) le_rfl⟩
    refine ⟨by_contra fun h1 => ?_, mem_univ _⟩
    exact notMem_tsupport_iff_eventuallyEq.2 (endCutoff_eventuallyEq_zero h h1) hx

end FurtherProofs.Orbifold
