/-
The translations and the ends of a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.End
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The ends of a cylinder

The cylinder `ℝ × N` over a closed manifold is invariant under translations in time, with all
bundles which come from the slice.  It has two ends: the times after `1` and those before `-1`.

## Main definitions

* `FurtherProofs.InstantonKnot.translate`: the translations.
* `FurtherProofs.InstantonKnot.MetricFrame.cylinderEnd`: the ends.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isIdentification_translate`: translations preserve
  the bundles.
* `FurtherProofs.InstantonKnot.MetricFrame.exists_isEndSystem_cylinder`: the two ends make up the
  cylinder, up to a compact set.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The translation of a cylinder by the time `c`. -/
def translate (N : Type*) [TopologicalSpace N] (c : ℝ) : OpenPartialHomeomorph (ℝ × N) (ℝ × N) :=
  ((Homeomorph.addRight c).prodCongr (Homeomorph.refl N)).toOpenPartialHomeomorph

section Translate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n}

/-- Translations preserve the metric. -/
theorem MetricFrame.isIdentification_translate (T : MetricFrame I N n) (c : ℝ) :
    T.cylinder.IsIdentification T.cylinder (translate N c) where
  contMDiffOn := (((contMDiff_id.add contMDiff_const).prodMap contMDiff_id :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ (Prod.map (· + c) id))).contMDiffOn
  contMDiffOn_symm := (((contMDiff_id.add contMDiff_const).prodMap contMDiff_id :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ (Prod.map (· + -c) id))).contMDiffOn
  mfderiv_frame i p _ := by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (· + c) p.1 (ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id p.1).add_const c).hasMFDerivAt
    have h2 := (h1.prodMap (hasMFDerivAt_id (I := I) p.2)).mfderiv
    rw [h1.mfderiv, mfderiv_id] at h2
    exact (congrArg (fun L : ℝ × E →L[ℝ] ℝ × E => L (cylinderFrame T.frame i p)) h2).trans
      (Fin.cases rfl (fun _ => rfl) i)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Translations preserve the bundles which come from the slice. -/
theorem MetricBundle.isIdentification_translate (F : MetricBundle T V) (c : ℝ) :
    F.cylinder.IsIdentification F.cylinder (translate N c) where
  toIsIdentification := T.isIdentification_translate c
  contMDiffAt_transition _ hk hl := F.cylinder.contMDiffAt_change hk hl
  transition_form {k l p} i v _ hk hl := by
    refine (F.cylinder.turn_form k l i p v hk hl).trans (congrArg₂ (· + ·) ?_ ?_)
    · exact frameDeriv_fun_apply_const _ i
        ((F.cylinder.contMDiffAt_change (x := p) hk hl).mdifferentiableAt (by simp)) v
    · exact Fin.cases rfl (fun _ => rfl) i

end Translate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [CompactSpace N] [T2Space N] {n : ℕ}

namespace MetricFrame

variable (T : MetricFrame I N n)

/-- The end of the cylinder with times of the sign `ε`. -/
def cylinderEnd (ε : ℝ) (hε : ε * ε = 1) : T.cylinder.End I where
  Slice := N
  frame := T
  sign := ε
  sign_mul_self := hε
  map := (translate N ε).restrOpen {p | 0 < ε * p.1}
    (isOpen_lt continuous_const (continuous_const.mul continuous_fst))
  mem_source_map p := and_iff_right (mem_univ p)
  isIdentification :=
    { contMDiffOn := (T.isIdentification_translate ε).contMDiffOn.mono inter_subset_left
      contMDiffOn_symm := (T.isIdentification_translate ε).contMDiffOn_symm.mono inter_subset_left
      mfderiv_frame i p hp := (T.isIdentification_translate ε).mfderiv_frame i p hp.1 }

theorem mem_target_cylinderEnd {ε : ℝ} (hε : ε * ε = 1) (p : ℝ × N) :
    p ∈ (T.cylinderEnd ε hε).map.target ↔ 1 < ε * p.1 := by
  refine (and_iff_right (mem_univ p)).trans ?_
  show 0 < ε * (p.1 + -ε) ↔ _
  rw [mul_add, mul_neg, hε, ← sub_eq_add_neg, sub_pos]

/-- **The two ends of the cylinder.** -/
theorem exists_isEndSystem_cylinder : ∃ τ, IsEndSystem τ fun b : Bool =>
    T.cylinderEnd (bif b then 1 else -1) (by cases b <;> norm_num) := by
  let s (t : ℝ) : ℝ := 2 * Real.smoothTransition ((t + 1) / 2) - 1
  have hs : ContDiff ℝ ∞ s := (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const 2))).sub contDiff_const
  have h1 (t : ℝ) (ht : 1 < |t|) : t * s t = |t| := by
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h] at ht ⊢
      simp only [s]
      rw [Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    · rw [abs_of_neg h] at ht ⊢
      simp only [s]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
      ring
  have h2 (t : ℝ) : |s t| ≤ 1 :=
    abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg ((t + 1) / 2)],
      by linarith [Real.smoothTransition.le_one ((t + 1) / 2)]⟩
  have h3 (t : ℝ) : 0 < t * s t - 1 ↔ 1 < |t| := by
    refine ⟨fun h => not_le.1 fun ht => ?_, fun h => by linarith [h1 t h]⟩
    have := (le_abs_self _).trans_eq (abs_mul t (s t))
    nlinarith [h2 t, abs_nonneg t]
  have h4 {ε t : ℝ} (hε : ε * ε = 1) (ht : 0 < ε * t) : (t + ε) * s (t + ε) - 1 = ε * t := by
    have h := abs_mul ε (t + ε)
    rw [show |ε| = 1 from (T.cylinderEnd ε hε).abs_sign, one_mul, mul_add, hε,
      abs_of_pos (by linarith)] at h
    rw [h1 _ (by linarith), ← h, add_sub_cancel_right]
  refine ⟨fun p => p.1 * s p.1 - 1, ((contDiff_id.mul hs).sub contDiff_const).comp_contMDiff
    contMDiff_fst, fun R => ?_, fun b p hp => ?_, ?_, fun b c hbc => disjoint_left.2 fun p hp hp' =>
    ?_⟩
  · refine ((isCompact_Icc (a := -(|R| + 1)) (b := |R| + 1)).prod isCompact_univ).of_isClosed_subset
      (isClosed_le (((continuous_id.mul hs.continuous).sub continuous_const).comp continuous_fst)
        continuous_const) fun p hp => ⟨abs_le.1 (le_of_not_gt fun h => ?_), mem_univ _⟩
    have hp' : p.1 * s p.1 - 1 ≤ R := hp
    linarith [le_abs_self R, h1 p.1 (by linarith [abs_nonneg R])]
  · exact h4 (by cases b <;> norm_num) ((MetricFrame.End.mem_source_map _ _).1 hp)
  · ext p
    simp [mem_target_cylinderEnd, h3, lt_abs, or_comm]
  · rw [mem_target_cylinderEnd] at hp hp'
    cases b <;> cases c <;> simp at hbc hp hp' <;> linarith

end MetricFrame

end FurtherProofs.InstantonKnot
