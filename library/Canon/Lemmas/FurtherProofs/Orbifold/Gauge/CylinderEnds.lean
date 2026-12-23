/-
The translations and the ends of a cylinder over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.End

/-!
# The ends of a cylinder over an orbifold

The cylinder over a closed orbifold is invariant under translations in time, with all bundles which
come from the slice.  It has two ends: the times after `1` and those before `-1`.

## Main definition

* `FurtherProofs.Orbifold.MetricFrame.cylinderEnd`: the ends.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isIdentification_translate`: translations preserve the
  bundles.
* `FurtherProofs.Orbifold.MetricFrame.exists_isEndSystem_cylinder`: the two ends make up the
  cylinder, up to a compact set.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (translate)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section Translate

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- Translations lift to the manifold over the cylinder. -/
private theorem isLift_translate (c : ℝ) (p : ℝ × X) :
    OrbifoldSpace.IsLift (I := 𝓘(ℝ, ℝ).prod I) (I' := 𝓘(ℝ, ℝ).prod I) (translate X c) p
      (translate (Cover I X) c) where
  contMDiffOn := ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd).contMDiffOn
  contMDiffOn_symm := ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd).contMDiffOn
  lift_mem_source := mem_univ (α := ℝ × Cover I X) _
  apply_lift := rfl
  proj_mem_source _ := mem_univ _
  proj_apply _ := rfl
  mem_regular_iff _ := Iff.rfl

/-- Translations preserve the metric. -/
theorem MetricFrame.isIdentification_translate (T : MetricFrame I X n) (c : ℝ) :
    T.cylinder.IsIdentification T.cylinder (translate X c) :=
  fun p _ => ⟨_, .of_cover (isLift_translate c p) (T.cover.isIdentification_translate c)⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Translations preserve the bundles which come from the slice. -/
theorem MetricBundle.isIdentification_translate (F : MetricBundle T V) (c : ℝ) :
    F.cylinder.IsIdentification F.cylinder (translate X c) :=
  fun p _ => ⟨_, .of_cover (isLift_translate c p) (F.cover.isIdentification_translate c)⟩

end Translate

/-- A smooth function on the line which is `|t| - 1` at its positive values. -/
private theorem exists_time : ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ t, 1 < |t| → σ t = |t| - 1) ∧
    ∀ t, 0 < σ t → 1 < |t| := by
  let s (t : ℝ) : ℝ := 2 * Real.smoothTransition ((t + 1) / 2) - 1
  have hs : ContDiff ℝ ∞ s := (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const 2))).sub contDiff_const
  refine ⟨fun t => t * s t - 1, (contDiff_id.mul hs).sub contDiff_const, fun t ht => ?_,
    fun t h => not_le.1 fun ht => ?_⟩
  · rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h] at ht ⊢
      simp only [s]
      rw [Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    · rw [abs_of_neg h] at ht ⊢
      simp only [s]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
      ring
  · have h1 : |s t| ≤ 1 := abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg ((t + 1) / 2)],
      by linarith [Real.smoothTransition.le_one ((t + 1) / 2)]⟩
    have h2 := (le_abs_self _).trans_eq (abs_mul t (s t))
    nlinarith [abs_nonneg t]

namespace MetricFrame

variable {X : Type} [TopologicalSpace X] [OrbifoldSpace I X] [CompactSpace X] [T2Space X] {n : ℕ}
  (T : MetricFrame I X n)

/-- The end of the cylinder with times of the sign `ε`. -/
def cylinderEnd (ε : ℝ) (hε : ε * ε = 1) : T.cylinder.End I where
  Slice := X
  frame := T
  sign := ε
  sign_mul_self := hε
  map := (translate X ε).restrOpen {p | 0 < ε * p.1}
    (isOpen_lt continuous_const (continuous_const.mul continuous_fst))
  mem_source_map p := and_iff_right (mem_univ p)
  isIdentification := (T.isIdentification_translate ε).restrOpen _

theorem mem_target_cylinderEnd {ε : ℝ} (hε : ε * ε = 1) (p : ℝ × X) :
    p ∈ (T.cylinderEnd ε hε).map.target ↔ 1 < ε * p.1 := by
  refine (and_iff_right (mem_univ p)).trans ?_
  show 0 < ε * (p.1 + -ε) ↔ _
  rw [mul_add, mul_neg, hε, ← sub_eq_add_neg, sub_pos]

/-- **The two ends of the cylinder.** -/
theorem exists_isEndSystem_cylinder : ∃ τ, IsEndSystem τ fun b : Bool =>
    T.cylinderEnd (bif b then 1 else -1) (by cases b <;> norm_num) := by
  obtain ⟨σ, hσ, h1, h2⟩ := exists_time
  have h3 {ε t : ℝ} (hε : ε * ε = 1) (ht : 0 < ε * t) : σ (t + ε) = ε * t := by
    have h := abs_mul ε (t + ε)
    rw [show |ε| = 1 from (T.cylinderEnd ε hε).abs_sign, one_mul, mul_add, hε,
      abs_of_pos (by linarith)] at h
    rw [h1 _ (by linarith), ← h, add_sub_cancel_right]
  refine ⟨fun p => σ p.1, hσ.contMDiff.comp contMDiff_fst, fun R => ?_, fun b p hp => ?_, ?_,
    fun b c hbc => disjoint_left.2 fun p hp hp' => ?_⟩
  · refine ((isCompact_Icc (a := -(|R| + 1)) (b := |R| + 1)).prod isCompact_univ).of_isClosed_subset
      (isClosed_le (hσ.continuous.comp continuous_fst) continuous_const) fun p hp =>
        ⟨abs_le.1 (le_of_not_gt fun h => ?_), mem_univ _⟩
    have hp' : σ p.1 ≤ R := hp
    rw [h1 p.1 (by linarith [abs_nonneg R])] at hp'
    linarith [le_abs_self R]
  · exact h3 (by cases b <;> norm_num) ((MetricFrame.End.mem_source_map _ _).1 hp)
  · ext p
    have h4 : 0 < σ p.1 ↔ 1 < |p.1| := ⟨h2 _, fun h => by linarith [h1 _ h]⟩
    simp [mem_target_cylinderEnd, h4, lt_abs, or_comm]
  · rw [mem_target_cylinderEnd] at hp hp'
    cases b <;> cases c <;> simp at hbc hp hp' <;> linarith

end MetricFrame

end FurtherProofs.Orbifold
