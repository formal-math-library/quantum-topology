/-
Operators over the cylinder of an orbifold whose terms depend on two times.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.DiagonalPaths
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineCylinder

/-!
# Switched operators

The terms of an equation on paths depend on two times.  In the second one they run along a path from
an early to a late end, in the first one they switch from one kind to another.  If the switch and the
path are far apart, the operator splits into one that only switches and one that only runs along the
path.

## Main definition

* `FurtherProofs.Orbifold.diagonalOperator γ B p q`: the operator with the terms
  `B (t + p, t + q)`.

## Main results

* `FurtherProofs.Orbifold.isSplitting_diagonalOperator`: **the operators split**.
* `FurtherProofs.Orbifold.diagonalOperator_mem`: the limits of their terms.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open InstantonKnot (IsSplitting diagonal diagonal_apply exists_forall_norm_sub_le
  tendsto_coe_add_atBot tendsto_coe_add_atTop tendsto_diagonal)
open MetricFrame.End (laterPieces)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle Ψ.frame V} {γ : Fin (n + 1) → V →L[ℝ] V}
  {B : C(EReal × EReal, Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))}

variable (γ B) in
/-- The operator over the cylinder with the terms `B (t + p, t + q)`. -/
def diagonalOperator (p q : EReal) :
    F.cylinder.jets →L[ℝ] Lp V 2 Ψ.frame.cylinder.volume :=
  F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V) (diagonal B p q)

variable (γ B) in
/-- **The operators split** if the first time is much later than the second one. -/
theorem isSplitting_diagonalOperator [I.Boundaryless] (hs : Ψ.sign = -1) (a : ℝ) :
    IsSplitting atTop (laterPieces V F.isIdentification_translate a)
      (fun r => diagonalOperator γ B ((2 * r - 2 * a : ℝ) : EReal) 0)
      ((diagonalOperator γ B ⊤ 0).prodMap (diagonalOperator γ B 0 ⊥)) := by
  have hr (m : ℝ) : ∀ᶠ r : Ioi (0 : ℝ) in atTop, m < (r : ℝ) / 2 :=
    (Tendsto.atTop_div_const two_pos (map_val_Ioi_atTop 0).le).eventually_gt_atTop m
  refine MetricBundle.isSplitting_lineOperator F.isIdentification_translate (fun ε hε => ?_)
    fun ε hε => ?_
  · obtain ⟨m, hm⟩ := exists_forall_norm_sub_le (B := B) hε
    filter_upwards [hr m] with r hr t ht
    rw [hs] at ht
    have h1 := (hm (t + (2 * r - 2 * a) : ℝ) (t + 0)).1 (EReal.coe_lt_coe_iff.2 (by linarith))
    rwa [EReal.coe_add, ← EReal.coe_add_top t] at h1
  · obtain ⟨m, hm⟩ := exists_forall_norm_sub_le (B := B.comp .prodSwap) hε
    filter_upwards [hr (m + 2 * a)] with r hr t ht
    rw [hs] at ht ⊢
    have h1 := (hm (t + -1 * (2 * r - 2 * a) : ℝ) (t + 0)).2 (EReal.coe_lt_coe_iff.2 (by linarith))
    rw [diagonal_apply, diagonal_apply, ← EReal.coe_add, neg_one_mul, neg_add_cancel_right,
      add_zero, add_zero, EReal.add_bot]
    rwa [neg_one_mul, add_zero] at h1

/-- The limits of the terms. -/
theorem diagonalOperator_mem (hs : Ψ.sign = -1) {p q p₀ q₀ p₁ q₁ : EReal}
    (hp₀ : Tendsto (fun t : ℝ => (t : EReal) + p) atTop (𝓝 p₀))
    (hq₀ : Tendsto (fun t : ℝ => (t : EReal) + q) atTop (𝓝 q₀))
    (hp₁ : Tendsto (fun t : ℝ => (t : EReal) + p) atBot (𝓝 p₁))
    (hq₁ : Tendsto (fun t : ℝ => (t : EReal) + q) atBot (𝓝 q₁)) :
    diagonalOperator γ B p q ∈ F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (B (p₀, q₀))
      (B (p₁, q₁)) := by
  refine ⟨_, ?_, ?_, rfl⟩
  · simpa only [hs, neg_one_mul] using! (tendsto_diagonal hp₀ hq₀).comp tendsto_neg_atBot_atTop
  · simpa only [hs, neg_one_mul] using! (tendsto_diagonal hp₁ hq₁).comp tendsto_neg_atTop_atBot

/-- The equation where the first time is late. -/
theorem diagonalOperator_top_mem (hs : Ψ.sign = -1) :
    diagonalOperator γ B ⊤ 0 ∈ F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (B (⊤, ⊤))
      (B (⊤, ⊥)) :=
  diagonalOperator_mem hs (tendsto_const_nhds.congr fun t => (EReal.coe_add_top t).symm)
    (tendsto_coe_add_atTop EReal.zero_ne_bot)
    (tendsto_const_nhds.congr fun t => (EReal.coe_add_top t).symm)
    (tendsto_coe_add_atBot EReal.zero_ne_top)

/-- The equation where the second time is early. -/
theorem diagonalOperator_bot_mem (hs : Ψ.sign = -1) :
    diagonalOperator γ B 0 ⊥ ∈ F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (B (⊤, ⊥))
      (B (⊥, ⊥)) :=
  diagonalOperator_mem hs (tendsto_coe_add_atTop EReal.zero_ne_bot)
    (tendsto_const_nhds.congr fun t => (EReal.add_bot (t : EReal)).symm)
    (tendsto_coe_add_atBot EReal.zero_ne_top)
    (tendsto_const_nhds.congr fun t => (EReal.add_bot (t : EReal)).symm)

end FurtherProofs.Orbifold
