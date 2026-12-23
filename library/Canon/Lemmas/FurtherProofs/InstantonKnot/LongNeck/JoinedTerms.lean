/-
Slice terms on the ends on both sides of a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CompactCutoff
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.HalfCuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.AttachedTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UnionTerms
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Slice terms on both sides of a long neck

An end of one manifold and an end of another one are joined in a long neck.  A bounded operator on
the square integrable sections over their slice acts on the sections over each half, far out on its
end.  If the middle of the neck is further out, both operators together act on the sections over the
whole manifold, since they commute with cutting in the neck.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.AreSides`: the far parts of two ends are the two sides of
  a long neck.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.AreSides.commutes`: **slice terms on both sides** commute
  with cutting the neck.
* `FurtherProofs.InstantonKnot.IsEndSystem.areSides_neck`: joined ends are the two sides.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

section Cutoffs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' L n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {j : OpenPartialHomeomorph L M} {δ : ℝ} {χ : L → ℝ} {χ' : M → ℝ}

/-- To cut off is adjoint to going back. -/
theorem MetricFrame.IsSharedCutoff.inner_cutLp_left (h : T'.IsSharedCutoff T j δ χ χ')
    (f : Lp V 2 T.volume) (g : Lp V 2 T'.volume) :
    ⟪h.cutLp V f, g⟫ = ⟪f, h.symm.cutLp V g⟫ := by
  have h1 : AEStronglyMeasurable (fun y => ⟪f y, h.symm.cutLp V g y⟫) T.volume :=
    (Lp.aestronglyMeasurable f).inner (Lp.aestronglyMeasurable _)
  have h2 : ∀ᵐ y ∂T.volume, y ∉ j.target → ⟪f y, h.symm.cutLp V g y⟫ = 0 := by
    filter_upwards [h.symm.coeFn_cutLp g] with y hy hyj
    rw [hy, h.symm.eq_zero hyj, zero_smul, inner_zero_right]
  have h3 : ∀ᵐ x ∂T'.volume, x ∉ j.source → ⟪h.cutLp V f x, g x⟫ = 0 := by
    filter_upwards [h.coeFn_cutLp f] with x hx hxj
    rw [hx, h.eq_zero hxj, zero_smul, inner_zero_left]
  rw [L2.inner_def, L2.inner_def, ← setIntegral_eq_integral_of_ae_compl_eq_zero h2,
    ← h.toIsIdentification.integral_comp h1, ← setIntegral_eq_integral_of_ae_compl_eq_zero h3]
  refine setIntegral_congr_ae j.open_source.measurableSet ?_
  filter_upwards [h.coeFn_cutLp f, h.toIsIdentification.ae_comp (h.symm.coeFn_cutLp g)]
    with x hx hx' hxj
  rw [hx, hx' hxj, j.left_inv hxj, h.apply_eq x hxj, real_inner_smul_left, real_inner_smul_right]

end Cutoffs

section Triple

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
  [IsManifold I₀ ∞ M₀] [MeasurableSpace M₀] [BorelSpace M₀]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁] [MeasurableSpace M₁] [BorelSpace M₁] [BoundarylessManifold I₁ M₁]
  [SigmaCompactSpace M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂] [MeasurableSpace M₂] [BorelSpace M₂] [BoundarylessManifold I₂ M₂]
  [SigmaCompactSpace M₂]
  {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃]
  [MeasurableSpace E₃] [BorelSpace E₃] {H₃ : Type*} [TopologicalSpace H₃]
  {I₃ : ModelWithCorners ℝ E₃ H₃} {M₃ : Type*} [TopologicalSpace M₃] [ChartedSpace H₃ M₃]
  [IsManifold I₃ ∞ M₃] [MeasurableSpace M₃] [BorelSpace M₃] [BoundarylessManifold I₃ M₃]
  [SigmaCompactSpace M₃] {n : ℕ} {T₀ : MetricFrame I₀ M₀ n} {T₁ : MetricFrame I₁ M₁ n}
  {T₂ : MetricFrame I₂ M₂ n} {T₃ : MetricFrame I₃ M₃ n} {j₁ : OpenPartialHomeomorph M₁ M₀}
  {j₂ : OpenPartialHomeomorph M₂ M₁} {j₃ : OpenPartialHomeomorph M₃ M₂} {δ₁ δ₂ δ₃ : ℝ}
  {χ₁ : M₁ → ℝ} {χ₁' : M₀ → ℝ} {χ₂ : M₂ → ℝ} {χ₂' : M₁ → ℝ} {χ₃ : M₃ → ℝ} {χ₃' : M₂ → ℝ}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {i : OpenPartialHomeomorph M₃ M₀} {k : OpenPartialHomeomorph M₃ M₃} {ε ε' : ℝ}
  {ξ : M₃ → ℝ} {ξ' : M₀ → ℝ} {η η' : M₃ → ℝ}

/-- **Functions which are cut off three times** and twice. -/
private theorem cutLp_cutLp_cutLp_eq (h₁ : T₁.IsSharedCutoff T₀ j₁ δ₁ χ₁ χ₁')
    (h₂ : T₂.IsSharedCutoff T₁ j₂ δ₂ χ₂ χ₂') (h₃ : T₃.IsSharedCutoff T₂ j₃ δ₃ χ₃ χ₃')
    (g : T₃.IsSharedCutoff T₀ i ε ξ ξ') (g' : T₃.IsSharedCutoff T₃ k ε' η η')
    (h : ∀ x, χ₃ x * (χ₂ (j₃ x) * χ₁ (j₂ (j₃ x))) = η x * ξ (k x) ∧
      (η x * ξ (k x) ≠ 0 → j₁ (j₂ (j₃ x)) = i (k x))) (f : Lp W 2 T₀.volume) :
    h₃.cutLp W (h₂.cutLp W (h₁.cutLp W f)) = g'.cutLp W (g.cutLp W f) := by
  refine Lp.ext ?_
  filter_upwards [h₃.coeFn_cutLp (h₂.cutLp W (h₁.cutLp W f)),
    h₃.toIsIdentification.ae_comp (h₁.coeFn_cutLp_cutLp h₂ f), g.coeFn_cutLp_cutLp g' f]
    with x hx hx' hx''
  have h1 : χ₃ x • h₂.cutLp W (h₁.cutLp W f) (j₃ x) =
      (χ₃ x * (χ₂ (j₃ x) * χ₁ (j₂ (j₃ x)))) • f (j₁ (j₂ (j₃ x))) := by
    by_cases hxj : x ∈ j₃.source
    · rw [hx' hxj, smul_smul]
    · rw [h₃.eq_zero hxj, zero_smul, zero_mul, zero_smul]
  rw [hx, h1, hx'', (h x).1]
  by_cases h0 : η x * ξ (k x) = 0
  · rw [h0, zero_smul, zero_smul]
  · rw [(h x).2 h0]

end Triple

section Across

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L]
  [SigmaCompactSpace L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I₂ R]
  [SigmaCompactSpace R]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} {C : Type*} [TopologicalSpace C] [ChartedSpace H₀ C]
  [IsManifold I₀ ∞ C] [MeasurableSpace C] [BorelSpace C] [BoundarylessManifold I₀ C]
  [SigmaCompactSpace C] {n : ℕ} {T : MetricFrame I M n} {T₁ : MetricFrame I₁ L n}
  {T₂ : MetricFrame I₂ R n} {T₀ : MetricFrame I₀ C n} {j₁ : OpenPartialHomeomorph L M}
  {j₂ : OpenPartialHomeomorph R M} {i₁ : OpenPartialHomeomorph C L}
  {i₂ : OpenPartialHomeomorph C R} {δ₁ δ₂ ε₁ ε₂ : ℝ} {χ₁ : L → ℝ} {χ₂ : R → ℝ} {χ₁' χ₂' : M → ℝ}
  {θ₁ θ₂ : C → ℝ} {θ₁' : L → ℝ} {θ₂' : R → ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- An operator over the cylinder acts in the same way on the ends of two manifolds. -/
private theorem cutLp_comm (h₁ : T₁.IsSharedCutoff T j₁ δ₁ χ₁ χ₁')
    (h₂ : T₂.IsSharedCutoff T j₂ δ₂ χ₂ χ₂') (c₁ : T₀.IsSharedCutoff T₁ i₁ ε₁ θ₁ θ₁')
    (c₂ : T₀.IsSharedCutoff T₂ i₂ ε₂ θ₂ θ₂') {t : Lp V 2 T₀.volume → Lp W 2 T₀.volume}
    {w : Lp V 2 T₀.volume → Lp V 2 T₀.volume} {z z' : Lp W 2 T₀.volume → Lp W 2 T₀.volume}
    (hw : ∀ f, c₂.cutLp V (h₂.cutLp V (h₁.symm.cutLp V f)) = w (c₁.cutLp V f))
    (hz : ∀ f, c₁.cutLp W (h₁.cutLp W (h₂.symm.cutLp W f)) = z' (c₂.cutLp W f))
    (hzz' : ∀ f g, ⟪z f, g⟫ = ⟪f, z' g⟫) (ht : ∀ f, t (w f) = z (t f)) (f : Lp V 2 T₁.volume) :
    c₂.symm.cutLp W (t (c₂.cutLp V (h₂.cutLp V (h₁.symm.cutLp V f)))) =
      h₂.cutLp W (h₁.symm.cutLp W (c₁.symm.cutLp W (t (c₁.cutLp V f)))) := by
  rw [hw, ht]
  refine ext_inner_right ℝ fun g => ?_
  rw [h₂.inner_cutLp_left, h₁.symm.inner_cutLp_left, c₁.symm.inner_cutLp_left,
    c₂.symm.inner_cutLp_left]
  exact (hzz' _ _).trans (congrArg _ (hz g).symm)

end Across

/-- The operator `t` commutes with cutting off by `θ`, where functions are moved by `i`. -/
private def CommutesWith {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
    {I₀ : ModelWithCorners ℝ E₀ H₀} {C : Type*} [TopologicalSpace C] [ChartedSpace H₀ C]
    [IsManifold I₀ ∞ C] [MeasurableSpace C] [BorelSpace C] [BoundarylessManifold I₀ C]
    [SigmaCompactSpace C] {n : ℕ} {T₀ : MetricFrame I₀ C n}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (t : Lp V 2 T₀.volume →L[ℝ] Lp W 2 T₀.volume) (i : OpenPartialHomeomorph C C) (θ : C → ℝ) :
    Prop :=
  ∃ δ θ', ∃ g : T₀.IsSharedCutoff T₀ i δ θ θ', (∀ f, t (g.cutLp V f) = g.cutLp W (t f)) ∧
    ∀ f, t (g.symm.cutLp V f) = g.symm.cutLp W (t f)

section Sides

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} {C : Type*} [TopologicalSpace C] [ChartedSpace H₀ C]
  [IsManifold I₀ ∞ C] {n : ℕ} {T : MetricFrame I M n} {T₁ : MetricFrame I₁ L n}
  {T₂ : MetricFrame I₂ R n} {T₀ : MetricFrame I₀ C n} {s t : L → ℝ} {s' t' : R → ℝ} {h h' : C → ℝ}
  {a r : ℝ}

namespace LongNeck

/-- The cylinder `C` is the end of `L` behind the neck `Y` and the end of `R` behind the neck `Z`.
Both ends are the two sides of one component of the neck `X` of a manifold.  There the points `p`
and `j p` of the cylinders agree. -/
structure AreSides (X : LongNeck T₁ s T₂ s' T r) (Y : LongNeck T₁ t T₀ h T₁ a)
    (Z : LongNeck T₂ t' T₀ h' T₂ a) (j : C ≃ₜ C) : Prop where
  three_mul_le : 3 * a ≤ r
  time_left (x : L) : Y.time x = t x - a
  time_right (x : R) : Z.time x = t' x - a
  eq_left (x : L) : 0 < t x → s x = t x
  eq_right (x : R) : 0 < t' x → s' x = t' x
  add_eq (p : C) : h p + h' (j p) = 4 * a - 2 * r
  apply_eq (p : C) : p ∈ Y.right.source → j p ∈ Z.right.source →
    X.left (Y.right p) = X.right (Z.right (j p))

namespace AreSides

variable {X : LongNeck T₁ s T₂ s' T r} {Y : LongNeck T₁ t T₀ h T₁ a} {Z : LongNeck T₂ t' T₀ h' T₂ a}
  {j : C ≃ₜ C} (e : AreSides X Y Z j)
include e

/-- The two sides in the other order. -/
theorem swap : AreSides X.swap Z Y j.symm where
  three_mul_le := e.three_mul_le
  time_left := e.time_right
  time_right := e.time_left
  eq_left := e.eq_right
  eq_right := e.eq_left
  add_eq p := by
    have h1 := e.add_eq (j.symm p)
    rw [j.apply_symm_apply] at h1
    linarith
  apply_eq p hp hp' := by
    have h1 := e.apply_eq (j.symm p) hp' ((j.apply_symm_apply p).symm ▸ hp)
    rw [j.apply_symm_apply] at h1
    exact h1.symm

/-- The time on the left half. -/
private theorem left {p : C} (hp : h p < 2 * a) :
    p ∈ Y.right.source ∧ s (Y.right p) = 2 * a - h p := by
  have h1 := Y.isNeckHalf_right.apply_eq p hp
  rw [e.time_left] at h1
  exact ⟨Y.isNeckHalf_right.source_eq.superset hp, by rw [e.eq_left _ (by linarith)]; linarith⟩

/-- The cut-off on the cylinder is one in the middle of the neck. -/
private theorem eq_one {p : C} (hp : h p ≤ 2 * a - r / 2) : neckLeft (h p / a - 1) = 1 := by
  have ha := Y.pos
  have h1 := e.three_mul_le
  refine neckLeft_eq_one ?_
  rw [sub_le_iff_le_add, div_le_iff₀ ha]
  linarith

/-- The cut-offs of a function on the left half, seen on the right half. -/
private theorem cross (p : C) : neckLeft (h' (j p) / a - 1) *
      (neckLeft (s' (Z.right (j p)) / r - 1) * neckLeft (X.time (X.right (Z.right (j p))) / r)) =
    neckLeft ((2 * a - h p) / r - 1) * neckLeft (1 - (2 * a - h p) / r) * neckLeft (h p / a - 1) ∧
      (neckLeft ((2 * a - h p) / r - 1) * neckLeft (1 - (2 * a - h p) / r) ≠ 0 →
        X.left.symm (X.right (Z.right (j p))) = Y.right p) := by
  have hr := X.pos
  have h1 := e.add_eq p
  have h2 (q : ℝ) : q / r - 1 = (q - r) / r := by rw [sub_div, div_self hr.ne']
  have h3 (q : ℝ) : 1 - q / r = (r - q) / r := by rw [sub_div, div_self hr.ne']
  have h4 {q : ℝ} (hq : r / 2 ≤ q) : neckLeft (q / r) = 0 :=
    neckLeft_eq_zero ((le_div_iff₀ hr).2 (by linarith))
  have h5 (hp : h' (j p) < 2 * a) (hp' : 2 * a - 2 * r < h' (j p)) :
      j p ∈ Z.right.source ∧ s' (Z.right (j p)) = 2 * a - h' (j p) ∧
        X.time (X.right (Z.right (j p))) = r - (2 * a - h' (j p)) := by
    obtain ⟨h6, h7⟩ := e.swap.left hp
    have h8 := X.isNeckHalf_right.apply_eq (Z.right (j p)) (by linarith)
    exact ⟨h6, h7, by linarith⟩
  rw [h2, h2, h3]
  rcases le_or_gt (2 * a - h p) (r / 2) with h6 | h6
  · rw [(e.swap.left (p := j p) (by linarith)).2, h4 (q := r - _) (by linarith),
      h4 (by linarith)]
    simp
  rcases le_or_gt (3 / 2 * r) (2 * a - h p) with h7 | h7
  · rw [h4 (q := 2 * a - h p - r) (by linarith)]
    rcases le_or_gt (2 * a) (h' (j p)) with h8 | h8
    · have h9 : 1 / 2 ≤ h' (j p) / a - 1 := by
        have := (le_div_iff₀ Y.pos).2 h8
        exact le_sub_iff_add_le.2 (le_trans (by norm_num) this)
      simp [neckLeft_eq_zero h9]
    · obtain ⟨-, -, h9⟩ := h5 h8 (by linarith)
      rw [h9, h4 (q := r - _) (by linarith)]
      simp
  obtain ⟨h8, h9, h10⟩ := h5 (by linarith) (by linarith)
  obtain ⟨h11, h12⟩ := e.left (p := p) (by linarith)
  refine ⟨?_, fun _ => ?_⟩
  · rw [e.eq_one (le_sub_comm.1 h6.le), e.swap.eq_one (by linarith), h9, h10,
      show 2 * a - h' (j p) - r = r - (2 * a - h p) by linarith,
      show r - (2 * a - h' (j p)) = 2 * a - h p - r by linarith]
    ring
  · rw [← e.apply_eq p h11 h8, X.left.left_inv (X.isNeckHalf_left.source_eq.superset
      (show s (Y.right p) < 2 * r by linarith))]

/-- The cut-offs of a function on the left half, seen on the left half. -/
private theorem stay (p : C) : neckLeft (h p / a - 1) *
      (neckLeft (s (Y.right p) / r - 1) * neckLeft (X.time (X.left (Y.right p)) / r)) =
    neckLeft ((2 * a - h p) / r - 1) ^ 2 * neckLeft (h p / a - 1) ∧
      (neckLeft ((2 * a - h p) / r - 1) ^ 2 * neckLeft (h p / a - 1) ≠ 0 →
        X.left.symm (X.left (Y.right p)) = Y.right p) := by
  have hr := X.pos
  rcases le_or_gt (2 * a) (h p) with h1 | h1
  · have h2 : 1 / 2 ≤ h p / a - 1 := by
      have := (le_div_iff₀ Y.pos).2 h1
      linarith
    simp [neckLeft_eq_zero h2]
  obtain ⟨-, h2⟩ := e.left h1
  rw [h2]
  rcases le_or_gt (2 * r) (2 * a - h p) with h3 | h3
  · have h4 : 1 / 2 ≤ (2 * a - h p) / r - 1 := by
      have := (le_div_iff₀ hr).2 h3
      linarith
    simp [neckLeft_eq_zero h4]
  · rw [← h2] at h3
    refine ⟨?_, fun _ => X.left.left_inv (X.isNeckHalf_left.source_eq.superset h3)⟩
    rw [X.isNeckHalf_left.apply_eq _ h3, h2, sub_div (2 * a - h p), div_self hr.ne']
    ring

/-- The cut-off between the two ends, seen from the right end. -/
private theorem eq_symm {δ : ℝ} {η η' : C → ℝ}
    (k : T₀.IsSharedCutoff T₀ j.toOpenPartialHomeomorph δ η η')
    (hη : ∀ p, η p = neckLeft ((2 * a - h p) / r - 1) * neckLeft (1 - (2 * a - h p) / r)) (q : C) :
    η' q = neckLeft ((2 * a - h' q) / r - 1) * neckLeft (1 - (2 * a - h' q) / r) := by
  obtain ⟨p, rfl⟩ := j.surjective q
  have h1 : (2 * a - h' (j p)) / r = 2 - (2 * a - h p) / r := by
    have h1 := e.add_eq p
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff X.pos.ne']
    linarith
  have h2 : η' (j p) = η p := k.apply_eq p (mem_univ p)
  rw [h2, hη, h1, mul_comm]
  congr 2 <;> ring

section Lp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L] [BorelSpace L]
  [BoundarylessManifold I₁ L] [SigmaCompactSpace L]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R] [BorelSpace R]
  [BoundarylessManifold I₂ R] [SigmaCompactSpace R]
  [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] [MeasurableSpace C] [BorelSpace C]
  [BoundarylessManifold I₀ C] [SigmaCompactSpace C] {δ δ' : ℝ} {η η' θ θ' : C → ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {i : OpenPartialHomeomorph C C}

omit [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I₂ R] [SigmaCompactSpace R] in
/-- **The part on the left end** of a function on the left half which is cut in the neck. -/
private theorem cutLp_stay (g : T₀.IsSharedCutoff T₀ i δ' θ θ') (hi : ∀ p, i p = p)
    (hθ : ∀ p, θ p = neckLeft ((2 * a - h p) / r - 1) ^ 2) (f : Lp V 2 T₁.volume) :
    Y.swap.isSharedCutoff.cutLp V (X.isSharedCutoff.cutLp V (X.isSharedCutoff.symm.cutLp V f)) =
      g.cutLp V (Y.swap.isSharedCutoff.cutLp V f) := by
  refine cutLp_cutLp_cutLp_eq _ _ _ _ _ (fun p => ?_) f
  rw [hi, hθ]
  exact e.stay p

omit [BoundarylessManifold I₁ L] [SigmaCompactSpace L] in
/-- **The part on the right end** of a function on the left half which is cut in the neck. -/
private theorem cutLp_cross (k : T₀.IsSharedCutoff T₀ j.toOpenPartialHomeomorph δ η η')
    (hη : ∀ p, η p = neckLeft ((2 * a - h p) / r - 1) * neckLeft (1 - (2 * a - h p) / r))
    (f : Lp V 2 T₁.volume) : Z.swap.isSharedCutoff.cutLp V
      (X.swap.isSharedCutoff.cutLp V (X.isSharedCutoff.symm.cutLp V f)) =
        k.symm.cutLp V (Y.swap.isSharedCutoff.cutLp V f) := by
  refine cutLp_cutLp_cutLp_eq _ _ _ _ _ (fun q => ?_) f
  obtain ⟨p, rfl⟩ := j.surjective q
  have h1 : j.toOpenPartialHomeomorph.symm (j p) = p := j.symm_apply_apply p
  have h2 : η' (j p) = η p := k.apply_eq p (mem_univ p)
  rw [h1, h2, hη]
  have h3 := e.cross p
  refine ⟨h3.1, fun h4 => h3.2 (left_ne_zero_of_mul h4)⟩

variable (t : Lp V 2 T₀.volume →L[ℝ] Lp W 2 T₀.volume)

/-- A slice term on the end of the left half commutes with cuts of the neck. -/
private theorem comm_left (g : T₀.IsSharedCutoff T₀ i δ' θ θ') (hi : ∀ p, i p = p)
    (hi' : ∀ p, i.symm p = p) (hθ : ∀ p, θ p = neckLeft ((2 * a - h p) / r - 1) ^ 2)
    (hθ' : ∀ p, θ' p = neckLeft ((2 * a - h p) / r - 1) ^ 2)
    (k : T₀.IsSharedCutoff T₀ j.toOpenPartialHomeomorph δ η η')
    (hη : ∀ p, η p = neckLeft ((2 * a - h p) / r - 1) * neckLeft (1 - (2 * a - h p) / r))
    (hg : ∀ f, t (g.cutLp V f) = g.cutLp W (t f)) (hk : ∀ f, t (k.cutLp V f) = k.cutLp W (t f))
    (f : Lp V 2 T₁.volume) (f' : Lp V 2 T₂.volume) :
    Y.swap.isSharedCutoff.symm.cutLp W (t (Y.swap.isSharedCutoff.cutLp V
      (X.isSharedCutoff.cutLp V (X.isSharedCutoff.symm.cutLp V f +
        X.swap.isSharedCutoff.symm.cutLp V f')))) =
      X.isSharedCutoff.cutLp W (X.isSharedCutoff.symm.cutLp W (Y.swap.isSharedCutoff.symm.cutLp W
          (t (Y.swap.isSharedCutoff.cutLp V f))) +
        X.swap.isSharedCutoff.symm.cutLp W (Z.swap.isSharedCutoff.symm.cutLp W
          (t (Z.swap.isSharedCutoff.cutLp V f')))) := by
  have h1 := cutLp_comm X.isSharedCutoff X.isSharedCutoff Y.swap.isSharedCutoff
    Y.swap.isSharedCutoff (t := t) (e.cutLp_stay g hi hθ) (e.cutLp_stay g.symm hi' hθ')
    (g.inner_cutLp_left) hg f
  have h2 := cutLp_comm X.swap.isSharedCutoff X.isSharedCutoff Z.swap.isSharedCutoff
    Y.swap.isSharedCutoff (t := t) (e.swap.cutLp_cross k.symm (e.eq_symm k hη)) (e.cutLp_cross k hη)
    (k.inner_cutLp_left) hk f'
  rw [map_add, map_add, map_add, map_add, h1, h2, map_add]

variable [T2Space M] [T2Space L] [T2Space R] [T2Space C] [FiniteDimensional ℝ V]
  {G : MetricBundle T V} {G₁ : MetricBundle T₁ V} {G₂ : MetricBundle T₂ V} {F : MetricBundle T₀ V}

/-- A slice term on both sides of the neck commutes with cutting the neck. -/
private theorem commutes_attach (hi : ∀ p, i p = p) (hs : i.source = univ)
    (h₁ : CommutesWith t i fun p => neckLeft ((2 * a - h p) / r - 1) ^ 2)
    (h₂ : CommutesWith t i fun p => neckLeft ((2 * a - h' p) / r - 1) ^ 2)
    (h₃ : CommutesWith t j.toOpenPartialHomeomorph
      fun p => neckLeft ((2 * a - h p) / r - 1) * neckLeft (1 - (2 * a - h p) / r))
    (hX₁ : G₁.IsIdentification G X.left) (hX₂ : G₂.IsIdentification G X.right)
    (hY : G₁.IsIdentification G₁ Y.left) (hY' : F.IsIdentification G₁ Y.right)
    (hZ : G₂.IsIdentification G₂ Z.left) (hZ' : F.IsIdentification G₂ Z.right) :
    (X.pieces W hX₁ hX₂).Commutes (((Y.pieces W hY hY').attach (t ∘L F.jetValue)).prodMap
      ((Z.pieces W hZ hZ').attach (t ∘L F.jetValue))) := by
  by_contra hG
  obtain ⟨δ, θ, g, hg, -⟩ := h₁
  obtain ⟨δ', θ', g', hg', -⟩ := h₂
  obtain ⟨δ'', η, k, hk, hk'⟩ := h₃
  have hi' (p : C) : i.symm p = p := by
    have h2 := i.left_inv (hs.superset (mem_univ p))
    rwa [hi] at h2
  have hθ (p : C) := g.apply_eq p (hs.superset (mem_univ p))
  have hθ' (p : C) := g'.apply_eq p (hs.superset (mem_univ p))
  simp only [hi] at hθ hθ'
  refine hG ?_
  rw [Y.attach_comp_jetValue, Z.attach_comp_jetValue]
  intro v
  have h1 : G.jetValue ((X.pieces W hX₁ hX₂).glue v) =
      X.isSharedCutoff.symm.cutLp V (G₁.jetValue v.1) +
        X.swap.isSharedCutoff.symm.cutLp V (G₂.jetValue v.2) :=
    (map_add G.jetValue _ _).trans (congrArg₂ (· + ·)
      (X.isSharedCutoff.symm.jetValue_cutJets hX₁.symm v.1)
      (X.swap.isSharedCutoff.symm.jetValue_cutJets hX₂.symm v.2))
  have h2 := e.comm_left t g hi hi' (fun _ => rfl) hθ k (fun _ => rfl) hg hk (G₁.jetValue v.1)
    (G₂.jetValue v.2)
  have h3 := e.swap.comm_left t g' hi hi' (fun _ => rfl) hθ' k.symm (e.eq_symm k fun _ => rfl) hg'
    hk' (G₂.jetValue v.2) (G₁.jetValue v.1)
  rw [X.swap_swap] at h3
  have h4 : G₁.jetValue ((X.pieces W hX₁ hX₂).cut ((X.pieces W hX₁ hX₂).glue v)).1 =
      X.isSharedCutoff.cutLp V (X.isSharedCutoff.symm.cutLp V (G₁.jetValue v.1) +
        X.swap.isSharedCutoff.symm.cutLp V (G₂.jetValue v.2)) :=
    (X.isSharedCutoff.jetValue_cutJets hX₁ _).trans (congrArg _ h1)
  have h5 : G₂.jetValue ((X.pieces W hX₁ hX₂).cut ((X.pieces W hX₁ hX₂).glue v)).2 =
      X.swap.isSharedCutoff.cutLp V (X.swap.isSharedCutoff.symm.cutLp V (G₂.jetValue v.2) +
        X.isSharedCutoff.symm.cutLp V (G₁.jetValue v.1)) :=
    (X.swap.isSharedCutoff.jetValue_cutJets hX₂ _).trans
      (congrArg _ (h1.trans (add_comm _ _)))
  refine Prod.ext ?_ ?_
  · exact h2.symm.trans (congrArg (fun f => Y.swap.isSharedCutoff.symm.cutLp W
      (t (Y.swap.isSharedCutoff.cutLp V f))) h4.symm)
  · refine (congrArg _ (add_comm _ _)).trans (h3.symm.trans (congrArg (fun f =>
      Z.swap.isSharedCutoff.symm.cutLp W (t (Z.swap.isSharedCutoff.cutLp V f))) h5.symm))

end Lp

end AreSides

end LongNeck

end Sides

section Cylinder

/-- Products of cut-offs and their derivatives. -/
private theorem abs_deriv_neckLeft_mul_le {σ : ℝ} (hσ : |σ| ≤ 1) (t : ℝ) :
    |deriv (fun u => neckLeft (u - 1) * neckLeft (σ * (u - 1))) t| ≤ 2 * neckSlope := by
  have h0 (u : ℝ) : HasDerivAt neckLeft (deriv neckLeft u) u :=
    ((contDiff_neckLeft.differentiable (by simp)) u).hasDerivAt
  have h1 : HasDerivAt (fun u => neckLeft (u - 1)) (deriv neckLeft (t - 1)) t :=
    (h0 (t - 1)).comp_sub_const t 1
  have h2 : HasDerivAt (fun u => neckLeft (σ * (u - 1))) (deriv neckLeft (σ * (t - 1)) * σ) t := by
    have h3 := (h0 (σ * (t - 1))).comp t (((hasDerivAt_id t).sub_const 1).const_mul σ)
    rwa [mul_one] at h3
  have h4 (u : ℝ) : |neckLeft u| ≤ 1 := Real.abs_cos_le_one _
  refine (congrArg abs (h1.mul h2).deriv).trans_le ((abs_add_le _ _).trans ?_)
  rw [abs_mul, abs_mul, abs_mul, two_mul]
  refine add_le_add ?_ ?_
  · exact (mul_le_of_le_one_right (abs_nonneg _) (h4 _)).trans (abs_deriv_neckLeft_le _)
  · exact (mul_le_of_le_one_left (by positivity) (h4 _)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) hσ).trans (abs_deriv_neckLeft_le _))

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] {n : ℕ}

/-- Products of cut-offs on a cylinder which is moved in time. -/
private theorem exists_isSharedCutoff_translate (T : MetricFrame J N n) {ε σ r : ℝ} (hε : ε * ε = 1)
    (hσ : |σ| ≤ 1) (hr : 0 < r) (q c : ℝ) : ∃ δ χ', T.cylinder.IsSharedCutoff T.cylinder
      (translate N c) δ (fun p => neckLeft ((q - ε * p.1) / r - 1) *
        neckLeft (σ * ((q - ε * p.1) / r - 1))) χ' := by
  have h1 : T.cylinder.IsNeckTime fun p => q - ε * p.1 := by
    have h2 := (T.isNeckTime_cylinder hε).neg.sub_const (-q)
    convert h2 using 2
    ring
  have hp : ContDiff ℝ ∞ fun u => neckLeft (u - 1) * neckLeft (σ * (u - 1)) :=
    (contDiff_neckLeft.comp (by fun_prop)).mul (contDiff_neckLeft.comp (by fun_prop))
  have h4 (u : ℝ) : |neckLeft u| ≤ 1 := Real.abs_cos_le_one _
  refine ⟨2 * neckSlope / r, (T.isIdentification_translate c).exists_isSharedCutoff_of_isClosed
    ?_ (subset_univ _) ?_ ?_ ?_ ?_⟩
  · have h2 : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) ∞ fun p : ℝ × N => (q - ε * p.1) / r :=
      h1.contMDiff.div_const r
    exact hp.contMDiff.comp h2
  · exact ((Homeomorph.addRight c).prodCongr (Homeomorph.refl N)).isClosedMap _
      (isClosed_tsupport _)
  · intro p
    rw [abs_mul]
    exact mul_le_one₀ (h4 _) (abs_nonneg _) (h4 _)
  · exact div_nonneg (mul_nonneg zero_le_two neckSlope_nonneg) hr.le
  · intro p
    have h5 := h1.sum_sq_frameDeriv_comp_le hr hp (abs_deriv_neckLeft_mul_le hσ) p
    exact h5

end Cylinder

section Ends

open UniformSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame.cylinder V'}
  {L : V' →L[ℝ] V} {L' : V →L[ℝ] W}
  {β : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {j : OpenPartialHomeomorph (ℝ × Ψ.Slice) (ℝ × Ψ.Slice)} {δ c : ℝ} {χ χ' : ℝ × Ψ.Slice → ℝ}
  {θ : ℝ → ℝ}

set_option maxSynthPendingDepth 3 in
/-- **Slice terms which do not depend on the time** commute with cutting off at given times. -/
private theorem lineTerm_cutLp (h : Ψ.frame.cylinder.IsSharedCutoff Ψ.frame.cylinder j δ χ χ')
    (hj : F.cylinder.IsIdentification F.cylinder j) (hF' : F'.IsIdentification F' j)
    (hjc : ∀ p ∈ j.source, j p = (p.1 + c, p.2)) (hθ : Continuous θ) (hθ1 : ∀ t, |θ t| ≤ 1)
    (hχ : ∀ p, χ p = θ p.1) (f : Lp V' 2 Ψ.frame.cylinder.volume) :
    F.lineTerm L L' β (h.cutLp V' f) = h.cutLp W (F.lineTerm L L' β f) := by
  refine F'.denseRange_jetValue.induction_on f (isClosed_eq (by fun_prop) (by fun_prop)) fun K => ?_
  have h1 := (h.intertwines_sliceTerm hj hjc hθ hθ1 hχ le_rfl L L' hF'
    (b := .const ℝ β) (b' := .const ℝ β) fun t _ => by simp).comm_cut K
  rw [← h.jetValue_cutJets hF']
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (h1.trans_eq ?_))
  rw [mul_zero, zero_mul, zero_mul]

set_option maxSynthPendingDepth 3 in
/-- Slice terms commute with some cut-offs on the cylinder. -/
private theorem commutesWith_lineTerm (F : MetricBundle Ψ.frame V) (L : V' →L[ℝ] V)
    (L' : V →L[ℝ] W) (β : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))
    (hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c)) {ε σ r : ℝ} (hε : ε * ε = 1)
    (hσ : |σ| ≤ 1) (hr : 0 < r) (q c : ℝ) :
    CommutesWith (F.lineTerm L L' β) (translate Ψ.Slice c) fun p =>
      neckLeft ((q - ε * p.1) / r - 1) * neckLeft (σ * ((q - ε * p.1) / r - 1)) := by
  obtain ⟨δ, χ', g⟩ := exists_isSharedCutoff_translate Ψ.frame hε hσ hr q c
  have h1 : Continuous fun u => neckLeft ((q - ε * u) / r - 1) *
      neckLeft (σ * ((q - ε * u) / r - 1)) :=
    (contDiff_neckLeft.continuous.comp (by fun_prop)).mul
      (contDiff_neckLeft.continuous.comp (by fun_prop))
  have h2 (u : ℝ) : |neckLeft u| ≤ 1 := Real.abs_cos_le_one _
  have h3 (u : ℝ) : |neckLeft ((q - ε * u) / r - 1) * neckLeft (σ * ((q - ε * u) / r - 1))| ≤ 1 :=
    (abs_mul _ _).trans_le (mul_le_one₀ (h2 _) (abs_nonneg _) (h2 _))
  refine ⟨δ, χ', g, fun f => ?_, fun f => ?_⟩
  · exact lineTerm_cutLp g (F.isIdentification_translate c) (hF' c) (fun _ _ => rfl) h1
      h3 (fun _ => rfl) f
  · refine lineTerm_cutLp g.symm (F.isIdentification_translate c).symm (hF' c).symm
      (c := -c) (fun _ _ => rfl) (h1.comp (continuous_sub_right c)) (fun u => h3 (u - c))
        (fun p => ?_) f
    refine Eq.trans (congrArg χ' ?_) (g.apply_eq (p.1 - c, p.2) (mem_univ _))
    exact Prod.ext (sub_add_cancel p.1 c).symm rfl

end Ends

section Commutes

open UniformSpace

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L]
  [SigmaCompactSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I₂ R]
  [SigmaCompactSpace R] [T2Space R]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {n : ℕ}
  {T : MetricFrame I M (n + 1)} {T₁ : MetricFrame I₁ L (n + 1)} {T₂ : MetricFrame I₂ R (n + 1)}
  {Ψ : T₁.End J} {s t : L → ℝ} {s' t' : R → ℝ} {a r c ε ε' : ℝ} {X : LongNeck T₁ s T₂ s' T r}
  {Y : LongNeck T₁ t Ψ.frame.cylinder (fun p => ε * p.1) T₁ a}
  {Z : LongNeck T₂ t' Ψ.frame.cylinder (fun p => ε' * p.1) T₂ a}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {G : MetricBundle T V'} {G₁ : MetricBundle T₁ V'} {G₂ : MetricBundle T₂ V'}
  {F' : MetricBundle Ψ.frame.cylinder V'}

set_option maxSynthPendingDepth 3 in
/-- **Slice terms on both sides of a neck** commute with cutting the neck. -/
theorem LongNeck.AreSides.commutes
    (e : X.AreSides Y Z ((Homeomorph.addRight c).prodCongr (.refl Ψ.Slice))) (hε : ε * ε = 1)
    (hε' : ε' * ε' = 1) (F : MetricBundle Ψ.frame V) (L : V' →L[ℝ] V) (L' : V →L[ℝ] W)
    (β : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))
    (hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c))
    (hX₁ : G₁.IsIdentification G X.left) (hX₂ : G₂.IsIdentification G X.right)
    (hY : G₁.IsIdentification G₁ Y.left) (hY' : F'.IsIdentification G₁ Y.right)
    (hZ : G₂.IsIdentification G₂ Z.left) (hZ' : F'.IsIdentification G₂ Z.right) :
    (X.pieces W hX₁ hX₂).Commutes
      (((Y.pieces W hY hY').attach (F.lineTerm L L' β ∘L F'.jetValue)).prodMap
        ((Z.pieces W hZ hZ').attach (F.lineTerm L L' β ∘L F'.jetValue))) := by
  have h1 : |(1 : ℝ)| ≤ 1 := abs_one.le
  have h1' : |(-1 : ℝ)| ≤ 1 := (abs_neg 1).trans_le h1
  have h2 := commutesWith_lineTerm (σ := 1) F L L' β hF' hε h1 X.pos (2 * a) 0
  have h3 := commutesWith_lineTerm (σ := 1) F L L' β hF' hε' h1 X.pos (2 * a) 0
  have h4 := commutesWith_lineTerm (σ := -1) F L L' β hF' hε h1' X.pos (2 * a) c
  simp only [one_mul, ← sq, neg_mul, neg_sub] at h2 h3 h4
  exact e.commutes_attach (i := translate Ψ.Slice 0) (F.lineTerm L L' β)
    (fun p => Prod.ext (add_zero p.1) rfl) rfl h2 h3 h4 hX₁ hX₂ hY hY' hZ hZ'

end Commutes

section Systems

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {n : ℕ} {T : MetricFrame I M (n + 1)}
  {T₁ : MetricFrame I₁ L (n + 1)} {T₂ : MetricFrame I₂ R (n + 1)} {κ₁ κ₂ K K' : Type*}
  {τ₁ : L → ℝ} {τ₂ : R → ℝ} {Φ₁ : κ₁ → T₁.End J} {Φ₂ : κ₂ → T₂.End J}
  {f₁ : K → κ₁} {f₂ : K' → κ₂} {s : L → ℝ} {s' : R → ℝ} {a r : ℝ}

/-- **The ends `Φ₁ (f₁ k)` and `Φ₂ (f₂ k')` are joined in a neck `X`**.  Here `D` is a far part of
the second one, which begins at the same place as that of the first one. -/
theorem IsEndSystem.areSides_neck (h₁ : IsEndSystem τ₁ Φ₁) (h₂ : IsEndSystem τ₂ Φ₂)
    {X : LongNeck T₁ s T₂ s' T r} (hs : IsEndTime (fun k => Φ₁ (f₁ k)) s)
    (hs' : IsEndTime (fun k => Φ₂ (f₂ k)) s') {k : K} {k' : K'}
    {σ : (Φ₁ (f₁ k)).Slice → (Φ₂ (f₂ k')).Slice} (hk : (Φ₂ (f₂ k')).sign = -(Φ₁ (f₁ k)).sign)
    (hX : ∀ p, (Φ₁ (f₁ k)).sign * p.1 ∈ Ioo 3 (2 * r + 3) → X.left ((Φ₁ (f₁ k)).map p) =
      X.right ((Φ₂ (f₂ k')).map (p.1 - (Φ₁ (f₁ k)).sign * (2 * r + 6), σ p.2)))
    (ha : 0 < a) (har : 3 * a ≤ r)
    {D : LongNeck T₂ (lateTimeOn τ₂ Φ₂ {f₂ k'}) (Φ₁ (f₁ k)).frame.cylinder
      (fun p => -(Φ₂ (f₂ k')).sign * p.1) T₂ a}
    (hDt : ∀ x, D.time x = lateTimeOn τ₂ Φ₂ {f₂ k'} x - a)
    (hDr : ∀ p, D.right p = (Φ₂ (f₂ k')).map (p.1 + (Φ₂ (f₂ k')).sign * (2 * a + 3), σ p.2))
    {j : ℝ × (Φ₁ (f₁ k)).Slice ≃ₜ ℝ × (Φ₁ (f₁ k)).Slice}
    (hj : ∀ p, j p = (p.1 + (Φ₁ (f₁ k)).sign * (4 * a - 2 * r), p.2)) :
    X.AreSides (h₁.neck (f₁ k) ha) D j where
  three_mul_le := har
  time_left _ := rfl
  time_right := hDt
  eq_left := hs.eq_lateTimeOn h₁ k
  eq_right := hs'.eq_lateTimeOn h₂ k'
  add_eq p := by
    rw [hj, hk]
    linear_combination (4 * a - 2 * r) * (Φ₁ (f₁ k)).sign_mul_self
  apply_eq p hp hp' := by
    have h1 : -(Φ₁ (f₁ k)).sign * p.1 < 2 * a :=
      (h₁.neck (f₁ k) ha).isNeckHalf_right.source_eq.subset hp
    have h2 : -(Φ₂ (f₂ k')).sign * (j p).1 < 2 * a := D.isNeckHalf_right.source_eq.subset hp'
    have h3 := (Φ₁ (f₁ k)).sign_mul_self
    rw [hj, hk] at h2
    rw [hDr, hj, hk]
    refine (hX (p.1 + (Φ₁ (f₁ k)).sign * (2 * a + 3), p.2) ⟨?_, ?_⟩).trans ?_
    · linear_combination h1 - (2 * a + 3) * h3
    · linear_combination h2 + (2 * r - 2 * a + 3) * h3
    · ring_nf

end Systems

end FurtherProofs.InstantonKnot
