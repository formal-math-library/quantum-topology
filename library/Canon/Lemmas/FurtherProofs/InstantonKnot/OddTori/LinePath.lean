/-
Paths of metrics which change the line element of a circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.IsometricFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Line
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.CircleMetrics

/-!
# Paths of line elements

The metric of the product of a surface and a torus has a line element on the second circle.  Here it
changes along a path from one function to another one, where both of them agree it stays the same,
and the frames are those of the last metric.

## Main result

* `FurtherProofs.InstantonKnot.exists_linePath`: the path.
-/

open scoped Manifold ContDiff
open Set Manifold Real
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B]
  [ChartedSpace H B] [IsManifold I ∞ B] {T₂ : MetricFrame I B 2}
  {T : MetricFrame (I.prod (𝓡 2)) (B × FlatTorus 2) 4} {v w : ℝ → ℝ}

/-- **A path of line elements** on a circle. -/
theorem exists_linePath (hv : ContDiff ℝ ∞ v) (hv0 : ∀ t, 0 < v t) (hv1 : Function.Periodic v 1)
    (hw : ContDiff ℝ ∞ w) (hw0 : ∀ t, 0 < w t) (hw1 : Function.Periodic w 1)
    {G₁ : (T₂.prod squareTorus).Stretch}
    (hG₁ : ∀ x y, G₁.toFun (x, FlatTorus.proj y) = Matrix.diagonal ![1, 1, 1, (v (y 1))⁻¹])
    (h : ((T₂.prod squareTorus).stretch G₁).IsIsometry T (.refl _)) :
    ∃ (G : ℝ → T.Stretch) (G₀ : ℝ → (T₂.prod squareTorus).Stretch) (s : ℝ → ℝ),
      MetricFrame.IsSmoothFamily G ∧ (∀ t x, ((G t).toFun x).PosDef) ∧
      (∀ t > 1 / 3, ∀ x, (G t).toFun x = 1) ∧
      (∀ t x y, v (y 1) = w (y 1) → (G t).toFun (x, FlatTorus.proj y) = 1) ∧
      (∀ t, s t ∈ Icc (0 : ℝ) 1) ∧ s 0 = 0 ∧
      (∀ t x y, (G₀ t).toFun (x, FlatTorus.proj y) =
        Matrix.diagonal ![1, 1, 1, ((1 - s t) * w (y 1) + s t * v (y 1))⁻¹]) ∧
      ∀ t, ((T₂.prod squareTorus).stretch (G₀ t)).IsIsometry (T.stretch (G t)) (.refl _) := by
  let s (t : ℝ) : ℝ := smoothTransition (3 * t)
  have hs (t : ℝ) : s t ∈ Icc (0 : ℝ) 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hs1 (t : ℝ) (ht : 1 / 3 ≤ t) : s t = 1 := smoothTransition.one_of_one_le (by linarith)
  let u (z : ℝ × ℝ) : ℝ := (1 - s z.1) * w z.2 + s z.1 * v z.2
  have hu : ContDiff ℝ ∞ u := by
    have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ => s z.1 :=
      smoothTransition.contDiff.comp (by fun_prop)
    exact ((contDiff_const.sub h1).mul (hw.comp contDiff_snd)).add (h1.mul (hv.comp contDiff_snd))
  have hu0 (z : ℝ × ℝ) : 0 < u z := by
    rcases (hs z.1).1.eq_or_lt with h1 | h1
    · simpa [u, ← h1] using hw0 z.2
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (hs z.1).2) (hw0 _).le)
        (mul_pos h1 (hv0 _))
  have hu1 (t : ℝ) : Function.Periodic (fun y => u (t, y)) 1 := fun y => by
    simp only [u, hv1 y, hw1 y]
  have hrefl (T : MetricFrame (I.prod (𝓡 2)) (B × FlatTorus 2) 4) : T.IsIsometry T (.refl _) :=
    (MetricFrame.isIdentification_refl_iff.2 rfl).isIsometry
  obtain ⟨G', hG', hG'0, hG'1⟩ := exists_isSmoothFamily_of_periodic (hrefl (T₂.prod squareTorus))
    hu hu0 hu1
  have hG'2 (t x y) : (G' t).toFun (x, FlatTorus.proj y) =
      Matrix.diagonal ![1, 1, 1, (u (t, y 1))⁻¹] := by
    obtain ⟨G₀, h1, h2⟩ := hG'1 t
    rw [← h1]
    refine (h2.toFun_eq (hrefl _) trivial trivial .rfl ?_ (hG'0 _ _)).symm
    rw [h1]
    refine Matrix.PosDef.diagonal fun i => ?_
    have h3 := inv_pos.2 (hu0 (t, y 1))
    fin_cases i <;> simp [h3]
  have hG'3 : G' 1 = G₁ := MetricFrame.Stretch.ext <| funext fun ⟨x, y⟩ => by
    obtain ⟨y, rfl⟩ : ∃ z, FlatTorus.proj z = y := ⟨_, y.proj_lift⟩
    rw [hG'2, hG₁]
    simp [u, hs1 1 (by norm_num)]
  obtain ⟨G, hG, hG0, hG1, hG2⟩ :=
    MetricFrame.exists_isSmoothFamily_isIsometry hG' (p₀ := 1) (hG'3 ▸ h)
  refine ⟨G, G', s, hG, hG0, fun t ht x => hG2 t x ?_, fun t x y hy => hG2 t _ ?_, hs, ?_, hG'2,
    hG1⟩
  · obtain ⟨x, y⟩ := x
    obtain ⟨y, rfl⟩ : ∃ z, FlatTorus.proj z = y := ⟨_, y.proj_lift⟩
    rw [hG'2, hG'2]
    simp [u, hs1 1 (by norm_num), hs1 t ht.le]
  · rw [hG'2, hG'2]
    simp only [u, hy, ← add_mul, sub_add_cancel]
  · exact smoothTransition.zero_of_nonpos (by simp)

end FurtherProofs.InstantonKnot
