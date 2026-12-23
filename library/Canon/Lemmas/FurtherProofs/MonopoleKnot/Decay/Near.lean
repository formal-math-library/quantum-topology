/-
Where the functional is Morse, the distance to the gauge orbit is bounded by the gradient.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Classes
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.ClosedOrbit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Expansion
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Inverse
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearPair
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.SmallGauge

/-!
# The distance to a stationary pair

A pair near one where the functional is Morse is moved by a gauge transformation to a pair whose
distance to it is bounded by the gradient.

## Main results

* `FurtherProofs.MonopoleKnot.IsMorseAt.exists_gaugeField_sub_le_and`,
  `FurtherProofs.MonopoleKnot.IsMorseAt.exists_gaugeField_sub_le`: the bound.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold MeasureTheory Filter MonopoleFloer SeibergWitten
open FarTopology.InstantonClosed (jetNorm jetNorm_nonneg)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {x : MonopoleFloer.Field Y}

variable [PreconnectedSpace Y] (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (hx : IsMorseAt he u q x) {k : ℕ} (hk : 2 ≤ k)

include hu hu0 hq hx hk

/-- **Near a pair where the functional is Morse** a pair is moved by a gauge transformation, not
away from the former, to one whose distance is bounded by the gradient. -/
theorem IsMorseAt.exists_gaugeField_sub_le_and : ∃ ε > 0, ∃ C : ℝ, ∀ y, IsSmoothField y →
    fieldNorm e k (y - x) ≤ ε → ∃ g ∈ gaugeGroup Y,
      fieldNorm e k (gaugeField he u g y - x) ≤ fieldNorm e k (y - x) ∧
      fieldNorm e k (gaugeField he u g y - x) ≤
        C * fieldNorm e (k - 1) (gradient he u q (gaugeField he u g y)) := by
  have hn := contMDiff_direction he u hu hu0
  cases isEmpty_or_nonempty Y
  · refine ⟨1, one_pos, 0, fun y _ _ => ⟨fun _ => 1, const_mem_gaugeGroup norm_one, ?_, ?_⟩⟩
    · rw [gaugeField_one]
    · have h0 : fieldNorm e k (gaugeField he u (fun _ => 1) y - x) = fieldNorm e k ((0 : ℝ) • x) :=
        congrArg _ (Subsingleton.elim _ _)
      rw [h0, fieldNorm_smul he k hx.smooth, abs_zero, zero_mul, zero_mul]
  have : ConnectedSpace Y := ⟨‹_›⟩
  obtain ⟨A, hA, -⟩ := hx.exists_orbitDirection_add hu hu0 hq k
  obtain ⟨A', -, hA'⟩ := hx.exists_orbitDirection_add hu hu0 hq (k - 1)
  rw [Nat.sub_add_cancel (by omega)] at hA'
  obtain ⟨δ, hδ, B, hB0, hB⟩ := exists_fieldNorm_gaugeField_sub_le hn hx.smooth hk
  obtain ⟨r, hr, hG⟩ := exists_fieldNorm_gradient_sub_le hn hq hx.smooth hk
    (η := 1 / (8 * (|A'| + 1))) (by positivity)
  set ε := min r (min (δ / (|A| + 1)) (1 / (8 * (B * |A| * (|A| + 1) + 1)))) with hε
  have hε0 : 0 < ε := lt_min hr (lt_min (by positivity) (by positivity))
  refine ⟨ε, hε0, 8 * (|A'| + 1), fun y hy hyx => ?_⟩
  by_contra! hcon
  have h0 : ∀ k z, 0 ≤ fieldNorm e k z := fun k z => Real.sqrt_nonneg _
  have hgs : ∀ g ∈ gaugeGroup Y, IsSmoothField (gaugeField he u g y) := fun g hg =>
    isSmoothField_gaugeField hn hg hy
  -- each gauge transform can be moved twice as near
  have step : ∀ g ∈ gaugeGroup Y, fieldNorm e k (gaugeField he u g y - x) ≤ fieldNorm e k (y - x) →
      ∃ g' ∈ gaugeGroup Y, fieldNorm e k (gaugeField he u g' y - x) ≤
        fieldNorm e k (gaugeField he u g y - x) / 2 := fun g hg hgy => by
    have hgε := hgy.trans hyx
    set h := gaugeField he u g y - x with hh
    have hhs : IsSmoothField h := ⟨(hgs g hg).1.sub hx.smooth.1, (hgs g hg).2.sub hx.smooth.2⟩
    obtain ⟨f, v, hf, hv, hfv, hv0, hfn, hvn⟩ := hA h hhs
    set H := fieldNorm e k h
    set N := jetNorm e (k + 1) f
    have hH : 0 ≤ H := h0 k h
    have hN0 : 0 ≤ N := jetNorm_nonneg _ _
    have hN1 : N ≤ |A| * H := hfn.trans (mul_le_mul_of_nonneg_right (le_abs_self A) hH)
    have hHδ : H * (|A| + 1) ≤ δ := (le_div_iff₀ (by positivity)).1
      (hgε.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hHB : H * (8 * (B * |A| * (|A| + 1) + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1
      (hgε.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hxh : x + h = gaugeField he u g y := add_sub_cancel _ _
    -- the transformation removes the part along the orbit
    have b := hB v f hv hf (hN1.trans (by nlinarith))
    rw [← hfv, hxh] at b
    have b1 : B * N * (N + H) ≤ H / 8 := by
      have b2 : B * N * (N + H) ≤ B * (|A| * H) * (|A| * H + H) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hN1 hB0) (add_le_add hN1 le_rfl)
          (add_nonneg hN0 hH) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hHB hH]
    -- the rest is bounded by the gradient
    have ho := isSmoothField_orbitDirection hf hn hx.smooth
    have c1 : fieldDerivative (gradient he u q) ![h] x =
        fieldDerivative (gradient he u q) ![v] x := by
      rw [hfv, (isSmoothMap_gradient hn hq.smooth).fieldDerivative_add hx.smooth ho hv,
        hx.fieldDerivative_orbitDirection hu hu0 hq hf, zero_add]
    have c2 := hG h hhs (hgε.trans (min_le_left _ _))
    rw [hxh, hx.gradient_eq_zero, sub_zero, c1] at c2
    have c3 := hA' v hv hv0
    have c4 := hcon g hg hgy
    set P := gradient he u q (gaugeField he u g y)
    set D := fieldDerivative (gradient he u q) ![v] x
    have hP : IsSmoothField P :=
      isSmoothField_apply (isSmoothMap_gradient hn hq.smooth) (hgs g hg)
    have hD : IsSmoothField D :=
      isSmoothField_fieldDerivative (isSmoothMap_gradient hn hq.smooth) hx.smooth hv
    have c5 : fieldNorm e (k - 1) D ≤ fieldNorm e (k - 1) P + 1 / (8 * (|A'| + 1)) * H := by
      have hPD : IsSmoothField (P - D) := ⟨hP.1.sub hD.1, hP.2.sub hD.2⟩
      have h1 := fieldNorm_add_le he (k - 1) hP (isSmoothField_smul hPD (-1))
      rw [fieldNorm_smul he _ hPD, abs_neg, abs_one, one_mul, neg_one_smul, neg_sub,
        add_sub_cancel] at h1
      exact h1.trans (add_le_add le_rfl ((fieldNorm_mono (Nat.sub_le k 1) _).trans c2))
    have c6 : fieldNorm e k v ≤ H / 4 := by
      have h1 : |A'| * (1 / (8 * (|A'| + 1)) * H) ≤ H / 8 := by
        rw [← mul_assoc, mul_one_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith
      nlinarith [mul_le_mul_of_nonneg_left c5 (abs_nonneg A'), h0 (k - 1) D, le_abs_self A',
        mul_le_mul_of_nonneg_right (le_abs_self A') (h0 (k - 1) D), h0 (k - 1) P]
    have hE := exp_mem_gaugeGroup hf (-1)
    refine ⟨_, mul_mem_gaugeGroup hg hE, ?_⟩
    rw [← gaugeField_gaugeField hu0 hE hg]
    set w := gaugeField he u (fun z => Complex.exp ((-1 * f z : ℝ) * Complex.I))
      (gaugeField he u g y)
    have hw : IsSmoothField w := isSmoothField_gaugeField hn hE (hgs g hg)
    have h1 := fieldNorm_add_le he k (x := w - x - v)
      ⟨(hw.1.sub hx.smooth.1).sub hv.1, (hw.2.sub hx.smooth.2).sub hv.2⟩ hv
    rw [sub_add_cancel] at h1
    linarith
  -- so the orbit comes as near as one wants
  set S : Set ℝ := {r | ∃ g ∈ gaugeGroup Y,
    fieldNorm e k (gaugeField he u g y - x) ≤ fieldNorm e k (y - x) ∧
      fieldNorm e k (gaugeField he u g y - x) = r}
  have hS0 : BddBelow S := ⟨0, by rintro _ ⟨g, -, -, rfl⟩; exact h0 _ _⟩
  have hS1 : S.Nonempty := ⟨_, fun _ => 1, const_mem_gaugeGroup norm_one, by rw [gaugeField_one],
    rfl⟩
  have hS2 : sInf S ≤ 0 := by
    by_contra! hpos
    obtain ⟨_, ⟨g, hg, hgε, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hS1 (lt_two_mul_self hpos)
    obtain ⟨g', hg', hle⟩ := step g hg hgε
    have h1 := csInf_le hS0 ⟨g', hg', hle.trans (by linarith [h0 k (gaugeField he u g y - x)]), rfl⟩
    linarith
  have hS3 : ∀ n : ℕ, ∃ g ∈ gaugeGroup Y,
      fieldNorm e k (gaugeField he u g y - x) < 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨_, ⟨g, hg, -, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hS1
      (hS2.trans_lt (Nat.one_div_pos_of_nat (n := n)))
    exact ⟨g, hg, hlt⟩
  choose g hg hgn using hS3
  obtain ⟨g', hg', he'⟩ := exists_gaugeField_eq_of_tendsto hu hu0 hx.smooth hy hg
    (squeeze_zero (fun n => h0 _ _) (fun n => (fieldNorm_mono hk _).trans (hgn n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have h1 := hcon g' hg'
  rw [he', sub_self, ← zero_smul ℝ x, fieldNorm_smul he k hx.smooth, abs_zero, zero_mul] at h1
  exact (h1 (h0 _ _)).not_ge (mul_nonneg (by positivity) (h0 _ _))

/-- **Near a pair where the functional is Morse** the distance to its gauge orbit is bounded by the
gradient. -/
theorem IsMorseAt.exists_gaugeField_sub_le : ∃ ε > 0, ∃ C : ℝ, ∀ y, IsSmoothField y →
    fieldNorm e k (y - x) ≤ ε → ∃ g ∈ gaugeGroup Y, fieldNorm e k (gaugeField he u g y - x) ≤
      C * fieldNorm e (k - 1) (gradient he u q (gaugeField he u g y)) := by
  obtain ⟨ε, hε, C, h⟩ := hx.exists_gaugeField_sub_le_and hu hu0 hq hk
  exact ⟨ε, hε, C, fun y hy hyx => (h y hy hyx).imp fun g hg => ⟨hg.1, hg.2.2⟩⟩

end FurtherProofs.MonopoleKnot
