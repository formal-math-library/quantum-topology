/-
Closed sums with other line elements on a circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.NeckVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Sums
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.ProductTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.LineNumbers
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.SumNumbers

/-!
# Closed sums with other line elements on a circle

A closed sum is the product of a closed surface and the flat torus.  The second circle of the torus
gets another line element, which is not shorter.  For long necks the area of the surface is large,
and the numbers stay the same.

## Main result

* `FurtherProofs.InstantonKnot.ClosedSum.IsProduct.eventually_hasNumbers`
-/

open scoped Manifold ContDiff Real
open Set Manifold MeasureTheory Filter Function
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {g : FlatTorus 2 → Matrix (Fin 2) (Fin 2) ℂ} {hg : IsLineField (𝓡 2) g}
  {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] [RiemannSurface Y] {m n : ℕ} {c : BoundaryCoordinates X m} {i : Fin m}
  {d : BoundaryCoordinates Y n} {j : Fin n}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {B : Type} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B] [T2Space B] [CompactSpace B]
  [ConnectedSpace B] [MeasurableSpace (B × FlatTorus 2)]
  [BorelSpace (B × FlatTorus 2)] [MeasurableSpace (holedSurface c i × FlatTorus 2)]
  [BorelSpace (holedSurface c i × FlatTorus 2)] [MeasurableSpace (holedSurface d j × FlatTorus 2)]
  [BorelSpace (holedSurface d j × FlatTorus 2)]
  {L : Half (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface c i × FlatTorus 2) (lineSlice hg) 1}
  {R : Half (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface d j × FlatTorus 2) (lineSlice hg) (-1)}
  {Z : ClosedSum (I.prod (𝓡 2)) (B × FlatTorus 2) L R} {γ : ℝ × FlatTorus 1 → B}
  {Q : B → Matrix (Fin 2) (Fin 2) ℂ} {f : B → FlatTorus 2}

/-- **The numbers for other line elements** on the second circle of the torus, whose lengths are
bounded, are the same for long necks. -/
theorem ClosedSum.IsProduct.eventually_hasNumbers (hZ : Z.IsProduct γ Q f) (h4 : Z.HasIndexFour)
    {x₀ : FlatTorus 2} (hg₀ : IsLineOf (𝓡 2) {x₀} g) (L₀ : ℝ) : ∀ᶠ n in atTop,
    ∀ β, IsClosedBivector (Z.frame n) β → ∀ p q, (Z.bundle n).HasNumbers β p q →
      ∀ w : ℝ → ℝ, ContDiff ℝ ∞ w → (∀ t, 0 < w t) → Periodic w 1 → 1 ≤ ∫ t in 0..1, w t →
        √π * ∫ t in 0..1, w t ≤ L₀ → ∀ G : (Z.frame n).Stretch,
          (∀ x y, G.toFun (x, FlatTorus.proj y) = Matrix.diagonal ![1, 1, 1, (w (y 1))⁻¹]) →
            ((Z.bundle n).stretch G).HasNumbers
              ((Z.frame n).carryBivector ((Z.frame n).stretch G) β) p q := by
  borelize B
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H B
  obtain rfl : ‹MeasurableSpace (B × FlatTorus 2)› = Prod.instMeasurableSpace :=
    BorelSpace.measurable_eq.trans
      (Prod.borelSpace (α := B) (β := FlatTorus 2)).measurable_eq.symm
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop
    (100 * π * (1 + L₀ ^ 2 / π) ^ 2 * π ^ 2)] with n hn β hβ p q h w hw hw0 hw1 hL hL₀ G hG
  obtain ⟨T, hT, hγ⟩ := hZ.exists_frame_eq n
  obtain ⟨κ, hκ⟩ := Z.exists_hasPlaneFactor n
  have hq := h4.charge_eq (Z.bundle n).isConnection_zero
  rw [QuaternionBundle.charge, inv_mul_eq_iff_eq_mul₀ (by positivity)] at hq
  refine h.of_line hT hκ (fun x => (hZ.consistsOf n).isOfLine.isOddTorus_fibre hZ.isLineField hg₀ x)
    (fun A hA => h4.hasDimension hA) ?_ hw hw0 hw1 hL ?_ hG hβ
  · rw [hq]
    linarith [sq_pos_of_pos Real.pi_pos]
  · have h1 : (∫ t in 0..1, w t) ^ 2 ≤ L₀ ^ 2 / π := by
      rw [le_div_iff₀' Real.pi_pos]
      refine le_of_eq_of_le ?_ (pow_le_pow_left₀ (by positivity) hL₀ 2)
      rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
    rw [hq]
    refine lt_of_le_of_lt ?_ (hn.trans_le (le_trans (by linarith) hγ.le_volume))
    rw [mul_one_div, mul_div_cancel_left₀ _ two_ne_zero]
    gcongr

end FurtherProofs.InstantonKnot
