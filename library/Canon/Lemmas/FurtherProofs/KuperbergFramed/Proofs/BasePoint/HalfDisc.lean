/-
The combing of a framing around the base point of a circle.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.ChartTwist
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SaddleTurn

/-!
# The combing around a base point in a chart

A chart of the surface straightens a circle near its base point. Seen from the combing, the
direction of the circle turns around the base point by half a turn on either side of the circle.

## Main results

* `HasLooseFan.exists_halfDisc`: the angles on the two half discs.
-/

open Set Filter Kuperberg Manifold
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {σ : ℝ} {g : ℕ}
  {γ : Fin g → Circle → M} {χ ψ : EuclideanSpace ℝ (Fin 3) → M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The differential of a chart along its plane. -/
theorem mfderiv_comp_planePoint {B : Type*} [TopologicalSpace B]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B} {M : Type*} [TopologicalSpace M]
    [ChartedSpace B M] {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : ContMDiff (𝓡 3) I ∞ ψ) (b : ℝ)
    (z w : ℂ) : (mfderiv 𝓘(ℝ, ℂ) I (fun z => ψ (planePoint (b + z))) z w :
      EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓡 3) I ψ (planePoint (b + z)) (planePoint w) := by
  have h1 : HasFDerivAt (fun z : ℂ => planePoint (b + z)) planePoint z :=
    planePoint.hasFDerivAt.comp z ((hasFDerivAt_id z).const_add (b : ℂ))
  have h2 := ((hψ.mdifferentiableAt (x := planePoint (b + z)) (by simp)).hasMFDerivAt.comp z
    h1.hasMFDerivAt).mfderiv
  exact congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L w) h2

/-- **The combing around the base point of a circle** in a chart which straightens the circle. -/
theorem HasLooseFan.exists_halfDisc (hF : HasLooseFan o h σ γ χ F) (hσ : σ = 1 ∨ σ = -1)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hχ : Continuous χ) {j : Fin g}
    (hoff : ∀ v, ‖v‖ ≤ 1 → χ v ≠ γ j 1) (hψ : IsSurfaceChart o h ψ) {a : ℝ → ℝ} {b : ℝ}
    (ha : ContDiff ℝ ∞ a) (ha' : 0 < deriv a b) (hb : a b = 0)
    (hψγ : ∀ x : ℝ, ψ (planePoint x) = γ j (Circle.exp (a x))) :
    ∃ r > 0, ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∃ A, IsAngleOn (chartTurn F h ψ 0) A (halfDisc b r ε) ∧
      ∀ x ∈ Ioo 0 r, |A ((b + x : ℝ) : ℂ)| < 1 / 4 ∧ |A ((b - x : ℝ) : ℂ) - ε / 2| < 1 / 4 := by
  have hκ : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ fun z : ℂ => ψ (planePoint (b + z)) :=
    hψ.1.comp (planePoint.contDiff.comp (contDiff_const.add contDiff_id)).contMDiff
  obtain ⟨hFr, hz, hN⟩ : IsFraming o F ∧ IsCombingZero F h (γ j 1) ∧
      0 < σ * frameGradient F h (γ j 1) 0 := by
    obtain ⟨G, Θ, ⟨δ, -, K, -, hK, -, hp⟩, -⟩ := hF
    have h1 := hp 0
    rw [hK] at h1
    exact ⟨h1.1, h1.2.zero j⟩
  have hb1 : ψ (planePoint (b + 0)) = γ j 1 := by rw [add_zero, hψγ, hb, Circle.exp_zero]
  have hp1 : planePoint 1 = EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp [planePoint_apply]
  have hpI : planePoint Complex.I = EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp [planePoint_apply]
  have hpos : 0 < frameGradient F h (ψ (planePoint (b + 0))) 0 *
      (frameColumn F ψ 0 (planePoint (b + 0)) 1 * frameColumn F ψ 1 (planePoint (b + 0)) 2 -
        frameColumn F ψ 0 (planePoint (b + 0)) 2 * frameColumn F ψ 1 (planePoint (b + 0)) 1) := by
    have hd := det_frameColumn_pos hFr hψ (planePoint (b + 0))
    have e0 := sum_frameColumn_mul_frameGradient (F := F) hh hψ (planePoint_apply_two (b + 0))
      (k := 0) (by decide)
    have e1 := sum_frameColumn_mul_frameGradient (F := F) hh hψ (planePoint_apply_two (b + 0))
      (k := 1) (by decide)
    have e2 := sum_frameColumn_two_nonneg (F := F) hh hψ (planePoint_apply_two (b + 0))
    rw [← hb1] at hz hN
    rw [Fin.sum_univ_three, hz.1, hz.2, mul_zero, mul_zero, add_zero, add_zero] at e0 e1 e2
    have hN0 : frameGradient F h (ψ (planePoint (b + 0))) 0 ≠ 0 := right_ne_zero_of_mul hN.ne'
    rw [(mul_eq_zero.1 e0).resolve_right hN0, (mul_eq_zero.1 e1).resolve_right hN0] at hd
    rw [zero_mul, zero_mul, sub_zero, zero_add] at hd
    have h1 := mul_pos (e2.lt_of_ne (mul_ne_zero (left_ne_zero_of_mul hd.ne') hN0).symm) hd
    refine pos_of_mul_pos_left (b := frameColumn F ψ 2 (planePoint (b + 0)) 0 ^ 2) ?_ (sq_nonneg _)
    linarith
  have hd := mfderiv_comp_planePoint hψ.1 b
  obtain ⟨r, hr, hA⟩ := hF.exists_turn hσ hh hχ hoff (κ := fun z => ψ (planePoint (b + z)))
    (φ := fun x => a (b + x)) hκ.contMDiffAt (Eventually.of_forall fun z => by
      rw [← sign_eq_zero_iff, hψ.2.2.2, planePoint_apply_two, sign_zero])
    (Eventually.of_forall fun x => by
      rw [← hψγ, Complex.ofReal_add]) (ha.comp (contDiff_const.add contDiff_id)).contDiffAt
    (by rw [add_zero, hb]) (by rw [deriv_comp_const_add, add_zero]; exact ha')
    (V := frameColumn F ψ 0 (planePoint (b + 0))) (W := frameColumn F ψ 1 (planePoint (b + 0)))
    (((F (ψ (planePoint (b + 0)))).apply_symm_apply _).trans (hp1 ▸ hd 0 1).symm)
    (((F (ψ (planePoint (b + 0)))).apply_symm_apply _).trans (hpI ▸ hd 0 Complex.I).symm) hpos
  refine ⟨r, hr, fun ε hε => ?_⟩
  obtain ⟨A, hAc, hA, hA'⟩ := hA ε hε
  have hsub : ∀ z ∈ halfDisc b r ε, z - b ≠ 0 ∧ ‖z - b‖ < r ∧ 0 ≤ ε * (z - b).im := fun z hz =>
    ⟨sub_ne_zero.2 hz.1, hz.2.1, by rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hz.2.2⟩
  refine ⟨fun z => A (z - b), ⟨hAc.comp (continuous_sub_right (b : ℂ)).continuousOn hsub,
    fun z hz => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hsub z hz
    have h4 := hA (z - b) h1 h2 h3
    have h5 : turnVector F h (ψ (planePoint (b + (z - b))))
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun z => ψ (planePoint (b + z))) (z - b) (1 : ℂ)) =
          chartTurn F h ψ 0 (b + (z - b)) :=
      congrArg (turnVector F h (ψ (planePoint (b + (z - b))))) (hp1 ▸ hd (z - b) 1)
    rwa [h5, add_sub_cancel] at h4
  · have h1 := hA' x hx
    simpa using h1

end FurtherProofs.KuperbergFramed
