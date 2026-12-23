/-
Connections on the cylinder which approach the first connection, seen on the covering.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Class
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoverField

/-!
# Connections with flat ends on the covering

A connection on the cylinder which differs from the first connection by an exponentially small form
gives a connection with flat ends on the covering: the first connection vanishes on the left, and on
the right the gauge transformation removes it.

## Main result

* `FurtherProofs.PropertyP.exists_hasFlatEnds`: the connection on the covering.
-/

open scoped ContDiff Manifold Quaternion
open Set Manifold
open FloerAnalysis.Diag.Hyperelliptic

noncomputable section

namespace FurtherProofs.PropertyP

variable {n : Fin 3 → Curve 2 → ℝ} {u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [MulAction (Fin 2 → ℤˣ) M] {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {P : ℂ × curveRoots.Cover → M} {a : Fin 2 → ℤˣ}

/-- The first connection is bounded on the left end and between the ends. -/
private theorem exists_norm_curveStart_le (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    (hP : IsStripCover a (coverFrame n u) e τ P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k x, τ x ≤ 2 → ‖curveStart hP k x‖ ≤ C ∧
      (τ x < -3 / 2 → curveStart hP k x = 0) := by
  have hc : IsCompact ((Icc (-3 / 2 : ℝ) 2 ×ℂ Icc (-1 / 2 : ℝ) (1 / 2)) ×ˢ
      (univ : Set curveRoots.Cover)) := (isCompact_Icc.reProdIm isCompact_Icc).prod isCompact_univ
  choose C hC using fun k => hc.exists_bound_of_continuousOn
    (contMDiff_stripStart (u := u) hn k).continuous.continuousOn
  refine ⟨∑ k, |C k|, Finset.sum_nonneg fun k _ => abs_nonneg _, fun k x hx => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hP.exists_eq x
  rw [hP.height] at hx ⊢
  rw [curveStart, hP.descend_apply (isStripFun_stripStart a k) (hz.trans_lt (by norm_num))]
  refine ⟨?_, fun h => stripStart_of_re_lt k z h⟩
  rcases lt_or_ge z.1.re (-3 / 2) with h | h
  · rw [stripStart_of_re_lt k z h, norm_zero]
    exact Finset.sum_nonneg fun k _ => abs_nonneg _
  · have h1 := abs_le.1 hz
    exact ((hC k z ⟨Complex.mem_reProdIm.2 ⟨⟨h, hx⟩, by linarith [h1.1], h1.2⟩, mem_univ _⟩).trans
      (le_abs_self _)).trans (Finset.single_le_sum (f := fun k => |C k|)
        (fun k _ => abs_nonneg _) (Finset.mem_univ k))

/-- **A connection which approaches the first connection** has flat ends on the covering. -/
theorem exists_hasFlatEnds (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    (hP : IsStripCover a (coverFrame n u) e τ P) {A : Fin 4 → M → ℍ[ℝ]} {K m : ℝ} (hm : 0 ≤ m)
    (hK : ∀ x, ‖toForm (A - curveStart hP) x‖ ≤ K * Real.exp (-(m * |τ x|))) :
    ∃ K', HasFlatEnds n u a K' m fun k z => A k (P z) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_curveStart_le hn hP
  have h0 (k z) : ‖A k (P z) - curveStart hP k (P z)‖ ≤ K * Real.exp (-(m * |z.1.re|)) := by
    rw [← hP.height]
    exact (PiLp.norm_apply_le (toForm (A - curveStart hP) (P z)) k).trans (hK _)
  refine ⟨K + C * Real.exp (2 * m), fun k z hz => ?_, fun k z hz => ?_⟩
  · rw [add_mul]
    refine (norm_le_norm_sub_add _ (curveStart hP k (P z))).trans (add_le_add (h0 k z) ?_)
    obtain ⟨h1, h2⟩ := hC k (P z) (by rwa [hP.height])
    rw [hP.height] at h2
    rcases lt_or_ge z.1.re (-3 / 2) with h | h
    · rw [h2 h, norm_zero]
      positivity
    · refine h1.trans ?_
      rw [mul_assoc, ← Real.exp_add]
      refine le_mul_of_one_le_right hC0 (Real.one_le_exp ?_)
      have h3 : |z.1.re| ≤ 2 := abs_le.2 ⟨by linarith, hz⟩
      nlinarith
  · have h1 : rightGauge a z.1.im z.2 * A k (P z) - frameDeriv (coverFrame n u) k
        (fun z => rightGauge a z.1.im z.2) z =
          rightGauge a z.1.im z.2 * (A k (P z) - curveStart hP k (P z)) := by
      rw [frameDeriv_rightGauge hP k (by linarith), mul_sub]
    rw [h1, norm_mul, norm_rightGauge, one_mul]
    exact (h0 k z).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (Real.exp_pos _).le)

end FurtherProofs.PropertyP
