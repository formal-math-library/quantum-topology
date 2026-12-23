/-
Tamed almost complex structures, changed to the complex structure far out.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.CutPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ComplexStructure
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Motions
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tamed structures with a cut-off

A path of almost complex structures on a Kähler submanifold that the Kähler form tames can be
changed to the complex structure where a smooth function is negative, without a change where the
function is at least `1`, and stays tamed.

## Main results

* `SeidelSmith.exists_isTamedStructure_of_pos`
-/

open Function HeegaardFloer HeegaardFloer.PathCoefficients EmbeddedKahler Set
open FloerAnalysis FloerAnalysis.Scaling FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

/-- **Blended structures are tamed.**  If a bilinear form that is invariant under `I` tames the
structures `A` and `I`, it tames the structures between them. -/
theorem blendStructure_pos {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : ∀ v w, B v w = -B w v) {A I : V →L[ℝ] V} (hA : A * A = -1)
    (hI : I * I = -1) (hAB : ∀ v, v ≠ 0 → 0 < B v (A v)) (hIB : ∀ v, v ≠ 0 → 0 < B v (I v))
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hN : IsUnit (blendDiff c I I A I + (I + I))) {v : V}
    (hv : v ≠ 0) : 0 < B v (blendStructure c I I A I I v) := by
  have hAA : ∀ u, A (A u) = -u := ContinuousLinearMap.ext_iff.1 hA
  have hII : ∀ u, I (I u) = -u := ContinuousLinearMap.ext_iff.1 hI
  set N : V →L[ℝ] V := blendDiff c I I A I + (I + I) with hNdef
  have hNu : ∀ u, N u = c • A u + (2 - c) • I u := fun u => by
    have h : N u = (1 - c) • (I u - I u) + c • (A u - I u) + (I u + I u) := rfl
    rw [h]
    module
  set u := Ring.inverse N v with hu
  have huv : N u = v := ContinuousLinearMap.ext_iff.1 (Ring.mul_inverse_cancel N hN) v
  have hu0 : u ≠ 0 := fun h => hv (by rw [← huv, h, map_zero])
  have hblend : blendStructure c I I A I I v = N (I u) := by
    rw [blendStructure, deformStructure, sub_zero]
    rfl
  have hw : A u + I u ≠ 0 := fun h => by
    have h1 := hAB u hu0
    rw [eq_neg_of_add_eq_zero_left h, map_neg] at h1
    linarith [hIB u hu0]
  have h1 := hAB _ hw
  have h2 := hAB u hu0
  have h3 := hIB u hu0
  have h4 := hAB (I u) fun h => h3.ne' (by rw [h, map_zero])
  rw [hblend, ← huv, hNu, hNu, hII]
  simp only [map_add, map_smul, map_neg, add_apply, smul_apply, smul_eq_mul, hAA] at h1 ⊢
  rw [hB (A u) u, hB (I u) u] at h1 ⊢
  have hc1 : 0 ≤ 1 - c := sub_nonneg.2 hc.2
  have h5 : 0 ≤ 2 * c * (1 - c) * (B u (A u) + B (I u) (A (I u))) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hc.1) hc1) (add_pos h2 h4).le
  rcases hc.1.eq_or_lt with rfl | hc0
  · linarith
  · linarith [mul_pos (pow_pos hc0 2) h1, mul_nonneg hc1 h3.le]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E}

/-- **Cut-off of a tamed structure.** -/
theorem exists_isTamedStructure_of_pos (hι : IsKahlerEmbedding (d := d) ι)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (p : M) (v : Fin d → ℂ), v ≠ 0 →
      0 < inducedForm ι p v (J s p v))
    {ρ : M → ℝ} (hρ : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ ρ) :
    ∃ J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M, IsTamedStructure ι {p | 0 ≤ ρ p} J' ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, 1 ≤ ρ p → J' s p = J s p := by
  have hχ : ∀ r, Real.smoothTransition r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨Real.smoothTransition.nonneg r, Real.smoothTransition.le_one r⟩
  have hsq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, endAt J s p * endAt J s p = -1 := fun s hs p =>
    ContinuousLinearMap.ext (hJ.1 s hs p)
  have hnear : IsNearI J := isNearI_of_pos fun s hs p => ⟨fun v => kahlerForm ι p v, fun v hv =>
    ⟨hpos s hs p v hv, (isTamingForm_kahlerForm hι p).pos v hv⟩⟩
  refine ⟨fun s p => cutPath Real.smoothTransition J (ρ p) s p,
    ⟨isAlmostComplexPath_of_contDiffOn_coefficients (fun s hs p v => ContinuousLinearMap.ext_iff.1
      (hnear.endAt_cutPath_mul_self hχ (ρ p) hs p) v) fun p₀ => ?_, fun s hs p v hv => ?_,
    fun s hs p hp => ?_⟩, fun s hs p hp => ?_⟩
  · refine (hnear.contDiffOn_coefficients_cutPath hJ (isAlmostComplexPath_complexStructurePath hι)
      Real.smoothTransition.contDiff hχ p₀).comp (t := univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ
        (extChartAt 𝓘(ℝ, Fin d → ℂ) p₀).target))
      (f := fun q : ℝ × (Fin d → ℂ) => (ρ ((extChartAt 𝓘(ℝ, Fin d → ℂ) p₀).symm q.2), q))
      (ContDiffOn.prodMk ?_ contDiffOn_id) fun q hq => ⟨mem_univ _, hq⟩
    exact (contMDiffOn_iff_contDiffOn.1 (hρ.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm p₀))).comp contDiffOn_snd fun q hq => hq.2
  · have hB := isTamingForm_kahlerForm hι p
    exact blendStructure_pos hB.skew (hsq s hs p) mulI_mul_mulI (hpos s hs p) hB.pos (hχ (ρ p))
      (hnear.isUnit_blendSum (hχ (ρ p)) hs p) hv
  · exact endAt_cutPath_of_eq_zero (Real.smoothTransition.zero_of_nonpos (not_le.1 hp).le) s p
  · exact hnear.endAt_cutPath_of_eq_one (Real.smoothTransition.one_of_one_le hp) hs (hsq s hs p)

end SeidelSmith
