import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.HoledDisc

/-!
# Necks with another stable frame

A stable frame of a surface is a parallelisation of the product of the surface and a line. Turned
about the normal by a map to the circle it remains a stable frame: `IsStableFrame.turned`. The neck
of a surface with another stable frame is `SurfaceNeck.reframe`.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate Topology
open Set Function Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### Turned stable frames -/

section Stable

variable {R : Type} [TopologicalSpace R] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) R]
  [IsManifold (𝓡 2) ∞ R] {n : Fin 3 → R → ℝ} {u : Fin 3 → (r : R) → TangentSpace (𝓡 2) r}

/-- The tangent parts of a stable frame, turned about the normal by a map to the circle. -/
def turnedTangent (n : Fin 3 → R → ℝ) (u : Fin 3 → (r : R) → TangentSpace (𝓡 2) r) (ψ : R → ℂ)
    (i : Fin 3) (r : R) : TangentSpace (𝓡 2) r :=
  (ψ r).re • u i r + (ψ r).im • (n (i + 1) r • u (i + 2) r - n (i + 2) r • u (i + 1) r)

omit [IsManifold (𝓡 2) ∞ R] in
/-- Combinations of the turned fields. -/
theorem sum_smul_turnedTangent (ψ : R → ℂ) (c : Fin 3 → ℝ) (r : R) :
    ∑ i, c i • turnedTangent n u ψ i r = ∑ i, ((ψ r).re * c i +
      (ψ r).im * (c (i + 1) * n (i + 2) r - c (i + 2) * n (i + 1) r)) • u i r := by
  simp only [turnedTangent, Fin.sum_univ_three]
  simp only [Fin.isValue, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  module

/-- A stable frame turned about the normal by a map to the circle is a stable frame. -/
theorem IsStableFrame.turned (h : IsStableFrame (𝓡 2) n u) {ψ : R → ℂ}
    (hψ : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ) (hψ1 : ∀ r, ‖ψ r‖ = 1) :
    IsStableFrame (𝓡 2) n (turnedTangent n u ψ) where
  contMDiff_normal := h.contMDiff_normal
  contMDiff_tangent i := by
    have h1 : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun r => (ψ r).re :=
      Complex.reCLM.contDiff.contMDiff.comp hψ
    have h2 : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun r => (ψ r).im :=
      Complex.imCLM.contDiff.contMDiff.comp hψ
    exact (h1.smul_section (h.contMDiff_tangent i)).add_section (h2.smul_section
      (((h.contMDiff_normal _).smul_section (h.contMDiff_tangent _)).sub_section
        ((h.contMDiff_normal _).smul_section (h.contMDiff_tangent _))))
  sum_mul_self := h.sum_mul_self
  sum_smul r := by
    rw [sum_smul_turnedTangent]
    have h1 := h.sum_smul r
    have h2 : ∀ i : Fin 3, ((ψ r).re * n i r + (ψ r).im * (n (i + 1) r * n (i + 2) r -
        n (i + 2) r * n (i + 1) r)) • u i r = (ψ r).re • n i r • u i r := fun i => by
      rw [smul_smul]
      congr 1
      ring
    simp only [h2, ← Finset.smul_sum, h1, smul_zero]
  eq_zero r c h1 h2 := by
    rw [sum_smul_turnedTangent] at h2
    have h3 := h.sum_mul_self r
    have h4 : (ψ r).re ^ 2 + (ψ r).im ^ 2 = 1 := by
      simpa [hψ1, Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq (ψ r))
    rw [Fin.sum_univ_three] at h1 h3
    have h5 := h.eq_zero r _ (by
      rw [Fin.sum_univ_three]
      change ((ψ r).re * c 0 + (ψ r).im * (c 1 * n 2 r - c 2 * n 1 r)) * n 0 r +
        ((ψ r).re * c 1 + (ψ r).im * (c 2 * n 0 r - c 0 * n 2 r)) * n 1 r +
        ((ψ r).re * c 2 + (ψ r).im * (c 0 * n 1 r - c 1 * n 0 r)) * n 2 r = 0
      linear_combination (ψ r).re * h1) h2
    have h6 : (ψ r).re * c 0 + (ψ r).im * (c 1 * n 2 r - c 2 * n 1 r) = 0 := congrFun h5 0
    have h7 : (ψ r).re * c 1 + (ψ r).im * (c 2 * n 0 r - c 0 * n 2 r) = 0 := congrFun h5 1
    have h8 : (ψ r).re * c 2 + (ψ r).im * (c 0 * n 1 r - c 1 * n 0 r) = 0 := congrFun h5 2
    have h9 : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 = 0 := by
      linear_combination
        ((ψ r).re * c 0 + (ψ r).im * (c 1 * n 2 r - c 2 * n 1 r)) * h6 +
        ((ψ r).re * c 1 + (ψ r).im * (c 2 * n 0 r - c 0 * n 2 r)) * h7 +
        ((ψ r).re * c 2 + (ψ r).im * (c 0 * n 1 r - c 1 * n 0 r)) * h8 -
        (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2) * h4 - (ψ r).im ^ 2 * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2) * h3 +
        (ψ r).im ^ 2 * (c 0 * n 0 r + c 1 * n 1 r + c 2 * n 2 r) * h1
    have h10 : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2)]
    ext i
    fin_cases i
    exacts [h10.1, h10.2.1, h10.2.2]
  exists_eq r v := by
    have h4 : (ψ r).re ^ 2 + (ψ r).im ^ 2 = 1 := by
      simpa [hψ1, Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq (ψ r))
    obtain ⟨b, rfl⟩ := h.exists_eq r v
    have hsum : ∀ (f : Fin 3 → ℝ) (i : Fin 3), ∑ j, f j = f i + f (i + 1) + f (i + 2) :=
      fun f i => by
        rw [Fin.sum_univ_three]
        fin_cases i
        exacts [rfl, by change _ = f 1 + f 2 + f 0; ring, by change _ = f 2 + f 0 + f 1; ring]
    -- the tangent part of `b`
    let t : ℝ := ∑ j, b j * n j r
    have h3 (i : Fin 3) := (hsum _ i).symm.trans (h.sum_mul_self r)
    have ht (i : Fin 3) : t = _ := hsum _ i
    let d (i : Fin 3) : ℝ := b i - t * n i r
    refine ⟨fun i => (ψ r).re * d i -
      (ψ r).im * (d (i + 1) * n (i + 2) r - d (i + 2) * n (i + 1) r), ?_⟩
    rw [sum_smul_turnedTangent]
    have h5 : ∀ i, (ψ r).re * ((ψ r).re * d i - (ψ r).im * (d (i + 1) * n (i + 2) r -
        d (i + 2) * n (i + 1) r)) + (ψ r).im * (((ψ r).re * d (i + 1) - (ψ r).im *
          (d (i + 1 + 1) * n (i + 1 + 2) r - d (i + 1 + 2) * n (i + 1 + 1) r)) * n (i + 2) r -
            ((ψ r).re * d (i + 2) - (ψ r).im * (d (i + 2 + 1) * n (i + 2 + 2) r -
              d (i + 2 + 2) * n (i + 2 + 1) r)) * n (i + 1) r) = b i - t * n i r := fun i => by
      have h6 : ∀ i j : Fin 3, i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 2 = i + 1 ∧
        i + 2 + 1 = i := by decide
      simp only [h6 i i, d]
      linear_combination (b i - t * n i r) * h4 + (ψ r).im ^ 2 * b i * h3 i +
        (ψ r).im ^ 2 * n i r * ht i
    simp only [h5, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, h.sum_smul r,
      smul_zero, sub_zero]

end Stable

/-- The neck of a surface with another stable frame of the surface. -/
def SurfaceNeck.reframe (K : SurfaceNeck) {n : Fin 3 → K → ℝ}
    {u : Fin 3 → (s : K) → TangentSpace (𝓡 2) s} (h : IsStableFrame (𝓡 2) n u) : SurfaceNeck :=
  { K with
    normal := n
    tangent := u
    isStableFrame := h }

end FurtherProofs.PropertyP
