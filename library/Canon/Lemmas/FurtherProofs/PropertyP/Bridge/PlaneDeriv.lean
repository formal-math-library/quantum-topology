/-
Maps of the plane on the product of the plane and a surface.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PlanarMap
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SurfaceNeck

/-!
# Derivatives of maps of the plane

## Main definition

* `FurtherProofs.PropertyP.planeDeriv γ w`: the matrix of the derivative of `γ` at `w`.

## Main result

* `FurtherProofs.PropertyP.IsStableFrame.isPlaneAt`: on the product of the plane and a surface a
  map of the plane is planar.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module

noncomputable section

namespace FurtherProofs.PropertyP

/-- The derivative of a map of the plane: the rows are the images of `1` and `i`. -/
def planeDeriv (γ : ℂ → ℂ) (w : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(fderiv ℝ γ w 1).re, (fderiv ℝ γ w 1).im;
    (fderiv ℝ γ w Complex.I).re, (fderiv ℝ γ w Complex.I).im]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {n : Fin 3 → S → ℝ} {u : Fin 3 → (s : S) → TangentSpace (𝓡 2) s}

/-- **Maps of the plane** on the product of the plane and a surface. -/
theorem IsStableFrame.isPlaneAt (h : IsStableFrame (𝓡 2) n u) {γ : ℂ → ℂ} {w : ℂ}
    (hγ : ContDiffAt ℝ ∞ γ w) (s : S) :
    IsPlaneAt (stableFrame planeFrame n u) (stableFrame planeFrame n u) (normalField n s)
      (planeDeriv γ w) (fun p : ℂ × S => (γ p.1, p.2)) (w, s) := by
  refine ⟨(hγ.contMDiffAt.comp (w, s) contMDiffAt_fst).prodMk contMDiffAt_snd, fun i => ?_⟩
  have h1 : HasMFDerivAt (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2))
      (fun p : ℂ × S => (γ p.1, p.2)) (w, s) _ :=
    (((hγ.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt).comp (w, s)
      (hasMFDerivAt_fst (I := 𝓘(ℝ, ℂ)) (I' := 𝓡 2) (w, s))).prodMk
        (hasMFDerivAt_snd (I := 𝓘(ℝ, ℂ)) (I' := 𝓡 2) (w, s))
  rw [h1.mfderiv]
  set D := planeDeriv γ w with hD
  set q := normalField n s
  have hq : ∀ j : Fin 3, planeBasis q j.succ 0 = 0 ∧ planeBasis q j.succ 1 = n j s := fun j => by
    fin_cases j <;> exact ⟨rfl, rfl⟩
  have h0 : planeBasis q 0 0 = 1 ∧ planeBasis q 0 1 = 0 := ⟨rfl, rfl⟩
  have hM : ∀ i j, planeMatrix q D i j = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j +
      ((planeBasis q i 0 * (D 0 0 - 1) + planeBasis q i 1 * D 1 0) * planeBasis q j 0 +
        (planeBasis q i 0 * D 0 1 + planeBasis q i 1 * (D 1 1 - 1)) * planeBasis q j 1) :=
    fun i j => by
      simp [planeMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  refine Eq.trans ?_ (sum_smul_stableFrame (fun j => planeMatrix q D i j) ((γ w, s) : ℂ × S)).symm
  have h00 : planeMatrix q D 0 0 = D 0 0 := by simp [hM, h0]
  have h01 : ∀ j : Fin 3, planeMatrix q D 0 j.succ = D 0 1 * n j s := fun j => by
    simp [hM, h0, hq, (Fin.succ_ne_zero j).symm]
  have h10 : ∀ i : Fin 3, planeMatrix q D i.succ 0 = n i s * D 1 0 := fun i => by
    simp [hM, h0, hq]
  have h11 : ∀ i j : Fin 3, planeMatrix q D i.succ j.succ =
      (if i = j then 1 else 0) + n i s * (D 1 1 - 1) * n j s := fun i j => by
    simp [hM, hq, Matrix.one_apply]
  have h2 := h.sum_mul_self s
  have h3 : ∑ j, n j s • (u j s : EuclideanSpace ℝ (Fin 2)) = 0 := h.sum_smul s
  have hv : ∀ v : ℂ, (v.re • (1 : ℂ) + v.im • Complex.I : ℂ) = v := fun v => by simp
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Prod.ext ?_ ?_
    · refine (hv (fderiv ℝ γ w 1)).symm.trans ?_
      show D 0 0 • (1 : ℂ) + D 0 1 • Complex.I = planeMatrix q D 0 0 • (1 : ℂ) +
        (∑ j : Fin 3, planeMatrix q D 0 j.succ * n j s) • Complex.I
      simp only [h00, h01, mul_assoc, ← Finset.mul_sum, h2, mul_one]
    · show (0 : EuclideanSpace ℝ (Fin 2)) =
        ∑ j : Fin 3, planeMatrix q D 0 j.succ • (u j s : EuclideanSpace ℝ (Fin 2))
      simp only [h01, mul_smul, ← Finset.smul_sum, h3, smul_zero]
      rfl
  · refine Prod.ext ?_ ?_
    · refine (map_smul (fderiv ℝ γ w) (n i s) Complex.I).trans ?_
      rw [← hv (fderiv ℝ γ w Complex.I)]
      show n i s • (D 1 0 • (1 : ℂ) + D 1 1 • Complex.I) = planeMatrix q D i.succ 0 • (1 : ℂ) +
        (∑ j : Fin 3, planeMatrix q D i.succ j.succ * n j s) • Complex.I
      simp only [h10, h11, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, h2,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_one, smul_add,
        smul_smul]
      congr 2
      ring
    · show (u i s : EuclideanSpace ℝ (Fin 2)) =
        ∑ j : Fin 3, planeMatrix q D i.succ j.succ • (u j s : EuclideanSpace ℝ (Fin 2))
      simp only [h11, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, h3, smul_zero,
        add_zero, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end FurtherProofs.PropertyP
