/-
Solid tori under the conifold transition.
-/
import Canon.Lemmas.Geometry.Conifold.LagrangianIff

/-!
# Solid tori under the conifold transition

## Main results

* `SkeinCount.isProperSolidTorus_conifoldMap`: solid tori off the sphere give solid tori.
* `SkeinCount.isLagrangianImmersion_conifoldMap`: Lagrangians for `ω₀ + β` give Lagrangians for `η`.
-/

open ConifoldTransition
open scoped ContDiff

noncomputable section

namespace SkeinCount

variable {G : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}

/-- The transition of a smooth map. -/
theorem contDiff_conifoldMap_comp (hG : ContDiff ℝ ∞ G)
    (hm : ∀ x, G x ∈ cotangentSphere ∧ (G x).2 ≠ 0) :
    ContDiff ℝ ∞ fun x => conifoldMap (G x) :=
  contDiff_iff_contDiffAt.2 fun x =>
    (contDiffAt_conifoldMap (hm x).1 (hm x).2).comp x hG.contDiffAt

/-- The derivative of the transition of a torus. -/
theorem fderiv_conifoldMap_comp (hG : ContDiff ℝ ∞ G)
    (hm : ∀ x, G x ∈ cotangentSphere ∧ (G x).2 ≠ 0) (x : ℝ × ℂ) :
    fderiv ℝ (fun x => conifoldMap (G x)) x =
      (fderiv ℝ conifoldMap (G x)).comp (fderiv ℝ G x) :=
  fderiv_comp x ((contDiffAt_conifoldMap (hm x).1 (hm x).2).differentiableAt (by simp))
    (hG.differentiable (by simp) x)

/-- The derivatives of a torus in the cotangent bundle are tangent vectors. -/
theorem fderiv_mem_tangent (hG : ContDiff ℝ ∞ G) (hm : ∀ x, G x ∈ cotangentSphere ∧ (G x).2 ≠ 0)
    (x u : ℝ × ℂ) : fderiv ℝ G x u ∈ cotangentSphereTangent (G x) :=
  fderiv_mem_cotangentSphereTangent (hG.differentiable (by simp) x)
    (Filter.Eventually.of_forall fun y => (hm y).1) u

/-- The transition of an immersed torus is immersed. -/
theorem injective_fderiv_conifoldMap_comp (hG : ContDiff ℝ ∞ G)
    (hm : ∀ x, G x ∈ cotangentSphere ∧ (G x).2 ≠ 0) {x : ℝ × ℂ}
    (h : Function.Injective (fderiv ℝ G x)) :
    Function.Injective (fderiv ℝ (fun x => conifoldMap (G x)) x) := by
  rw [fderiv_conifoldMap_comp hG hm]
  exact fun u v huv => h (injOn_fderiv_conifoldMap (hm x).1 (hm x).2
    (fderiv_mem_tangent hG hm x u) (fderiv_mem_tangent hG hm x v) huv)

/-- **Solid tori** in the cotangent bundle off the sphere give solid tori in the resolved
conifold. -/
theorem isProperSolidTorus_conifoldMap (hG : IsProperSolidTorus G)
    (hm : ∀ x, G x ∈ cotangentSphere ∧ (G x).2 ≠ 0) :
    IsProperSolidTorus fun x => conifoldMap (G x) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hG
  refine ⟨contDiff_conifoldMap_comp h1 hm, fun t v => congrArg _ (h2 t v),
    fun x => injective_fderiv_conifoldMap_comp h1 hm (h3 x),
    fun x y h => h4 x y (injOn_conifoldMap (hm x) (hm y) h), fun R => ?_⟩
  refine (h5 (max 1 (R ^ 2))).subset fun x ⟨hx, h⟩ => ⟨hx, ?_⟩
  rw [Prod.norm_def, (hm x).1.1]
  refine max_le_max le_rfl ?_
  have hs := sum_normSq_conifoldMap (hm x).1 (hm x).2
  have hb : ∀ i j, Complex.normSq ((conifoldMap (G x)).2 i j) ≤ R ^ 2 := fun i j => by
    rw [← Complex.sq_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (((norm_le_pi_norm _ j).trans
      (norm_le_pi_norm _ i)).trans ((norm_snd_le _).trans h)) 2
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hs
  linarith [hb 0 0, hb 0 1, hb 1 0, hb 1 1]

/-- **Lagrangians** for `ω₀ + β` give Lagrangians for the Kähler form `η`. -/
theorem isLagrangianImmersion_conifoldMap {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ} (hη : IsKahlerForm η)
    (hG : IsLagrangianImmersion cotangentSphereTangent (canonicalForm + conifoldDiscrepancy η) G)
    (hm : ∀ x, G x ∈ cotangentSphere ∧ (G x).2 ≠ 0) :
    IsLagrangianImmersion resolvedConifoldTangent η fun x => conifoldMap (G x) := by
  refine isLagrangianImmersion_resolvedConifold hη (contDiff_conifoldMap_comp hG.1 hm)
    (fun x => (conifoldMap_mem (hm x).1 (hm x).2).1)
    (fun x => injective_fderiv_conifoldMap_comp hG.1 hm (hG.2 x).1) fun x u v => ?_
  have h := hG.isotropic x u v
  rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, conifoldDiscrepancy_tangent η (hm x).1
    (hm x).2 (fderiv_mem_tangent hG.1 hm x u) (fderiv_mem_tangent hG.1 hm x v),
    add_sub_cancel] at h
  rw [fderiv_conifoldMap_comp hG.1 hm]
  exact h

end SkeinCount
