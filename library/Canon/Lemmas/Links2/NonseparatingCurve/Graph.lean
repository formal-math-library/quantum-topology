/-
Graphs of smooth maps of the circle as curves on the torus.
-/
import Canon.Lemmas.Manifold.CircleTangent
import Canon.Lemmas.Topology.Separating
import Canon.Manifold.Intersection
import Canon.Surface.HumphriesSystem

/-!
# Graphs of maps of the circle to itself

The graph `z ↦ (z, f z)` of a smooth map `f` of the circle to itself is a non-separating curve on
the torus.

## Main results

* `Published2.CircleGraph.hasMFDerivAt`: its differential.
* `Published2.CircleGraph.isNonseparatingCurve`: it does not disconnect the torus.
* `Published2.CircleGraph.sumDeriv_apply`: the sum of the differentials of two curves on the torus.
* `Published2.CircleGraph.surjective_mfderiv_sq`: the differential of `z ↦ z²` is surjective.
-/

namespace Published2.CircleGraph

open scoped Manifold ContDiff
open Set

variable {f : Circle → Circle}

/-- The differential of the graph `z ↦ (z, f z)`. -/
theorem hasMFDerivAt (hf : ContMDiff (𝓡 1) (𝓡 1) ∞ f) (z : Circle) :
    HasMFDerivAt (𝓡 1) ((𝓡 1).prod (𝓡 1)) (fun z => (z, f z)) z
      ((ContinuousLinearMap.id ℝ (TangentSpace (𝓡 1) z)).prod (mfderiv (𝓡 1) (𝓡 1) f z)) :=
  (hasMFDerivAt_id z).prodMk (hf.mdifferentiableAt (by simp)).hasMFDerivAt

/-- The differential of the graph is injective. -/
theorem injective_mfderiv (hf : ContMDiff (𝓡 1) (𝓡 1) ∞ f) (z : Circle) :
    Function.Injective (mfderiv (𝓡 1) ((𝓡 1).prod (𝓡 1)) (fun z => (z, f z)) z) := by
  intro v w h
  rw [(hasMFDerivAt hf z).mfderiv] at h
  exact congrArg Prod.fst h

/-- The graph of a continuous map does not disconnect the torus. -/
theorem isNonseparatingCurve (hf : Continuous f) :
    Surface.IsNonseparatingCurve (range fun z => (z, f z)) := by
  let e : Circle × Circle ≃ₜ Circle × Circle :=
    { toFun := fun x => (x.1, x.2 * f x.1)
      invFun := fun x => (x.1, x.2 * (f x.1)⁻¹)
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h1 : (range fun z => (z, f z)) = e '' (univ ×ˢ {1}) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(z, 1), ⟨trivial, rfl⟩, by simp [e]⟩
    · rintro ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
      have hw' : w = 1 := hw
      exact ⟨z, by simp [e, hw']⟩
  have h2 : (fun z => (z, f z)) = e ∘ fun z => (z, 1) := funext fun z => by simp [e]
  refine ⟨⟨fun z => (z, f z), h2 ▸ e.isEmbedding.comp (isEmbedding_prodMkLeft 1), rfl⟩, ?_⟩
  rw [h1, ← image_compl_eq e.bijective]
  exact (Circle.isConnected_compl_univ_prod_singleton Circle 1).image e e.continuous.continuousOn

/-- The circle factor `z ↦ (1, z)` does not disconnect the torus. -/
theorem isNonseparatingCurve_right :
    Surface.IsNonseparatingCurve (range fun z : Circle => ((1 : Circle), z)) := by
  refine ⟨⟨fun z => (1, z), isEmbedding_prodMkRight 1, rfl⟩, ?_⟩
  convert Circle.isConnected_compl_singleton_prod_univ Circle 1 using 2
  ext ⟨z, w⟩
  simp [eq_comm]

/-- The sum of the differentials of two curves on the torus. -/
theorem sumDeriv_apply {a b : Circle → Circle × Circle} {z w : Circle}
    {A B : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)}
    (ha : mfderiv (𝓡 1) ((𝓡 1).prod (𝓡 1)) a z = A)
    (hb : mfderiv (𝓡 1) ((𝓡 1).prod (𝓡 1)) b w = B)
    (v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    Manifold.sumDeriv (𝓡 1) (𝓡 1) ((𝓡 1).prod (𝓡 1)) a b z w v = A v.1 + B v.2 := by
  subst ha hb
  rfl

/-- The differential of `z ↦ z²` is surjective. -/
theorem surjective_mfderiv_sq (z : Circle) :
    Function.Surjective (mfderiv (𝓡 1) (𝓡 1) (fun z : Circle => z ^ 2) z) := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  have hsq : ContMDiff (𝓡 1) (𝓡 1) ∞ fun z : Circle => z ^ 2 := contMDiff_id.pow 2
  have h1 : mfderiv (𝓡 1) 𝓘(ℝ, ℂ) ((fun z : Circle => (z : ℂ)) ∘ fun z : Circle => z ^ 2)
      (Circle.exp t) ≠ 0 := by
    refine (Manifold.mfderiv_circle_ne_zero_iff
      ((Manifold.contMDiff_circle_coe.comp hsq).mdifferentiableAt (by simp))).2 ?_
    have h2 : ((fun z : Circle => (z : ℂ)) ∘ fun z : Circle => z ^ 2) ∘ Circle.exp =
        fun t : ℝ => Complex.exp (2 * t * Complex.I) := by
      funext t
      simp [Circle.coe_exp, ← Complex.exp_nat_mul]
      ring_nf
    have h3 : HasDerivAt (fun t : ℝ => Complex.exp (2 * t * Complex.I))
        (Complex.exp (2 * t * Complex.I) * (2 * 1 * Complex.I)) t :=
      (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul 2).mul_const Complex.I).cexp
    rw [h2, h3.deriv]
    simp [Complex.exp_ne_zero]
  rw [mfderiv_comp (Circle.exp t) (Manifold.contMDiff_circle_coe.mdifferentiableAt (n := ∞)
    (by simp))
    (hsq.mdifferentiableAt (by simp))] at h1
  have h4 : ∃ v, mfderiv (𝓡 1) (𝓡 1) (fun z : Circle => z ^ 2) (Circle.exp t) v ≠ 0 := by
    by_contra! h
    exact h1 (ContinuousLinearMap.ext fun v =>
      (congrArg (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) _) (h v)).trans (map_zero _))
  obtain ⟨v, hv⟩ := h4
  intro w
  have h5 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 1),
      u = mfderiv (𝓡 1) (𝓡 1) (fun z : Circle => z ^ 2) (Circle.exp t) v := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := fun h => hv (hu.symm.trans h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' u hu0).1 h5 w
  exact ⟨c • v, (map_smul _ c v).trans ((congrArg (c • ·) hu.symm).trans hc)⟩

end Published2.CircleGraph
