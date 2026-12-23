/-
Curves in solid tori that are immersed in a manifold.
-/
import Canon.Lemmas.Knot.ProductCurve
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Curves in immersed solid tori

Let `f : ℝ × ℂ → M` be a smooth map with injective differential. The curves `t ↦ f (c₁ t, c₂ t)`, for
regular curves `(c₁, c₂)` in `ℝ × ℂ`, are smooth and regular. For three-manifolds this is in
`Canon.Lemmas.Knot.ProductCurve`.
-/

open scoped Manifold ContDiff

namespace Published2.Links.LevelDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The velocity of the curve `t ↦ f (c₁ t, c₂ t)` is the image of the velocity of `(c₁, c₂)`. -/
theorem mfderiv_comp_curve {f : ℝ × ℂ → M}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) I ∞ f) {c₁ : ℝ → ℝ} {c₂ : ℝ → ℂ} {a : ℝ} {b : ℂ} {t : ℝ}
    (h₁ : HasDerivAt c₁ a t) (h₂ : HasDerivAt c₂ b t) :
    mfderiv 𝓘(ℝ, ℝ) I (fun t => f (c₁ t, c₂ t)) t (1 : ℝ) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) I f (c₁ t, c₂ t) (a, b) := by
  have h₁' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) c₁ t _ := h₁.hasFDerivAt.hasMFDerivAt
  have h₂' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) c₂ t _ := h₂.hasFDerivAt.hasMFDerivAt
  have hfd := ((hf.mdifferentiable (by simp)) (c₁ t, c₂ t)).hasMFDerivAt
  have h := HasMFDerivAt.comp (f := fun t => (c₁ t, c₂ t)) t hfd (h₁'.prodMk h₂')
  have h' := h.mfderiv
  have e : (f ∘ fun t => (c₁ t, c₂ t)) = fun t => f (c₁ t, c₂ t) := rfl
  rw [e] at h'
  rw [h']
  change mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) I f (c₁ t, c₂ t) ((1 : ℝ) • a, (1 : ℝ) • b) = _
  rw [one_smul, one_smul]

/-- A regular curve `(c₁, c₂)` in `ℝ × ℂ` goes to a regular curve in the manifold. -/
theorem mfderiv_comp_curve_ne_zero {f : ℝ × ℂ → M}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) I ∞ f) {c₁ : ℝ → ℝ} {c₂ : ℝ → ℂ} {a : ℝ} {b : ℂ} {t : ℝ}
    (h₁ : HasDerivAt c₁ a t) (h₂ : HasDerivAt c₂ b t) (hab : (a, b) ≠ (0 : ℝ × ℂ))
    (hinj : Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) I f (c₁ t, c₂ t))) :
    mfderiv 𝓘(ℝ, ℝ) I (fun t => f (c₁ t, c₂ t)) t ≠ 0 := fun h0 => by
  have h := mfderiv_comp_curve hf h₁ h₂
  rw [h0] at h
  exact hab (hinj (h.symm.trans (map_zero _).symm))

/-- A smooth curve `(c₁, c₂)` in `ℝ × ℂ` goes to a smooth curve in the manifold. -/
theorem contMDiff_comp_curve {f : ℝ × ℂ → M}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) I ∞ f) {c₁ : ℝ → ℝ} {c₂ : ℝ → ℂ}
    (h₁ : ContDiff ℝ ∞ c₁) (h₂ : ContDiff ℝ ∞ c₂) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t => f (c₁ t, c₂ t)) :=
  hf.comp (h₁.contMDiff.prodMk h₂.contMDiff)

/-- A smooth map of `ℝ × ℂ` to a three-manifold whose differential is injective at a point is a local
diffeomorphism there. -/
theorem isLocalDiffeomorphAt_of_injective {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {f : ℝ × ℂ → M}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) {p : ℝ × ℂ}
    (h : Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) f p)) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f p := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall hf) ⟨h, ?_⟩
  let e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) f p
  have hd : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex,
      finrank_euclideanSpace_fin]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (e : _ →ₗ[ℝ] _)) hd).1 h

end Published2.Links.LevelDiagram
