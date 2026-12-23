/-
The two-form of a fibre product with a gauge cover.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.DifferentialForm.Linear

/-!
# The two-form of a fibre product

Let `p₁ : N → X` and `p₂ : N → V` be smooth maps with `Φ₀ ∘ p₁ = hol ∘ p₂`, and let `η` and `ε` be
forms on `X` and `V` with differentials `-Φ₀^*χ` and `-hol^*χ`. Then `p₁^*η - p₂^*ε` is closed,
it is invariant under maps over invariant maps, and for two-forms it is weakly nondegenerate when
the differentials of the projections embed the tangent spaces of `N` onto the fibre products.

## Main results

* `Manifold.extDeriv_fibreForm`: closedness.
* `Manifold.pullback_fibreForm`: invariance.
* `Manifold.eq_zero_of_fibreForm`: nondegeneracy.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}
  {p₁ : N → X} {p₂ : N → V} {Φ₀ : X → G} {hol : V → G}

/-- The pull-back along a map over invariant maps preserves the form. -/
theorem pullback_fibreForm {f : N → N} {f₁ : X → X} {f₂ : V → V} (hf : MDifferentiable I I f)
    (hf₁ : MDifferentiable IX IX f₁) (hf₂ : MDifferentiable 𝓘(ℝ, V) 𝓘(ℝ, V) f₂)
    (hp₁ : MDifferentiable I IX p₁) (hp₂ : MDifferentiable I 𝓘(ℝ, V) p₂)
    (h₁ : p₁ ∘ f = f₁ ∘ p₁) (h₂ : p₂ ∘ f = f₂ ∘ p₂)
    {η : (x : X) → TangentSpace IX x [⋀^Fin k]→L[ℝ] W} (hη : pullback IX IX f₁ η = η)
    {ε : (a : V) → TangentSpace 𝓘(ℝ, V) a [⋀^Fin k]→L[ℝ] W}
    (hε : pullback 𝓘(ℝ, V) 𝓘(ℝ, V) f₂ ε = ε) :
    pullback I I f (pullback I IX p₁ η - pullback I 𝓘(ℝ, V) p₂ ε) =
      pullback I IX p₁ η - pullback I 𝓘(ℝ, V) p₂ ε := by
  have hsub : ∀ a b : (z : N) → TangentSpace I z [⋀^Fin k]→L[ℝ] W,
      pullback I I f (a - b) = pullback I I f a - pullback I I f b := fun a b => rfl
  rw [hsub, ← pullback_comp hp₁ hf, ← pullback_comp hp₂ hf, h₁, h₂, pullback_comp hf₁ hp₁,
    pullback_comp hf₂ hp₂, hη, hε]

variable [IsManifold I ∞ N] [IsManifold IX ∞ X]

/-- **The form is closed.** -/
theorem extDeriv_fibreForm (hp₁ : ContMDiff I IX ∞ p₁) (hp₂ : ContMDiff I 𝓘(ℝ, V) ∞ p₂)
    (hΦ : MDifferentiable IX IG Φ₀) (hhol : MDifferentiable 𝓘(ℝ, V) IG hol)
    (hrel : ∀ z, Φ₀ (p₁ z) = hol (p₂ z))
    {η : (x : X) → TangentSpace IX x [⋀^Fin k]→L[ℝ] W} (hη : IsSmoothForm IX η)
    {ε : (a : V) → TangentSpace 𝓘(ℝ, V) a [⋀^Fin k]→L[ℝ] W}
    (hε : IsSmoothForm 𝓘(ℝ, V) ε) {χ : (x : G) → TangentSpace IG x [⋀^Fin (k + 1)]→L[ℝ] W}
    (hηd : extDeriv IX η = -pullback IX IG Φ₀ χ)
    (hεd : extDeriv 𝓘(ℝ, V) ε = -pullback 𝓘(ℝ, V) IG hol χ) :
    IsSmoothForm I (pullback I IX p₁ η - pullback I 𝓘(ℝ, V) p₂ ε) ∧
      extDeriv I (pullback I IX p₁ η - pullback I 𝓘(ℝ, V) p₂ ε) = 0 := by
  have h1 : IsSmoothForm I (pullback I IX p₁ η) := hη.pullback hp₁
  have h2 : IsSmoothForm I (pullback I 𝓘(ℝ, V) p₂ ε) := hε.pullback hp₂
  refine ⟨h1.sub h2, ?_⟩
  rw [show pullback I IX p₁ η - pullback I 𝓘(ℝ, V) p₂ ε =
      pullback I IX p₁ η + (-1 : ℝ) • pullback I 𝓘(ℝ, V) p₂ ε by rw [neg_one_smul, sub_eq_add_neg],
    extDeriv_add h1 (h2.const_smul (-1)), extDeriv_smul, extDeriv_pullback hη hp₁,
    extDeriv_pullback hε hp₂, hηd, hεd, neg_one_smul]
  show -pullback I IX p₁ (pullback IX IG Φ₀ χ) +
    - -pullback I 𝓘(ℝ, V) p₂ (pullback 𝓘(ℝ, V) IG hol χ) = 0
  rw [← pullback_comp hΦ (hp₁.mdifferentiable (by simp)),
    ← pullback_comp hhol (hp₂.mdifferentiable (by simp)),
    show Φ₀ ∘ p₁ = hol ∘ p₂ from funext hrel, neg_neg, neg_add_cancel]

omit [IsManifold I ∞ N] [IsManifold IX ∞ X] in
/-- **The form is weakly nondegenerate** when its kernel is killed by `dp₂`, the differential of
`p₁` is onto, that of the pair is injective and the kernel of `η` meets that of `dΦ₀` in zero. -/
theorem eq_zero_of_fibreForm {η : (x : X) → TangentSpace IX x [⋀^Fin 2]→L[ℝ] ℝ}
    {ε : (a : V) → TangentSpace 𝓘(ℝ, V) a [⋀^Fin 2]→L[ℝ] ℝ} {z : N}
    (hsurj : Surjective (mfderiv I IX p₁ z))
    (hinj : ∀ u, mfderiv I IX p₁ z u = 0 → mfderiv I 𝓘(ℝ, V) p₂ z u = 0 → u = 0)
    (hrel : ∀ u, mfderiv IX IG Φ₀ (p₁ z) (mfderiv I IX p₁ z u) =
      mfderiv 𝓘(ℝ, V) IG hol (p₂ z) (mfderiv I 𝓘(ℝ, V) p₂ z u))
    (hdis : ∀ x, (∀ y, η (p₁ z) ![x, y] = 0) → mfderiv IX IG Φ₀ (p₁ z) x = 0 → x = 0)
    (hp : ∀ u, (∀ w, (pullback I IX p₁ η - pullback I 𝓘(ℝ, V) p₂ ε) z ![u, w] = 0) →
      mfderiv I 𝓘(ℝ, V) p₂ z u = 0)
    {u : TangentSpace I z}
    (hu : ∀ w, (pullback I IX p₁ η - pullback I 𝓘(ℝ, V) p₂ ε) z ![u, w] = 0) : u = 0 := by
  have h2 := hp u hu
  refine hinj u (hdis _ (fun y => ?_) ((hrel u).trans ?_)) h2
  · obtain ⟨w, rfl⟩ := hsurj y
    have h := hu w
    simp only [Pi.sub_apply, ContinuousAlternatingMap.sub_apply, pullback_apply] at h
    have e1 : (fun i => mfderiv I IX p₁ z (![u, w] i)) =
        ![mfderiv I IX p₁ z u, mfderiv I IX p₁ z w] := funext fun i => by fin_cases i <;> rfl
    have e2 : (fun i => mfderiv I 𝓘(ℝ, V) p₂ z (![u, w] i)) =
        ![mfderiv I 𝓘(ℝ, V) p₂ z u, mfderiv I 𝓘(ℝ, V) p₂ z w] :=
      funext fun i => by fin_cases i <;> rfl
    rw [e1, e2, h2, (ε (p₂ z)).map_coord_zero (m := ![(0 : TangentSpace 𝓘(ℝ, V) (p₂ z)), _]) 0 rfl,
      sub_zero] at h
    exact h
  · rw [h2]
    exact map_zero _

end Manifold
