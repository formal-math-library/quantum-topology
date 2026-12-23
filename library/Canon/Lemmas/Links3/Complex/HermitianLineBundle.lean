/-
The transition functions of the standard operations on Hermitian holomorphic line bundles.
-/
import Canon.Published3.Complex.HermitianLineBundle

/-!
# Transition functions of duals, tensor products and pullbacks

The transition functions of `trivial`, `tensor`, `dual` and `pullback`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3.HermitianLineBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M]

/-- The transition function of a trivial bundle is one. -/
theorem transition_trivial {h : M → ℝ} (h₀ : ∀ x, 0 < h x) (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ h)
    (i j : (trivial h h₀ hh).Index) (x : M) : (trivial h h₀ hh).transition i j x = 1 :=
  mul_one 1

/-- The transition functions of a tensor product are the products of those of the factors. -/
theorem transition_tensor {κ : Type*} [Fintype κ] (L : κ → HermitianLineBundle E M)
    (i j : (tensor L).Index) (x : M) :
    (tensor L).transition i j x = ∏ k, (L k).transition (i k) (j k) x :=
  mul_one (∏ k, (L k).transition (i k) (j k) x)

/-- The transition functions of a dual are inverse to those of the bundle. -/
theorem transition_dual (L : HermitianLineBundle E M) (i j : L.Index) (x : M) :
    L.dual.transition i j x = (L.transition i j x)⁻¹ :=
  mul_one (L.transition i j x)⁻¹

/-- The transition functions of a pullback are those of the bundle at the image points. -/
theorem transition_pullback (L : HermitianLineBundle E M) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {N : Type*} [TopologicalSpace N] [ChartedSpace F N] (f : N → M)
    (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ω f) (i j : L.Index) (y : N) :
    (L.pullback f hf).transition i j y = L.transition i j (f y) :=
  mul_one (L.transition i j (f y))

end Published3.HermitianLineBundle
