import Canon.Lemmas.Links2.LocalCoefficients.Transport

/-!
# Operators on singular cochains with local coefficients

A map `α : Δᵐ → Δⁿ` of standard simplices turns a function on the singular `m`-simplices of a
space into one on the `n`-simplices: the value at `σ` is the value at `σ ∘ α`, transported back to
the vertex `0` of `σ`.

## Main definitions

* `Published2.LocalCoefficients.coalong L α`: this operator.
-/

universe u v w

noncomputable section

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v, w} R X)

/-- The operator **along** a continuous map `α : Δᵐ → Δⁿ` of standard simplices, from functions on
the singular `m`-simplices of `X`, with values in the fibres of `L` over the vertices `0`, to
functions on the `n`-simplices.  The value at `σ` is the value at `σ ∘ α`, transported from the
vertex `0` of `σ ∘ α` to the vertex `0` of `σ`. -/
def coalong {m n : ℕ} (α : C(stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (n + 1)))) :
    (∀ σ : C(stdSimplex ℝ (Fin (m + 1)), X), L.obj ⟨σ (stdSimplex.vertex 0)⟩) →ₗ[R]
      ∀ σ : C(stdSimplex ℝ (Fin (n + 1)), X), L.obj ⟨σ (stdSimplex.vertex 0)⟩ :=
  LinearMap.pi fun σ =>
    transport L σ (α (stdSimplex.vertex 0)) (stdSimplex.vertex 0) ∘ₗ LinearMap.proj (σ.comp α)

/-- The value of a cochain moved along `α`. -/
theorem coalong_apply {m n : ℕ}
    (α : C(stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (n + 1))))
    (c : ∀ σ : C(stdSimplex ℝ (Fin (m + 1)), X), L.obj ⟨σ (stdSimplex.vertex 0)⟩)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    coalong L α c σ =
      transport L σ (α (stdSimplex.vertex 0)) (stdSimplex.vertex 0) (c (σ.comp α)) :=
  rfl

/-- The operator along the identity is the identity. -/
theorem coalong_id (n : ℕ) : coalong L (ContinuousMap.id (stdSimplex ℝ (Fin (n + 1)))) =
    LinearMap.id :=
  LinearMap.ext fun c => funext fun σ =>
    LinearMap.congr_fun (transport_self (L := L) σ (stdSimplex.vertex 0)) (c σ)

/-- The operator along `α ∘ β` is the operator along `β` followed by the one along `α`. -/
theorem coalong_comp {k m n : ℕ}
    (α : C(stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (n + 1))))
    (β : C(stdSimplex ℝ (Fin (k + 1)), stdSimplex ℝ (Fin (m + 1)))) :
    coalong L (α.comp β) = coalong L α ∘ₗ coalong L β := by
  refine LinearMap.ext fun c => funext fun σ => ?_
  rw [LinearMap.comp_apply, coalong_apply, coalong_apply, coalong_apply, transport_comp,
    transport_transport]
  rfl

end Published2.LocalCoefficients
