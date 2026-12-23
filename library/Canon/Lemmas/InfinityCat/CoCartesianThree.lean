import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.NerveFibration

/-!
# The universal property of a coCartesian edge in dimension three

A coCartesian edge `e` has the expected uniqueness property: three `2`-simplices that fit
together along the edges out of the source of `e`, the first two of them with `e` as their
first edge, are faces of a `3`-simplex, over any prescribed `3`-simplex of the base
(`InfinityCat.IsCoCartesianEdge.exists_three_simplex`).  The fourth face of this `3`-simplex
compares the two factorisations through `e`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {X S : SSet.{u}}

/-- The edge from `0` to `1` of the horn `Λ[3, 0]` is the edge from `0` to `1` of its face
opposite to the vertex `3`. -/
theorem hornInitialEdge_one :
    hornInitialEdge.{u} 1 =
      (Λ[3, 0] : SSet.{u}).δ 2 (horn.face.{u} (0 : Fin 4) 3 (by decide)) := by
  apply Subtype.ext
  apply stdSimplex.objEquiv.injective
  ext i
  fin_cases i <;> rfl

/-- A coCartesian edge `e` has the expected universal property in dimension `3`.  Let `σ₃`,
`σ₂`, `σ₁` be `2`-simplices, thought of as the faces with vertices `0 1 2`, `0 1 3` and
`0 2 3` of a `3`-simplex, that agree on the edges `0 1`, `0 2` and `0 3`, the edge `0 1`
being `e`.  Then they are the faces of a `3`-simplex, over any prescribed `3`-simplex of the
base with the images of `σ₁`, `σ₂`, `σ₃` as its faces. -/
theorem IsCoCartesianEdge.exists_three_simplex {p : X ⟶ S} {e : X _⦋1⦌}
    (he : IsCoCartesianEdge p e) (σ₁ σ₂ σ₃ : X _⦋2⦌) (h₃ : X.δ 2 σ₃ = e)
    (h₂₃ : X.δ 2 σ₂ = X.δ 2 σ₃) (h₁₃ : X.δ 2 σ₁ = X.δ 1 σ₃) (h₁₂ : X.δ 1 σ₁ = X.δ 1 σ₂)
    (τ : S _⦋3⦌) (hτ₁ : S.δ 1 τ = p.app _ σ₁) (hτ₂ : S.δ 2 τ = p.app _ σ₂)
    (hτ₃ : S.δ 3 τ = p.app _ σ₃) :
    ∃ ρ : X _⦋3⦌, X.δ 1 ρ = σ₁ ∧ X.δ 2 ρ = σ₂ ∧ X.δ 3 ρ = σ₃ ∧ p.app _ ρ = τ := by
  let g : Fin 4 → X _⦋2⦌ := ![σ₃, σ₁, σ₂, σ₃]
  let f : ∀ (j : Fin 4) (_ : j ≠ 0), Δ[2] ⟶ X := fun j _ => SSet.yonedaEquiv.symm (g j)
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;>
      first
        | exact absurd rfl hj
        | exact absurd rfl hk
        | exact absurd hjk (by decide)
        | skip
    · exact (stdSimplex_δ_comp_yonedaEquiv_symm _ _).trans
        ((congrArg SSet.yonedaEquiv.symm h₁₂).trans (stdSimplex_δ_comp_yonedaEquiv_symm _ _).symm)
    · exact (stdSimplex_δ_comp_yonedaEquiv_symm _ _).trans
        ((congrArg SSet.yonedaEquiv.symm h₁₃).trans (stdSimplex_δ_comp_yonedaEquiv_symm _ _).symm)
    · exact (stdSimplex_δ_comp_yonedaEquiv_symm _ _).trans
        ((congrArg SSet.yonedaEquiv.symm h₂₃).trans (stdSimplex_δ_comp_yonedaEquiv_symm _ _).symm)
  have hτ : ∀ (j : Fin 4) (hj : j ≠ 0), S.δ j τ = p.app _ (g j) := by
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · exact hτ₁
    · exact hτ₂
    · exact hτ₃
  have hcomm : hf.desc ≫ p = Λ[3, 0].ι ≫ SSet.yonedaEquiv.symm τ := by
    apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc, horn.IsCompatible.ι_desc, horn.ι_ι_assoc,
      stdSimplex_δ_comp_yonedaEquiv_symm, hτ j hj]
    exact yonedaEquiv_symm_comp _ _
  have hedge : hf.desc.app _ (hornInitialEdge 1) = e := by
    rw [hornInitialEdge_one, ← h₃]
    refine (SSet.δ_naturality_apply hf.desc (2 : Fin 3) _).trans (congrArg (X.δ 2) ?_)
    rw [← horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp, horn.IsCompatible.ι_desc]
    exact Equiv.apply_symm_apply _ _
  obtain ⟨ρ, hρ, hρp⟩ := he 1 hf.desc (SSet.yonedaEquiv.symm τ) hcomm hedge
  have hface : ∀ (j : Fin 4) (hj : j ≠ 0), X.δ j (SSet.yonedaEquiv ρ) = g j := by
    intro j hj
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex_δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← horn.ι_ι_assoc 0 j hj,
      hρ, horn.IsCompatible.ι_desc]
  refine ⟨SSet.yonedaEquiv ρ, hface 1 (by decide), hface 2 (by decide), hface 3 (by decide), ?_⟩
  rw [← SSet.yonedaEquiv_comp, hρp, Equiv.apply_symm_apply]

end InfinityCat
