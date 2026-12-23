/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing.TwistedMaps

/-!
# The exterior product of twisted `K`-groups through a completion

The exterior product of twisted `K`-groups goes through the `K`-group of the tensor product of the
algebras of sections.  It does not matter whether this is the algebraic tensor product or a
completion of it.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.exteriorProduct_eq_of_completion`: the exterior product
  through the `K`-group of a completion.
-/

open scoped TensorProduct

namespace KTheory

section NonUnital

variable {A B C D G : Type*} [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [NonUnitalRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [NonUnitalRing C] [Module ℂ C] [IsScalarTower ℂ C C] [SMulCommClass ℂ C C]
  [NonUnitalRing D] [Module ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [Group G]
  [TopologicalSpace G] {α : G →* (Unitization ℂ A →ₐ[ℂ] Unitization ℂ A)}
  {β : G →* (Unitization ℂ B →ₐ[ℂ] Unitization ℂ B)}
  {γ : G →* (Unitization ℂ C →ₐ[ℂ] Unitization ℂ C)}
  {δ : G →* (Unitization ℂ D →ₐ[ℂ] Unitization ℂ D)} {a : G → A →ₙₐ[ℂ] A} {b : G → B →ₙₐ[ℂ] B}
  {c : G → C →ₙₐ[ℂ] C} {d : G → D →ₙₐ[ℂ] D}

/-- The map of an equivariant map `j : D → C` takes the product `K_0^G(A) × K_0^G(B) → K_0^G(D)`
along `i : A ⊗ B → D` to the product along the composite. -/
theorem nonUnitalK0Map_productAlong (ha : ∀ g x, α g (x : A) = (a g x : A))
    (hb : ∀ g y, β g (y : B) = (b g y : B)) (hc : ∀ g z, γ g (z : C) = (c g z : C))
    (hd : ∀ g z, δ g (z : D) = (d g z : D)) (i : A ⊗[ℂ] B →ₙₐ[ℂ] D)
    (hi : ∀ g x y, i (a g x ⊗ₜ b g y) = d g (i (x ⊗ₜ y))) (j : D →ₙₐ[ℂ] C)
    (hj : ∀ g z, j (d g z) = c g (j z)) (m : A ⊗[ℂ] B →ₙₐ[ℂ] C)
    (hm : ∀ g x y, m (a g x ⊗ₜ b g y) = c g (m (x ⊗ₜ y))) (h : ∀ t, j (i t) = m t)
    (x : nonUnitalK0 ha) (y : nonUnitalK0 hb) :
    nonUnitalK0Map hd hc j hj (productAlong ha hb hd i hi x y) =
      productAlong ha hb hc m hm x y :=
  Subtype.ext (k0_map_map_eq _ _ _ _ _ _ (fun t => DFunLike.congr_fun
    (f := (unitExtension j).comp (unitExtension i)) (g := unitExtension m)
    (Unitization.algHom_ext'' fun t => by simp [h]) t) _)

end NonUnital

namespace CompactOperatorBundle.Pairing

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}
  {D : Type*} [NonUnitalRing D] [Module ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D]
  {δ : G →* (Unitization ℂ D →ₐ[ℂ] Unitization ℂ D)} {d : G → D →ₙₐ[ℂ] D}

/-- **The exterior product through a completion.**  Let `D` be an algebra with an action of the
group, as any completion of the tensor product of the algebras of sections, with an equivariant map
`i` of this tensor product into `D`, and let `j` be an equivariant map of `D` to the sections over
the product that extends the product of sections.  Then the exterior product is the product
`K_0(Γ(τ₁)) × K_0(Γ(τ₂)) → K_0(D)`, followed by the map that `j` induces. -/
theorem exteriorProduct_eq_of_completion (μ : Pairing τ₁ τ₂ τ f) (hf : IsHomeomorph f.1)
    (hd : ∀ g x, δ g (x : D) = (d g x : D))
    (i : τ₁.sectionAlgebra ⊗[ℂ] τ₂.sectionAlgebra →ₙₐ[ℂ] D)
    (hi : ∀ g x y, i (τ₁.translate g x ⊗ₜ τ₂.translate g y) = d g (i (x ⊗ₜ y)))
    (j : D →ₙₐ[ℂ] τ.sectionAlgebra) (hj : ∀ g x, j (d g x) = τ.translate g (j x))
    (hij : ∀ t, j (i t) = μ.sectionProduct hf t) (x : τ₁.twistedK) (y : τ₂.twistedK) :
    μ.exteriorProduct hf x y = nonUnitalK0Map hd τ.action_inr j hj
      (productAlong τ₁.action_inr τ₂.action_inr hd i hi x y) :=
  (nonUnitalK0Map_productAlong τ₁.action_inr τ₂.action_inr τ.action_inr hd i hi j hj _ _ hij
    x y).symm

end CompactOperatorBundle.Pairing

end KTheory
