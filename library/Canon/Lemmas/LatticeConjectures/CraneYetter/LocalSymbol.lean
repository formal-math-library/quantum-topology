/-
The symbol of a four-simplex as a function of ten labels and five indices.
-/
import Canon.CraneYetter.InvariantValue

/-!
# The symbol of a four-simplex on explicit labels

The Crane–Yetter symbol of a four-simplex sees its ten triangle labels and the five indices at
its tetrahedra alone. So it is a function of these, whatever the complex.

## Main definitions

* `LatticeConjectures.simplexSymbol`: the symbol on given labels and indices.

## Main results

* `LatticeConjectures.symbol_eq_simplexSymbol`: the symbol of a four-simplex of a complex.
-/

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex CraneYetter TensorCat

universe w v u

namespace LatticeConjectures

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

open Classical in
/-- The symbol of a four-simplex `0 < 1 < 2 < 3 < 4`, positive when `positive` holds, whose
triangles have the labels `xᵢⱼₖ` and whose tetrahedron without the vertex `m` has the index
`bₘ`. -/
noncomputable def simplexSymbol (θ : 𝟭 C ≅ 𝟭 C) {I : Type*} (S : I → C)
    {ι : I → I → I → I → Type*}
    (B : ∀ a b c d, Module.Basis (ι a b c d) k (S a ⊗ S b ⟶ S c ⊗ S d)) (positive : Prop)
    {x₀₁₂ x₀₂₃ x₀₁₃ x₁₂₃ x₀₃₄ x₀₁₄ x₁₃₄ x₁₂₄ x₂₃₄ x₀₂₄ : I} (b₄ : ι x₀₁₂ x₀₂₃ x₀₁₃ x₁₂₃)
    (b₂ : ι x₀₁₃ x₀₃₄ x₀₁₄ x₁₃₄) (b₀ : ι x₁₂₃ x₁₃₄ x₁₂₄ x₂₃₄) (b₃ : ι x₀₁₂ x₀₂₄ x₀₁₄ x₁₂₄)
    (b₁ : ι x₀₂₃ x₀₃₄ x₀₂₄ x₂₃₄) : k :=
  if positive then
    endScalar k (fifteenJ.network θ (B _ _ _ _ b₄) (B _ _ _ _ b₂) (B _ _ _ _ b₀)
      ((IsInvariantValue.dualVector k θ (B _ _ _ _) b₃)ᘁ)
      ((IsInvariantValue.dualVector k θ (B _ _ _ _) b₁)ᘁ))
  else
    endScalar k (fifteenJ.networkMirror θ (B _ _ _ _ b₁) (B _ _ _ _ b₃)
      ((IsInvariantValue.dualVector k θ (B _ _ _ _) b₀)ᘁ)
      ((IsInvariantValue.dualVector k θ (B _ _ _ _) b₂)ᘁ)
      ((IsInvariantValue.dualVector k θ (B _ _ _ _) b₄)ᘁ))

variable {θ : 𝟭 C ≅ 𝟭 C} {I : Type*} {S : I → C} {ι : I → I → I → I → Type*}
  {B : ∀ a b c d, Module.Basis (ι a b c d) k (S a ⊗ S b ⟶ S c ⊗ S d)}
  {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- The symbol of a four-simplex of a complex is that of its labels and indices. -/
theorem symbol_eq_simplexSymbol (l : K.OrdTriangle → I)
    (b : ∀ τ : K.OrdTetrahedron, ι (l τ.face3) (l τ.face1) (l τ.face2) (l τ.face0))
    (ξ : K.OrdFourSimplex) (positive : Prop) :
    IsInvariantValue.symbol k θ S (fun l τ => B (l τ.face3) (l τ.face1) (l τ.face2) (l τ.face0))
        l b ξ positive =
      simplexSymbol k θ S B positive (b ξ.face4) (b ξ.face2) (b ξ.face0) (b ξ.face3)
        (b ξ.face1) :=
  rfl

/-- The symbol of two equivalent signs is one. -/
theorem simplexSymbol_congr {p q : Prop} (h : p ↔ q)
    {x₀₁₂ x₀₂₃ x₀₁₃ x₁₂₃ x₀₃₄ x₀₁₄ x₁₃₄ x₁₂₄ x₂₃₄ x₀₂₄ : I} (b₄ : ι x₀₁₂ x₀₂₃ x₀₁₃ x₁₂₃)
    (b₂ : ι x₀₁₃ x₀₃₄ x₀₁₄ x₁₃₄) (b₀ : ι x₁₂₃ x₁₃₄ x₁₂₄ x₂₃₄) (b₃ : ι x₀₁₂ x₀₂₄ x₀₁₄ x₁₂₄)
    (b₁ : ι x₀₂₃ x₀₃₄ x₀₂₄ x₂₃₄) :
    simplexSymbol k θ S B p b₄ b₂ b₀ b₃ b₁ = simplexSymbol k θ S B q b₄ b₂ b₀ b₃ b₁ := by
  rw [propext h]

end LatticeConjectures
