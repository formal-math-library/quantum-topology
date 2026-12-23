/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.CrossedProduct.Existence
import Canon.Lemmas.FurtherNotions.CrossedProduct.GreenJulg
import Canon.Lemmas.FurtherNotions.CrossedProduct.SectionsStar

/-!
# Twisted `K`-groups and crossed products

The twisted equivariant `K`-group of an equivariant bundle of algebras of compact operators, for a
compact group, is the `K_0` of the crossed product of the group with the `C^*`-algebra of the
sections vanishing at infinity of the bundle.

## Main results

* `FurtherNotions.CrossedProduct.exists_isCrossedProduct_sections`: the crossed product exists.
* `FurtherNotions.CrossedProduct.IsCrossedProduct.nonempty_addEquiv_twistedK`: its `K_0`.
-/

open KTheory KTheory.CompactOperatorBundle

namespace FurtherNotions.CrossedProduct

universe u v w

variable {G : Type u} {X : Type*} {H : Type v} {P : Type w} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  [IsTopologicalGroup G] [CompactSpace G] (τ : CompactOperatorBundle G X H P)

/-- The group acts on the algebra of sections by automorphisms that respect the involution. -/
theorem sectionsAction_star (g : G) (f : τ.Sections) :
    τ.sectionsAction.toFun g (star f) = star (τ.sectionsAction.toFun g f) := rfl

/-- The value of the sections at a frame, as a representation. -/
def evalFrame (p : P) : τ.Sections →⋆ₙₐ[ℂ] (H →L[ℂ] H) where
  toFun f := f p
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

variable [MeasurableSpace G] [BorelSpace G]

/-- **The crossed product** of the group with the `C^*`-algebra of sections exists. -/
theorem exists_isCrossedProduct_sections :
    ∃ (B : Type max u v w) (_ : NonUnitalCStarAlgebra B) (j : C(G, τ.Sections) →L[ℂ] B),
      IsCrossedProduct τ.sectionsAction j :=
  exists_isCrossedProduct (sectionsAction_star τ) (evalFrame τ) fun _ h => Sections.ext h

variable {τ}

/-- **The twisted `K`-group is the `K_0` of the crossed product.** -/
theorem IsCrossedProduct.nonempty_addEquiv_twistedK {B : Type*} [NonUnitalCStarAlgebra B]
    {j : C(G, τ.Sections) →L[ℂ] B} (hj : IsCrossedProduct τ.sectionsAction j) :
    Nonempty ((trivialAction B).k0 ≃+ τ.twistedK) :=
  let ⟨φ, _⟩ := hj.exists_addEquiv (sectionsAction_star τ)
  ⟨φ.trans τ.twistedKEquiv⟩

end FurtherNotions.CrossedProduct
