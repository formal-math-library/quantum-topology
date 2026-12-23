/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPullback.BundleMap
import Canon.KTheory.TwistingPower.Exterior
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Graded twistings

In general a twisting of complex `K`-theory is a bundle of algebras graded by `ℤ/2`.  The classes of
these twistings of a space `X` lie in `H⁰(X; ℤ/2) × H¹(X; ℤ/2) × H³(X; ℤ)`: the degree, the double
cover given by the signs of the operators that define the grading, and the class of the bundle of
algebras without its grading (Freed, Hopkins and Teleman, *Consistent orientation of moduli spaces*,
pp. 8-9).

## Main definitions

* `KTheory.CompactOperatorBundle.Grading`: gradings of a bundle of algebras of compact operators.
* `KTheory.CompactOperatorBundle.Grading.IsMoritaEquivalent`: graded Morita equivalence.
* `KTheory.GradedTwisting`: graded twistings.
-/

noncomputable section

namespace KTheory

namespace CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P]

/-- A **grading** of an equivariant bundle of algebras of compact operators: an automorphism `map` of
the bundle that has order two.  The even elements of the algebras are those that it fixes, and the
odd elements are those that it takes to their negatives. -/
structure Grading (τ : CompactOperatorBundle G X H P) where
  /-- The automorphism. -/
  map : P → P
  /-- It is an automorphism of the bundle. -/
  isBundleMap : IsBundleMap τ τ id map
  /-- It has order two. -/
  map_map : ∀ p, map (map p) = p

namespace Grading

variable {τ : CompactOperatorBundle G X H P} (α β : τ.Grading)

/-- The grading of the algebra of sections. -/
def onSections : τ.sectionAlgebra →ₙₐ[ℂ] τ.sectionAlgebra where
  toFun a := ⟨fun p => a.1 (α.map p), by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := a.2
    exact ⟨h₁.comp α.isBundleMap.continuous_map, fun _ => h₂ _,
      fun p u => (congrArg a.1 (α.isBundleMap.map_act p u)).trans (h₃ _ u),
      fun ε hε => (h₄ ε hε).imp fun K hK => ⟨hK.1, fun p hp => hK.2 _ fun h =>
        hp (Set.mem_of_eq_of_mem (α.isBundleMap.proj_map p).symm h)⟩⟩⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

variable (τ) in
/-- The grading in which all elements are even. -/
def even : τ.Grading where
  map p := p
  isBundleMap := ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  map_map _ := rfl

/-- Two gradings `α` and `β` of a bundle of algebras are **Morita equivalent** if the bundle, as a
bimodule over itself, has a grading `γ` with `γ (a m b) = α(a) γ(m) β(b)` that commutes with the
group.  Then the bundle is a graded bimodule, by which the two graded bundles of algebras are Morita
equivalent. -/
def IsMoritaEquivalent : Prop :=
  ∃ γ : τ.sectionAlgebra →ₗ[ℂ] τ.sectionAlgebra, (∀ m, γ (γ m) = m) ∧
    (∀ a m b, γ (a * m * b) = α.onSections a * γ m * β.onSections b) ∧
    ∀ (g : G) m, γ (τ.translate g m) = τ.translate g (γ m)

end Grading

end CompactOperatorBundle

/-- A **graded twisting** of the `G`-equivariant `K`-theory of a space `X`: an equivariant bundle
over `X` of graded algebras of compact operators, with a degree that is locally constant.  Where the
degree is `n`, it is the twisting of the graded algebras `K(H) ⊗ Cl n`, for `Cl n` the complex
Clifford algebra with `n` generators; it shifts the degrees of the `K`-groups by `n`. -/
structure GradedTwisting (G X : Type) [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] extends Twisting G X where
  /-- The grading of the bundle. -/
  grading : toTwisting.bundle.Grading
  /-- The degree. -/
  degree : X → ZMod 2
  /-- It is locally constant. -/
  isLocallyConstant_degree : IsLocallyConstant degree
  /-- It is invariant under the group. -/
  degree_smul : ∀ (g : G) x, degree (g • x) = degree x

end KTheory

end
