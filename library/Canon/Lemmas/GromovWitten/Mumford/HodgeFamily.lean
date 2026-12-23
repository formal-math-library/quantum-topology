/-
The laws of the Chern classes of the Hodge bundle over the Deligne–Mumford spaces.
-/
import Canon.Lemmas.GromovWitten.Mumford.EvenRing
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Labelled

/-!
# The laws of the Hodge classes

The Hodge bundle `E` over `M̄_{g,n}` has rank `g` and is pulled back when a point is forgotten.  At
a separating node it is the sum of the Hodge bundles of the two curves, at a non-separating node it
is an extension of a trivial line bundle by the Hodge bundle of the curve without the node.  These
are the laws for its Chern classes `λ_j`.

## Main definitions

* `GromovWitten.IsHodgeFamily M lam`: the classes `lam g n j` have these laws.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli StableMappingClass.Recon
open Finset

noncomputable section

namespace GromovWitten

/-- The even classes `lam g n j` on the moduli spaces have the **laws of the Chern classes** `λ_j`
of the Hodge bundle. -/
structure IsHodgeFamily (M : ModuliIntersectionData.{1})
    (lam : ∀ g n, ℕ → evenRing (M.space g n)) : Prop where
  /-- The class `λ_0` is one. -/
  zero : ∀ g n, 2 < 2 * g + n → lam g n 0 = 1
  /-- The class `λ_j` has degree `2j`. -/
  isPureDegree : ∀ g n, 2 < 2 * g + n → ∀ j,
    IsPureDegree (2 * j) (lam g n j : ComplexCohomology (M.space g n))
  /-- The rank is the genus. -/
  eq_zero : ∀ g n, 2 < 2 * g + n → ∀ j, g < j → lam g n j = 0
  /-- The labels do not matter. -/
  relabel : ∀ g n, 2 < 2 * g + n → ∀ (σ : Equiv.Perm (Fin n)) j,
    evenPullback (M.relabel (g := g) σ).hom (lam g n j) = lam g n j
  /-- Forgetting a point. -/
  forget : ∀ g n (h : 2 < 2 * g + n) j, evenPullback (M.forget h) (lam g n j) = lam g (n + 1) j
  /-- A separating node. -/
  glueSep : ∀ g n g₁ n₁ g₂ n₂ (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n),
    2 < 2 * g₁ + (n₁ + 1) → 2 < 2 * g₂ + (n₂ + 1) → ∀ j,
      evenPullback (M.glueSep h h').hom (lam g n j) =
        ∑ a ∈ antidiagonal j, evenFst (lam g₁ (n₁ + 1) a.1) * evenSnd (lam g₂ (n₂ + 1) a.2)
  /-- A non-separating node. -/
  glueNonsep : ∀ g n g' (h : g' + 1 = g), 2 < 2 * g' + (n + 2) → ∀ j,
    evenPullback (M.glueNonsep (n := n) h).hom (lam g n j) = lam g' (n + 2) j

variable {M : ModuliIntersectionData.{1}} {lam : ∀ g n, ℕ → evenRing (M.space g n)}

/-- A separating node with any labels. -/
theorem IsHodgeFamily.labelGlue (H : IsHodgeFamily M lam) {g n g₁ n₁ g₂ n₂ : ℕ} (hg : g₁ + g₂ = g)
    (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    (j : ℕ) :
    evenPullback (StableMappingClass.Recon.labelGlue M hg e) (lam g n j) =
      ∑ a ∈ antidiagonal j, evenFst (lam g₁ (n₁ + 1) a.1) * evenSnd (lam g₂ (n₂ + 1) a.2) := by
  rw [← H.glueSep g n g₁ n₁ g₂ n₂ hg (card_labels e) h₁ h₂ j]
  conv_rhs => rw [← H.relabel g n (by have := card_labels e; omega) (labelPerm e) j]
  exact Subtype.ext (singularCohomologyRingMap_map ..).symm

end GromovWitten
