/-
Khovanov's homology of webs.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovRegroup
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Khovanov's homology of webs

The group `F(Γ)` of a web is spanned by the foams from the empty web to `Γ`, and a combination of
them vanishes when its composite with every foam from `Γ` to the empty web evaluates to zero.

## Main definitions

* `KhovanovFoam.Space`: the group `F(Γ)`, with its grading `KhovanovFoam.Space.part`.
* `KhovanovFoam.Space.map`: the map `F(U)` of a foam.
-/

namespace KhovanovFoam

open GlFoam GlFoam.Triangulation LinkPoly.FoamEvaluation

/-- The pairing of combinations of foams into `Γ` and out of `Γ`: two foams pair to the evaluation
of their composite. -/
noncomputable def pairing (Γ : Web) :
    (Foam Web.empty Γ →₀ ℤ) →ₗ[ℤ] (Foam Γ Web.empty →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun U => Finsupp.linearCombination ℤ fun V =>
    value (U.stack V).vertex (U.stack V).dots

/-- The group `F(Γ)` of a web: combinations of foams from the empty web to `Γ`, divided by those
whose composites with every foam from `Γ` to the empty web evaluate to zero. -/
abbrev Space (Γ : Web) : Type :=
  (Foam Web.empty Γ →₀ ℤ) ⧸ LinearMap.ker (pairing Γ)

/-- The Euler characteristic of a web: points less segments. -/
noncomputable def Web.eulerChar (Γ : Web) : ℤ :=
  ((Finset.univ.image Γ.tail ∪ Finset.univ.image Γ.head).card : ℤ) - Γ.numEdges

/-- The degree `χ(∂U) - 2 χ(U)` of a foam, where `χ(U)` is taken with the dots punctured out. -/
noncomputable def Foam.degree {Γ₀ Γ₁ : Web} (U : Foam Γ₀ Γ₁) : ℤ :=
  Γ₀.eulerChar + Γ₁.eulerChar - 2 * (GlFoam.eulerChar U.vertex Finset.univ - ∑ t, (U.dots t : ℤ))

namespace Space

/-- The class of a foam. -/
noncomputable def foamClass {Γ : Web} (U : Foam Web.empty Γ) : Space Γ :=
  Submodule.Quotient.mk (Finsupp.single U 1)

/-- The part of degree `j` of `F(Γ)`, spanned by the foams of degree `j`. -/
noncomputable def part (Γ : Web) (j : ℤ) : Submodule ℤ (Space Γ) :=
  Submodule.span ℤ {x | ∃ U : Foam Web.empty Γ, U.degree = j ∧ foamClass U = x}

end Space

theorem pairing_single {Γ : Web} (U : Foam Web.empty Γ) (V : Foam Γ Web.empty) :
    pairing Γ (Finsupp.single U 1) (Finsupp.single V 1) =
      value (U.stack V).vertex (U.stack V).dots := by
  simp [pairing]

/-- A foam from `Γ` to `Γ'` may be composed with either side of the pairing. -/
theorem pairing_stack {Γ Γ' : Web} (W : Foam Γ Γ') :
    (pairing Γ').comp (Finsupp.lmapDomain ℤ ℤ fun U => U.stack W) =
      (pairing Γ).compl₂ (Finsupp.lmapDomain ℤ ℤ fun V => W.stack V) := by
  ext U V
  simpa [pairing_single] using U.value_stack_assoc W V

/-- Composing with a foam keeps the kernels of the pairings. -/
theorem ker_pairing_le {Γ Γ' : Web} (W : Foam Γ Γ') : LinearMap.ker (pairing Γ) ≤
    (LinearMap.ker (pairing Γ')).comap (Finsupp.lmapDomain ℤ ℤ fun U => U.stack W) := by
  intro x hx
  refine (LinearMap.congr_fun (pairing_stack W) x).trans (LinearMap.ext fun y => ?_)
  rw [LinearMap.compl₂_apply, LinearMap.mem_ker.1 hx, LinearMap.zero_apply, LinearMap.zero_apply]

/-- The map `F(W)` of a foam from `Γ` to `Γ'`, which sends the class of a foam `U` to that of the
composite of `U` and `W`. -/
noncomputable def Space.map {Γ Γ' : Web} (W : Foam Γ Γ') : Space Γ →ₗ[ℤ] Space Γ' :=
  Submodule.mapQ _ _ _ (ker_pairing_le W)

end KhovanovFoam
