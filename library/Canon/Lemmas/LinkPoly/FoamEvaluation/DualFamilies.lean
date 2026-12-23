/-
Dual homogeneous families of foams for a web.
-/
import Canon.LinkPoly.FoamEvaluation.StateSpace
import Canon.LinkPoly.MOYEvaluation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Dual families

Homogeneous combinations of foams into a web and out of it whose pairings form a matrix of
non-zero determinant, in degrees that add up to the MOY evaluation of the web, determine the state
space: the determinant has degree zero, so it is a non-zero rational number.

* `GlFoam.foamSpanPart`: the combinations of foams between two webs of one degree.
* `GlFoam.HasDualFamilies`: the web has such families.
-/

namespace GlFoam

/-- The rational combinations of products of a homogeneous symmetric polynomial and a homogeneous
foam from `Γ₀` to `Γ₁` whose degree is `d`. -/
noncomputable def foamSpanPart (N : ℕ) (Γ₀ Γ₁ : PlaneWeb) (d : ℤ) :
    Submodule ℚ (FoamBetween Γ₀ Γ₁ →₀ SymPoly N ℚ) :=
  Submodule.span ℚ {x | ∃ (p : SymPoly N ℚ) (n : ℕ) (F : FoamBetween Γ₀ Γ₁),
    p.1.IsHomogeneous n ∧ F.toDecoratedFoam.IsHomogeneous ∧
      2 * (n : ℤ) + F.toDecoratedFoam.degree N = d ∧ Finsupp.single F p = x}

/-- The web has homogeneous families into it and out of it, in opposite degrees summing to its
MOY evaluation, that pair to a matrix of non-zero determinant. -/
def HasDualFamilies (N : ℕ) (Γ : PlaneWeb) : Prop :=
  ∃ (n : ℕ) (d : Fin n → ℤ) (u : Fin n → (FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℚ))
    (v : Fin n → (FoamBetween Γ PlaneWeb.empty →₀ SymPoly N ℚ)),
    (∀ a, u a ∈ foamSpanPart N PlaneWeb.empty Γ (d a)) ∧
      (∀ a, v a ∈ foamSpanPart N Γ PlaneWeb.empty (-(d a))) ∧
      (Matrix.of fun a b => foamPairing N ℚ Γ (u a) (v b)).det ≠ 0 ∧
      Γ.moyEvaluation N = ∑ a, LaurentPolynomial.T (d a)

end GlFoam
