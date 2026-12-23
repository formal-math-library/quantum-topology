import Canon.Lemmas.Manifold.TorusPeriods
import Canon.Lemmas.Manifold.TorusRealHomology
import Canon.Lemmas.SingularCohomology.One

/-!
# Winding homomorphisms of the flat torus

## Main definitions

* `Goldman.Torus.windHom i`: the winding number in the direction `i`, as a homomorphism of the
  fundamental group of the flat torus at `0` to `ℚ`.
* `Goldman.Torus.cupNumber i j c`: the cup product of two of them on a bar chain `c`.
-/

open AlgebraicTopology Manifold Manifold.FlatTorus

noncomputable section

namespace Goldman.Torus

/-- The winding number in the direction `i`. -/
def windHom (i : Fin 2) : Additive (FundamentalGroup (FlatTorus 2) 0) →+ ℚ :=
  haveI := isPathConnected_torus 2
  singularCohomologyOneEquivHom ℚ (FlatTorus 2) ℚ 0
    (Submodule.Quotient.mk (if i = 0 then windingCocycleOne ℚ else windingCocycleTwo ℚ))

/-- The value on a bar chain of the cup product of the windings in the directions `i` and `j`. -/
def cupNumber (i j : Fin 2)
    (c : (FundamentalGroup (FlatTorus 2) 0)ᵐᵒᵖ × (FundamentalGroup (FlatTorus 2) 0)ᵐᵒᵖ →₀ ℤ) :
    ℚ :=
  Finsupp.linearCombination ℤ
    (fun ab => windHom i (Additive.ofMul ab.1.unop) * windHom j (Additive.ofMul ab.2.unop)) c

end Goldman.Torus

end
