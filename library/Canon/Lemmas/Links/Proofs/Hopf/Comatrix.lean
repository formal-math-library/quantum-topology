/-
Comatrices over Hopf algebras: two definitions agree.
-/
import Canon.Lemmas.Hopf.Comatrix
import Canon.Published.Hopf.Comatrix

/-!
# Comatrices over Hopf algebras

`Hopf.IsComatrix` and `Hopf.regularComatrix` are comatrices over a Hopf algebra and the comatrix of
its regular comodule in a basis.  `Published.Hopf.IsComatrix` is the notion for all coalgebras, and
`Published.Hopf.coefficientMatrix` is the comatrix of any right comodule in a basis.

## Main results

* `Published.Links.Comatrix.isComatrix_iff`: over a Hopf algebra the two notions of comatrix agree.
* `Published.Links.Comatrix.regularComatrix_eq`: the comatrix of the regular comodule is the matrix
  of coefficients of the Hopf algebra as a right comodule over itself.
-/

namespace Published.Links.Comatrix

variable {k H ι : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Fintype ι] [DecidableEq ι]

/-- `Hopf.IsComatrix` agrees with `Published.Hopf.IsComatrix` for every square matrix with entries
in a Hopf algebra. -/
theorem isComatrix_iff (X : Matrix ι ι H) :
    _root_.Hopf.IsComatrix k X ↔ Published.Hopf.IsComatrix k X := by
  refine ⟨fun h => ⟨h.comul_eq, ?_⟩, fun h => ⟨h.comul_apply, fun i j => ?_⟩⟩
  · ext i j
    rw [Matrix.map_apply, h.counit_eq, Matrix.one_apply]
  · rw [← Matrix.one_apply, ← h.map_counit, Matrix.map_apply]

omit [Fintype ι] [DecidableEq ι] in
/-- `Hopf.regularComatrix` is the matrix of coefficients `Published.Hopf.coefficientMatrix` of the
Hopf algebra as a right comodule over itself, in every basis. -/
theorem regularComatrix_eq (b : Module.Basis ι k H) :
    _root_.Hopf.regularComatrix b = Published.Hopf.coefficientMatrix (RightComodule.self k H) b :=
  rfl

end Published.Links.Comatrix
