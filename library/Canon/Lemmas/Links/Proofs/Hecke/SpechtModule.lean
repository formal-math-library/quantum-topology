import Canon.Lemmas.Hecke.Seminormal.Specht
import Canon.Lemmas.Links.Hecke.SeminormalRepresentation

/-!
# The Specht modules of the Hecke algebra in two versions

At a generic parameter the Specht module `HeckeAlgebraB.Seminormal.Specht` of a Young diagram `μ` is
the space of the representation `Published.Hecke.seminormalRepresentation` of `μ`, for the Hecke
algebra with the quadratic relation `(T - q) (T + 1) = 0`. The isomorphism takes every standard
tableau to itself.

## Main results

* `Published.Links.SpechtModule.smul_equiv`: the isomorphism commutes with the Hecke algebra.
* `Published.Links.SpechtModule.equiv_single`: the isomorphism respects the bases.
-/

noncomputable section

open HeckeAlgebraB.Seminormal Published.Young

namespace Published.Links.SpechtModule

variable {k : Type*} [Field k] {q : k} {m : ℕ} (hq : HeckeAlgebraB.Seminormal.IsGeneric q)
  (μ : YD m)

/-- The isomorphism of the space of the seminormal representation with the Specht module. -/
def equiv : (StandardTableau μ.1.cells m →₀ k) ≃ₗ[k] Specht hq μ :=
  SeminormalRepresentation.tableauEquiv (ordConnected_cells μ.1)

/-- **Specht modules.** The Specht module `HeckeAlgebraB.Seminormal.Specht` of a Young diagram is
the module that belongs to the representation `Published.Hecke.seminormalRepresentation` of this
diagram for `s = 1`. -/
theorem smul_equiv (x : HeckeAlgebraB k (q - 1) q m) (v : StandardTableau μ.1.cells m →₀ k) :
    x • equiv hq μ v = equiv hq μ (Hecke.seminormalRepresentation (s := 1)
      ((SeminormalQInt.isGeneric_iff q).1 hq) (by simp) (by simp) μ.1.cells
        (ordConnected_cells μ.1) m x v) :=
  SeminormalRepresentation.rep_tableauEquiv hq (ordConnected_cells μ.1) x v

/-- The isomorphism takes the basis vector of a standard tableau in the space of
`Published.Hecke.seminormalRepresentation` to the vector of the same tableau in the basis
`HeckeAlgebraB.Seminormal.Specht.basis`. -/
theorem equiv_single (t : StandardTableau μ.1.cells m) :
    equiv hq μ (Finsupp.single t 1) =
      Specht.basis hq μ (StandardTableau.stdEquiv (ordConnected_cells μ.1) t) :=
  Finsupp.domLCongr_single _ _ _

end Published.Links.SpechtModule
