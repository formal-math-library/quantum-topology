/-
Relabelling of the grid states and of the variables of the grid complex.
-/
import Canon.Lemmas.Grid.Diagram
import Canon.Lemmas.Grid.MonomialModel
import Canon.Lemmas.Grid.RectSum

/-!
# Relabelling the grid complex

A symmetry of the torus that carries the decorations of a grid diagram `G` to those of a grid
diagram `G'` of the same grid number, and empty rectangles to empty rectangles, induces an
isomorphism of the grid complexes: a bijection `e` of the grid states together with a permutation
`σ` of the variables.  This file has the underlying relabelling of the chains.

## Main definitions

* `Grid.Diagram.relabelChains k e σ`: the relabelling of the chains, `p · x ↦ σ(p) · e x`.

## Main results

* `Grid.Diagram.relabelChains_smul`: it is semilinear along the renaming of the variables.
* `Grid.Diagram.relabelChains_symm`: its inverse is the relabelling along the inverses.
-/

namespace Grid

open Equiv

variable {n : ℕ}

namespace Diagram

open MvPolynomial

variable (k : Type*) [CommRing k]

/-- The relabelling of the chains of the grid complex along a bijection `e` of the grid states and
a permutation `σ` of the variables: `p · x` goes to `σ(p) · e x`, where `σ` acts on a polynomial
by renaming its variables. -/
noncomputable def relabelChains (e : Perm (Fin n) ≃ Perm (Fin n)) (σ : Perm (Fin n)) :
    (Perm (Fin n) →₀ MvPolynomial (Fin n) k) ≃ₗ[k] (Perm (Fin n) →₀ MvPolynomial (Fin n) k) :=
  (Finsupp.mapRange.linearEquiv (renameEquiv k σ).toLinearEquiv).trans (Finsupp.domLCongr e)

/-- The relabelling on a multiple of a grid state. -/
theorem relabelChains_single (e : Perm (Fin n) ≃ Perm (Fin n)) (σ : Perm (Fin n))
    (x : Perm (Fin n)) (p : MvPolynomial (Fin n) k) :
    relabelChains k e σ (Finsupp.single x p) = Finsupp.single (e x) (rename σ p) := by
  simp [relabelChains]

/-- The relabelling is semilinear along the renaming of the variables. -/
theorem relabelChains_smul (e : Perm (Fin n) ≃ Perm (Fin n)) (σ : Perm (Fin n))
    (q : MvPolynomial (Fin n) k) (v : Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    relabelChains k e σ (q • v) = rename σ q • relabelChains k e σ v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [smul_add, map_add, map_add, smul_add, hv, hw]
  | single x p =>
    rw [Finsupp.smul_single, relabelChains_single, relabelChains_single, Finsupp.smul_single,
      smul_eq_mul, smul_eq_mul, map_mul]

/-- The inverse of the relabelling on a multiple of a grid state. -/
theorem relabelChains_symm_single (e : Perm (Fin n) ≃ Perm (Fin n)) (σ : Perm (Fin n))
    (x : Perm (Fin n)) (p : MvPolynomial (Fin n) k) :
    (relabelChains k e σ).symm (Finsupp.single x p) =
      Finsupp.single (e.symm x) (rename σ.symm p) := by
  rw [LinearEquiv.symm_apply_eq, relabelChains_single, Equiv.apply_symm_apply, rename_rename,
    Equiv.self_comp_symm, rename_id_apply]

variable {k}

/-- The inverse of the relabelling along `e` and `σ` is the relabelling along their inverses. -/
theorem relabelChains_symm (e : Perm (Fin n) ≃ Perm (Fin n)) (σ : Perm (Fin n)) :
    (relabelChains k e σ).symm = relabelChains k e.symm σ.symm := by
  ext v : 1
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, hv, hw]
  | single x p => rw [relabelChains_symm_single, relabelChains_single]

end Diagram

end Grid
