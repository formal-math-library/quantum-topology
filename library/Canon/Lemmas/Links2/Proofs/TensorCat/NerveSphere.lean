/-
Spheres in the nerve of a closed class of bimodule categories.
-/
import Canon.Lemmas.TensorCat.Picard.Nerve.SphereValues
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex.MulStruct

/-!
# Spheres in the nerve of a closed class of bimodule categories

The proofs call a simplex of the nerve a sphere at a vertex `v` when all its faces are degenerate at
`v`.  These are Mathlib's pointed simplices, the maps from the standard simplex that are constant
with the value `v` on the boundary.

## Main results

* `Published2.Links.NerveSphere.isSphere_iff`
-/

open CategoryTheory Simplicial TensorCat

universe w t

namespace Published2.Links.NerveSphere

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}
  {S : BimodClass.{w, w, w + 1, t} k C}

/-- **The spheres.**  A simplex of the nerve is a sphere at the vertex `v` for the proofs if and
only if it is the simplex of a pointed simplex of Mathlib at `v`. -/
theorem isSphere_iff {n : ℕ} (x : S.sSet _⦋n + 1⦌) (v : S.sSet _⦋0⦌) :
    BimodClass.Simplex.IsSphere x v ↔
      ∃ f : S.sSet.PtSimplex (n + 1) v, SSet.yonedaEquiv f.map = x := by
  have hc : ∀ m, SSet.yonedaEquiv (SSet.const v : Δ[m] ⟶ S.sSet) = BimodClass.Simplex.const v _ :=
    fun m => rfl
  constructor
  · intro h
    refine ⟨⟨SSet.yonedaEquiv.symm x, SSet.boundary.hom_ext fun i => ?_⟩,
      Equiv.apply_symm_apply _ _⟩
    refine SSet.yonedaEquiv.injective ?_
    exact (SSet.stdSimplex.yonedaEquiv_δ_comp (SSet.yonedaEquiv.symm x) i).trans
      ((congrArg (S.sSet.δ i) (Equiv.apply_symm_apply _ _)).trans ((h i).trans (hc n).symm))
  · rintro ⟨f, rfl⟩ i
    exact (SSet.stdSimplex.yonedaEquiv_δ_comp f.map i).symm.trans
      ((congrArg SSet.yonedaEquiv (f.δ_map i)).trans (hc n))

end Published2.Links.NerveSphere
