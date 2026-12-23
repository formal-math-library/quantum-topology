/-
The module structure of marked points on Khovanov homology is determined by the points.
-/
import Canon.Khovanov.BasepointAction

/-!
# The module structure of marked points

Points on a link diagram make its Khovanov homology a module over `R[X_i] / (X_i²)`.  This is the
only module structure in which the constants act as before and in which `X_i` acts on the class of
a cycle by multiplication by `x` at the `i`-th point.

## Main results

* `KhovanovB.eq_basepointModule_iff`: the module structure is the only one with these actions.
-/

open Diagram MvPolynomial

namespace KhovanovB

universe u

variable (R : Type u) [CommRing R] (D : PD) {ι : Type*}

/-- **The module structure of marked points.**  A structure of module over `R[X_i] / (X_i²)` on
the Khovanov homology of a diagram is that of the points `p` exactly when the constants act by the
multiplication with elements of `R` and each `X i` takes the class of a cycle `z` to that of the
product of `z` with `x` at the point `p i`. -/
theorem eq_basepointModule_iff (p : ι → D.Edge)
    (M : Module (BasepointAlgebra R ι) (TotalHomology R D)) :
    M = basepointModule R D p ↔
      (∀ (r : R) (z : TotalHomology R D),
        M.smul (algebraMap R (BasepointAlgebra R ι) r) z = r • z) ∧
        ∀ (i : ι) (z : LinearMap.ker (differential R D)),
          M.smul (Ideal.Quotient.mk _ (X i)) (TotalHomology.mk R D z) = TotalHomology.mk R D
            ⟨basepointMap R D (p i) z, basepointMap_mem_ker R D (p i) z.2⟩ := by
  have hC : ∀ (r : R) (z : TotalHomology R D),
      (basepointModule R D p).smul (algebraMap R (BasepointAlgebra R ι) r) z = r • z := by
    intro r z
    change basepointHom R D p (algebraMap R _ r) z = r • z
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
  have hX : ∀ (i : ι) (z : LinearMap.ker (differential R D)),
      (basepointModule R D p).smul (Ideal.Quotient.mk _ (X i)) (TotalHomology.mk R D z) =
        TotalHomology.mk R D ⟨basepointMap R D (p i) z, basepointMap_mem_ker R D (p i) z.2⟩ :=
    fun i z => (congrArg (fun f : Module.End R (TotalHomology R D) => f (TotalHomology.mk R D z))
      (basepointHom_X R D p i)).trans (basepointAction_mk R D (p i) z)
  refine ⟨fun h => h ▸ ⟨hC, hX⟩, fun ⟨hC', hX'⟩ => Module.ext' _ _ fun a z => ?_⟩
  have h : @Module.toAddMonoidEnd (BasepointAlgebra R ι) (TotalHomology R D) _ _ M =
      @Module.toAddMonoidEnd _ _ _ _ (basepointModule R D p) := by
    refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_)
    · exact AddMonoidHom.ext fun z => (hC' r z).trans (hC r z).symm
    · refine AddMonoidHom.ext fun z => ?_
      obtain ⟨z, rfl⟩ := TotalHomology.mk_surjective R D z
      exact (hX' i z).trans (hX i z).symm
  exact congrArg (fun f => f a z) h

end KhovanovB
