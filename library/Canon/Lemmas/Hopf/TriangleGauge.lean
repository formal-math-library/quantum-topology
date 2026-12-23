/-
A triangle whose vertices carry the group algebra of the fourth roots of unity: the example of
the tests of link representations.
-/
import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Classical
import Canon.Lemmas.Hopf.ScalarRep
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# A triangle of group algebras

The example on which link representations are computed: the graph of a triangle, each of whose
three vertices carries the group algebra `ℂ[μ₄]` of the group of fourth roots of unity in `ℂ`, a
finite-dimensional semisimple commutative and cocommutative Hopf algebra, with the
one-dimensional representation given by the tautological character `μ₄ → ℂˣ`.

* `TriangleGauge.triangle`: the graph, with the oriented links `(j, true)` from the vertex `j`
  to the vertex `j + 1` and their reverses `(j, false)`.
* `TriangleGauge.zeta`: the root of unity `i`.
* `TriangleGauge.chi`: the representation of `ℂ[μ₄]` on `ℂ` of the tautological character.
* `TriangleGauge.zetaAt j`: the element of the tensor product of the three vertex algebras that
  is `i` at the vertex `j` and `1` at the other two.
-/

open TensorProduct

namespace TriangleGauge

/-- The triangle with the vertices `0`, `1`, `2`: the link `(j, true)` runs from `j` to `j + 1`
and `(j, false)` is its reverse. -/
def triangle : LinkGraph (Fin 3) (Fin 3 × Bool) where
  reverse i := (i.1, !i.2)
  reverse_reverse i := by simp
  reverse_ne i := by simp [Prod.ext_iff]
  target i := if i.2 then i.1 + 1 else i.1

/-- The fourth root of unity `i`. -/
noncomputable def zeta : rootsOfUnity 4 ℂ :=
  ⟨Units.mk0 Complex.I Complex.I_ne_zero, by
    rw [mem_rootsOfUnity]
    ext
    simp [Complex.I_pow_four]⟩

/-- The root of unity `zeta` is `i`. -/
@[simp]
theorem coe_zeta : ((zeta : ℂˣ) : ℂ) = Complex.I := rfl

/-- The tautological character of the group `μ₄` of fourth roots of unity in `ℂ`, as a
representation of its group algebra on `ℂ`. -/
noncomputable abbrev chi : MonoidAlgebra ℂ (rootsOfUnity 4 ℂ) →ₐ[ℂ] Module.End ℂ ℂ :=
  MonoidAlgebra.unitsCharRep (rootsOfUnity 4 ℂ).subtype

/-- The family of group elements that is `i` at the vertex `j` and `1` at the other two. -/
noncomputable def zetaFamily (j : Fin 3) : Fin 3 → rootsOfUnity 4 ℂ := Pi.mulSingle j zeta

/-- The element of the tensor product of the three vertex algebras that is the root of unity `i`
at the vertex `j` and `1` at the other two. -/
noncomputable def zetaAt (j : Fin 3) : ⨂[ℂ] _ : Fin 3, MonoidAlgebra ℂ (rootsOfUnity 4 ℂ) :=
  PiTensorProduct.tprod ℂ fun z => MonoidAlgebra.of ℂ (rootsOfUnity 4 ℂ) (zetaFamily j z)

end TriangleGauge
