/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.CentralCocharacter
import Canon.Lemmas.LanglandsSatake.Semisimple.WeightFunctorExact

/-!
# Two weights of non-central intersection cohomology

The weight `F_l(IC_m)` is non-zero whenever `t^l` lies in the orbit of `t^m`, and unless `m` is
orthogonal to the roots that orbit contains a second translation. So `IC_m` has two weights,
without semisimplicity.

## Main results

* `LanglandsSatake.exists_ne_finrank_weightFunctor_pos`: two weights, unless central.
-/

noncomputable section

universe u

open AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement

namespace LanglandsSatake

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ} {m : X →+ ℤ}

variable {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}

include hG in
/-- **A second weight occurs**, unless `m` pairs to zero with the roots. -/
theorem exists_ne_finrank_weightFunctor_pos (hm : P.IsDominant m)
    (hA : ρ.IsIntersectionCohomology P N m A) (hne : ∃ α ∈ P.positiveRoots, m α ≠ 0) :
    ∃ l : X →+ ℤ, l ≠ m ∧ P.grassmannianPoint l ∈ P.arcOrbit m ∧
      0 < Module.finrank k ((ρ.weightFunctor P N l).obj A) :=
  (exists_ne_grassmannianPoint_mem_arcOrbit hG P hm hne).imp fun l h =>
    ⟨h.1, h.2, (finrank_weightFunctor_intersectionCohomology hG P ρ N l hm hA h.2).2⟩

end LanglandsSatake
