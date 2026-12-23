import Canon.ClassicalLanglands.GrassmannianOrbit
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Stability
import Canon.Lemmas.ClassicalLanglands.Convolution.Reduced.Dense
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Points

/-!
# The twisted product of two Schubert varieties

For cocharacters `l` and `m` the twisted product `Gr^{≤l} ×̃ Gr^{≤m}` is closed in `Gr ×̃ Gr`: it is
the closure of the twisted product of the orbits.
-/

universe u

open AlgebraicGeometry

namespace FurtherNotions.LoopTests

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X) (l m : X →+ ℤ)

/-- A Schubert variety is stable under arcs. -/
theorem loopSMul_mem_pointsClosure_arcOrbit (R : CommAlgCat.{u} k) (a : ArcGroup k H R)
    (y : (loopQuotient k H).obj R)
    (hy : y ∈ (pointsClosure (loopQuotient k H) (P.arcOrbit l)).obj R) :
    loopSMul (ArcGroup.toLoopGroup k H R a) y ∈
      (pointsClosure (loopQuotient k H) (P.arcOrbit l)).obj R := by
  refine loopSMul_toLoopGroup_mem_pointsClosure (fun a y hy => ?_) R a y hy
  obtain ⟨g, rfl⟩ := hy
  refine ⟨a * g, ?_⟩
  dsimp only
  rw [loopSMul_point, map_mul, mul_assoc]

/-- **The twisted product of two Schubert varieties is closed.** -/
theorem isClosedSubfunctor_twistedSubfunctor_arcOrbit :
    IsClosedSubfunctor (twistedSubfunctor (pointsClosure (loopQuotient k H) (P.arcOrbit l))
      (pointsClosure (loopQuotient k H) (P.arcOrbit m))) :=
  isClosedSubfunctor_twistedSubfunctor (isClosedSubfunctor_pointsClosure _)
    (isClosedSubfunctor_pointsClosure _) (loopSMul_mem_pointsClosure_arcOrbit P m)

/-- **The twisted product of two Schubert varieties** is the closure of that of the orbits. -/
theorem twistedSubfunctor_arcOrbit_eq :
    twistedSubfunctor (pointsClosure (loopQuotient k H) (P.arcOrbit l))
        (pointsClosure (loopQuotient k H) (P.arcOrbit m)) =
      pointsClosure (twistedSquare k H) (twistedPoints k H (P.arcOrbit l) (P.arcOrbit m)) := by
  rw [P.twistedPoints_arcOrbit]
  exact twistedSubfunctor_pointsClosure_eq loopQuotientPoint_ground_surjective
    (loopSMul_mem_pointsClosure_arcOrbit P m)

end FurtherNotions.LoopTests
