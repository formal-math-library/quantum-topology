import Canon.Lemmas.Hecke.MeridianTrace

/-!
# The maps of the tower of Hecke algebras

The maps from the Hecke algebra of `m + 1` strands to that of `m + k + 1` strands which adjoin one
strand after the other (`HeckeAlgebraB.Induced.upIter`) are the official tower maps.
-/

namespace Published3.Links.HeckeTower

/-- Adjoining `k` strands one after the other is the official map of the tower of Hecke
algebras. -/
theorem upIter_agreement {R : Type*} [CommRing R] (a : R) (b : Rˣ) (m k : ℕ) :
    (HeckeAlgebraB.Induced.upIter m k :
        HeckeAlgebraB R a (b : R) (m + 1) →ₐ[R] HeckeAlgebraB R a (b : R) (m + k + 1)) =
      HeckeAlgebraB.incl a (b : R) (by omega) :=
  AlgHom.ext fun x => HeckeAlgebraB.Induced.upIter_eq_incl m k x

end Published3.Links.HeckeTower
