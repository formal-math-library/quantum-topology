import Canon.Lemmas.Unicity.AlmostAzumaya
import Canon.Other.Proofs.Algebra.AlmostAzumaya
import Canon.RingTheory.AlmostAzumaya.PIDegree

/-!
# The PI degree as a relation and as a number

`Canon.HasPIDegree A D` says that the ring `A` is prime and of rank `D ^ 2` over its centre. The
official `Algebra.piDegree k A` is a number, a PI-degree for the finitely generated prime algebras
that are finite modules over their centre.

## Main results

* `Published2.Links.PIDegree.piDegree_eq_of_hasPIDegree`: the relation holds at most for the
  official number, for every algebra over a field.
* `Published2.Links.PIDegree.hasPIDegree_iff`: for a prime algebra that is a finite module over its
  centre it holds exactly for that number; `hasPIDegree_iff_of_isAffineAlmostAzumaya` is the case of
  the source.
-/

namespace Published2.Links.PIDegree

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {D : ℕ}

/-- The official PI-degree is the integer square root of the rank over the centre. -/
theorem piDegree_eq_sqrt (k A : Type*) [Field k] [Ring A] [Algebra k A] :
    Algebra.piDegree k A = Nat.sqrt (Cardinal.toNat (Canon.rankOverCenter A)) :=
  congrArg (fun c => Nat.sqrt (Cardinal.toNat c))
    (Ring.rankOverCenter_eq_rank_fractionRing_tensorProduct k A).symm

/-- If the relation holds for a number, that number is the official PI-degree. -/
theorem piDegree_eq_of_hasPIDegree (k : Type*) [Field k] [Algebra k A]
    (h : Canon.HasPIDegree A D) : Algebra.piDegree k A = D := by
  rw [piDegree_eq_sqrt, h.2, ← Nat.cast_pow, Cardinal.toNat_natCast, Nat.sqrt_eq']

/-- For a prime algebra over a field that is a finite module over its centre, the relation holds
exactly for the official PI-degree. -/
theorem hasPIDegree_iff (hA : IsPrimeRingB A) [Module.Finite (Subalgebra.center k A) A] :
    Canon.HasPIDegree A D ↔ Algebra.piDegree k A = D := by
  refine ⟨piDegree_eq_of_hasPIDegree k, fun h => ?_⟩
  have := hA.1
  have : Module.Finite (Subring.center A) A := ‹Module.Finite (Subalgebra.center k A) A›
  obtain ⟨N, -, hN⟩ := Unicity.exists_rankOverCenter_eq_sq hA.2
  have hN' : Canon.HasPIDegree A N :=
    ⟨{ eq_zero_or_eq_zero_of_forall_mul_eq_zero := fun {a b} => hA.2 a b },
      hN.trans (Nat.cast_pow N 2)⟩
  rwa [← h, piDegree_eq_of_hasPIDegree k hN']

/-- For an affine almost Azumaya algebra the relation holds exactly for the official PI-degree. -/
theorem hasPIDegree_iff_of_isAffineAlmostAzumaya (hA : IsAffineAlmostAzumaya k A) :
    Canon.HasPIDegree A D ↔ Algebra.piDegree k A = D :=
  have := hA.2.2
  hasPIDegree_iff hA.2.1

end Published2.Links.PIDegree
