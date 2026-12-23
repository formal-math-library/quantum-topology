import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.Coalgebra.MonoidAlgebra
import Mathlib.Tactic.FinCases

/-!
# The incidence coalgebra of two comparable points

The intervals `[0, 0]`, `[0, 1]` and `[1, 1]` of the ordered set `{0 < 1}` are a basis of a
coalgebra: the comultiplication of an interval is the sum over the ways to cut it at one of its
points, and the counit is `1` on the intervals with one point. This coalgebra is not cocommutative.
-/

open TensorProduct

noncomputable section

namespace Published3

/-- The incidence coalgebra of `{0 < 1}`, with the intervals `[0, 0]`, `[0, 1]` and `[1, 1]`
numbered `0`, `1` and `2`. -/
def IntervalCoalgebra (R : Type*) [CommSemiring R] : Type _ :=
  Fin 3 →₀ R

namespace IntervalCoalgebra

variable {R : Type*} [CommSemiring R]

instance : AddCommMonoid (IntervalCoalgebra R) := inferInstanceAs (AddCommMonoid (Fin 3 →₀ R))

instance : Module R (IntervalCoalgebra R) := inferInstanceAs (Module R (Fin 3 →₀ R))

/-- The basis vector of an interval. -/
def interval (i : Fin 3) : IntervalCoalgebra R :=
  Finsupp.single i 1

/-- The linear map with given values on the intervals. -/
def lift {M : Type*} [AddCommMonoid M] [Module R M] (v : Fin 3 → M) : IntervalCoalgebra R →ₗ[R] M :=
  Finsupp.linearCombination R v

@[simp]
theorem lift_interval {M : Type*} [AddCommMonoid M] [Module R M] (v : Fin 3 → M) (i : Fin 3) :
    lift v (interval i : IntervalCoalgebra R) = v i :=
  (Finsupp.linearCombination_single R 1 i).trans (one_smul R (v i))

theorem hom_ext {M : Type*} [AddCommMonoid M] [Module R M] {f g : IntervalCoalgebra R →ₗ[R] M}
    (h : ∀ i, f (interval i) = g (interval i)) : f = g :=
  Finsupp.lhom_ext' fun i => LinearMap.ext_ring (h i)

instance : Coalgebra R (IntervalCoalgebra R) where
  comul := lift ![interval 0 ⊗ₜ interval 0, interval 0 ⊗ₜ interval 1 + interval 1 ⊗ₜ interval 2,
    interval 2 ⊗ₜ interval 2]
  counit := lift ![1, 0, 1]
  coassoc := hom_ext fun i => by
    fin_cases i <;> simp [tmul_add, add_tmul, add_assoc]
  rTensor_counit_comp_comul := hom_ext fun i => by
    fin_cases i <;> simp
  lTensor_counit_comp_comul := hom_ext fun i => by
    fin_cases i <;> simp

theorem comul_interval (i : Fin 3) : Coalgebra.comul (R := R) (interval i : IntervalCoalgebra R) =
    ![interval 0 ⊗ₜ interval 0, interval 0 ⊗ₜ interval 1 + interval 1 ⊗ₜ interval 2,
      interval 2 ⊗ₜ interval 2] i :=
  lift_interval _ i

theorem counit_interval (i : Fin 3) :
    Coalgebra.counit (R := R) (interval i : IntervalCoalgebra R) = ![1, 0, 1] i :=
  lift_interval _ i

/-- The map of coalgebras to the group algebra of `{1, -1}` that sends `[0, 0]` to `1`, `[1, 1]` to
`-1` and `[0, 1]` to `0`. -/
def ends : IntervalCoalgebra R →ₗc[R] MonoidAlgebra R ℤˣ where
  toLinearMap := lift ![MonoidAlgebra.single 1 1, 0, MonoidAlgebra.single (-1) 1]
  counit_comp := hom_ext fun i => by
    fin_cases i <;> simp [counit_interval]
  map_comp_comul := hom_ext fun i => by
    fin_cases i <;> simp [comul_interval]

theorem ends_interval (i : Fin 3) : ends (interval i : IntervalCoalgebra R) =
    ![MonoidAlgebra.single 1 1, 0, MonoidAlgebra.single (-1) 1] i :=
  lift_interval _ i

end IntervalCoalgebra

end Published3
