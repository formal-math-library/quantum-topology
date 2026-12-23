/-
The commutative ring of the even classes.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Even

/-!
# The ring of even classes

The cohomology classes without parts of odd degree form a commutative ring, natural in the space.

## Main definitions

* `GromovWitten.evenRing X`: the ring, as a subalgebra of `H^*(X; ℂ)`.
* `GromovWitten.evenPullback f`: the pullback of even classes; `GromovWitten.evenFst` and
  `GromovWitten.evenSnd` are those along the projections of a product.
-/

open AlgebraicTopology StableMappingClass.Moduli StableMappingClass.Recon

universe u

noncomputable section

namespace GromovWitten

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

variable (X) in
/-- The ring of the even classes. -/
def evenRing : Subalgebra ℂ (ComplexCohomology X) where
  carrier := {x | IsEvenClass x}
  mul_mem' := IsEvenClass.mul
  add_mem' hx hy q hq := by rw [map_add, hx q hq, hy q hq, add_zero]
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact isEvenClass_one.smul r

/-- The ring of even classes. Its semiring is that of the subalgebra, word for word, so that the two
are equal without a comparison of their operations. -/
instance : Ring (evenRing X) :=
  { (evenRing X).toRing with toSemiring := (evenRing X).toSemiring }

/-- The even classes commute. -/
instance : CommRing (evenRing X) where
  mul_comm x y := Subtype.ext (x.2.commute y)

/-- The product of even classes is that of the classes. -/
theorem coe_mul_evenRing (x y : evenRing X) :
    ((x * y : evenRing X) : ComplexCohomology X) = x * y := rfl

/-- The power of an even class is that of the class. -/
theorem coe_pow_evenRing (x : evenRing X) (n : ℕ) :
    ((x ^ n : evenRing X) : ComplexCohomology X) = (x : ComplexCohomology X) ^ n := rfl

/-- The difference of even classes is that of the classes. -/
theorem coe_sub_evenRing (x y : evenRing X) :
    ((x - y : evenRing X) : ComplexCohomology X) = x - y := rfl

/-- A constant as an even class. -/
theorem coe_algebraMap_evenRing (c : ℂ) :
    ((algebraMap ℂ (evenRing X) c : evenRing X) : ComplexCohomology X) =
      algebraMap ℂ (ComplexCohomology X) c := rfl

/-- The sum of even classes is that of the classes. -/
theorem coe_sum_evenRing {ι : Type*} (s : Finset ι) (f : ι → evenRing X) :
    ((∑ i ∈ s, f i : evenRing X) : ComplexCohomology X) =
      ∑ i ∈ s, (f i : ComplexCohomology X) :=
  map_sum (evenRing X).val f s

/-- The pullback of even classes. -/
def evenPullback (f : C(X, Y)) : evenRing Y →ₐ[ℂ] evenRing X :=
  ((ComplexCohomology.pullback f).comp (evenRing Y).val).codRestrict _ fun x => x.2.pullback f

/-- The pullback of even classes is the pullback. -/
theorem coe_evenPullback (f : C(X, Y)) (x : evenRing Y) :
    (evenPullback f x : ComplexCohomology X) = ComplexCohomology.pullback f x := rfl

/-- The pullback of even classes along the first projection. -/
abbrev evenFst : evenRing X →ₐ[ℂ] evenRing (X × Y) :=
  evenPullback ⟨Prod.fst, continuous_fst⟩

/-- The pullback of even classes along the second projection. -/
abbrev evenSnd : evenRing Y →ₐ[ℂ] evenRing (X × Y) :=
  evenPullback ⟨Prod.snd, continuous_snd⟩

end GromovWitten
