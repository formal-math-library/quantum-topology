/-
The monoid of knots and the algebra of knots.
-/
import Canon.Lemmas.Knot.KnotTypeSum
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.GroupTheory.Congruence.Hom

/-!
# The monoid of knots and the algebra of knots

The monoid `KnotMonoid` is presented by the knot types as generators and the relations of the
connected sum.  Since connected sums of knot types exist, are unique, and obey the laws of a
commutative monoid, the presentation gives nothing more than the set of knot types with the
connected sum: every element of `KnotMonoid` is the class of exactly one knot type, and the
product of two classes is the class of the connected sum.  Accordingly the knot types form a
basis of the algebra of knots over `ℤ`, in which the product of two knot types is their
connected sum.

## Main definitions

* `KnotType.sum`: the connected sum of two knot types, as an operation.
* `KnotMonoid.toKnotType`: the knot type that an element of the monoid of knots is the class of.

## Main statements

* `KnotMonoid.of_bijective`: knot types correspond bijectively to the elements of the monoid of
  knots.
* `KnotMonoid.of_mul_of_eq_iff`: the product in the monoid of knots is the connected sum.
* `KnotMonoid.mul_comm`: the monoid of knots is commutative.
* `KnotAlgebra.of_mul_of_eq_iff`, `KnotAlgebra.of_unknot`: the product of the algebra of knots on
  knot types.
* `KnotAlgebra.linearIndependent_of`, `KnotAlgebra.span_range_of`: the knot types are a basis of
  the algebra of knots.
-/

namespace KnotType

variable {K₁ K₂ K : KnotType}

/-- The connected sum `K₁ # K₂` of two knot types, as an operation: the knot type that is a
connected sum of `K₁` and `K₂`. -/
noncomputable def sum (K₁ K₂ : KnotType) : KnotType :=
  Classical.choose (exists_isConnectedSum K₁ K₂)

/-- The operation `KnotType.sum` gives a connected sum. -/
theorem isConnectedSum_sum (K₁ K₂ : KnotType) : IsConnectedSum K₁ K₂ (sum K₁ K₂) :=
  Classical.choose_spec (exists_isConnectedSum K₁ K₂)

/-- A knot type is a connected sum of `K₁` and `K₂` exactly when it is `KnotType.sum K₁ K₂`. -/
theorem isConnectedSum_iff_sum_eq : IsConnectedSum K₁ K₂ K ↔ sum K₁ K₂ = K :=
  ⟨fun h => (isConnectedSum_sum K₁ K₂).unique h, fun h => h ▸ isConnectedSum_sum K₁ K₂⟩

/-- The connected sum of knot types is commutative. -/
theorem sum_comm (K₁ K₂ : KnotType) : sum K₁ K₂ = sum K₂ K₁ :=
  isConnectedSum_iff_sum_eq.1 (isConnectedSum_sum K₂ K₁).comm

/-- The trivial knot type is a right unit of the connected sum. -/
theorem sum_unknot (K : KnotType) : sum K unknot = K :=
  isConnectedSum_iff_sum_eq.1 (isConnectedSum_unknot_right K)

/-- The trivial knot type is a left unit of the connected sum. -/
theorem unknot_sum (K : KnotType) : sum unknot K = K := by
  rw [sum_comm, sum_unknot]

/-- The connected sum of knot types is associative. -/
theorem sum_assoc (K₁ K₂ K₃ : KnotType) : sum (sum K₁ K₂) K₃ = sum K₁ (sum K₂ K₃) := by
  obtain ⟨B, hB, h⟩ := (isConnectedSum_sum K₁ K₂).assoc (isConnectedSum_sum (sum K₁ K₂) K₃)
  rw [isConnectedSum_iff_sum_eq.1 hB]
  exact (isConnectedSum_iff_sum_eq.1 h).symm

/-- The knot types form a commutative monoid under the connected sum, with the trivial knot type
as unit. -/
@[instance_reducible]
noncomputable def sumCommMonoid : CommMonoid KnotType where
  mul := sum
  one := unknot
  mul_assoc := sum_assoc
  one_mul := unknot_sum
  mul_one := sum_unknot
  mul_comm := sum_comm

end KnotType

namespace KnotMonoid

variable {K₁ K₂ K : KnotType}

/-- In the monoid of knots the product of the classes of two knot types is the class of their
connected sum. -/
theorem of_mul_of (h : KnotType.IsConnectedSum K₁ K₂ K) :
    ((FreeMonoid.of K₁ : FreeMonoid KnotType) : KnotMonoid) *
      ((FreeMonoid.of K₂ : FreeMonoid KnotType) : KnotMonoid) =
      ((FreeMonoid.of K : FreeMonoid KnotType) : KnotMonoid) := by
  rw [← Con.coe_mul]
  exact (Con.eq _).2 (ConGen.Rel.of _ _ (Or.inl ⟨K₁, K₂, K, h, rfl, rfl⟩))

/-- In the monoid of knots the class of the trivial knot type is the unit. -/
theorem of_unknot : ((FreeMonoid.of KnotType.unknot : FreeMonoid KnotType) : KnotMonoid) = 1 := by
  rw [← Con.coe_one]
  exact (Con.eq _).2 (ConGen.Rel.of _ _ (Or.inr ⟨rfl, rfl⟩))

/-- Every element of the monoid of knots is the class of a knot type. -/
theorem exists_of_eq (x : KnotMonoid) :
    ∃ K : KnotType, ((FreeMonoid.of K : FreeMonoid KnotType) : KnotMonoid) = x := by
  induction x using Con.induction_on with
  | H w =>
    induction w using FreeMonoid.inductionOn' with
    | one => exact ⟨KnotType.unknot, of_unknot⟩
    | of_mul K₁ w ih =>
      obtain ⟨K₂, hK₂⟩ := ih
      exact ⟨KnotType.sum K₁ K₂, by
        rw [Con.coe_mul, ← hK₂, of_mul_of (KnotType.isConnectedSum_sum K₁ K₂)]⟩

/-- The knot type that an element of the monoid of knots is the class of: a word in knot types
goes to the connected sum of its letters. -/
noncomputable def toKnotType (x : KnotMonoid) : KnotType :=
  letI := KnotType.sumCommMonoid
  Con.lift (conGen KnotType.connectedSumRel) (FreeMonoid.lift id) (Con.conGen_le.2 (by
    rintro a b (⟨K₁, K₂, K, h, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact KnotType.isConnectedSum_iff_sum_eq.1 h
    · rfl)) x

/-- The class of a knot type `K` in the monoid of knots is the class of `K` and of no other knot
type. -/
theorem toKnotType_of (K : KnotType) :
    toKnotType ((FreeMonoid.of K : FreeMonoid KnotType) : KnotMonoid) = K := rfl

/-- The product of the monoid of knots is the connected sum of knot types. -/
theorem toKnotType_mul (x y : KnotMonoid) :
    toKnotType (x * y) = KnotType.sum (toKnotType x) (toKnotType y) :=
  letI := KnotType.sumCommMonoid
  map_mul (Con.lift (conGen KnotType.connectedSumRel) (FreeMonoid.lift id) _) x y

/-- The unit of the monoid of knots is the class of the trivial knot type. -/
theorem toKnotType_one : toKnotType 1 = KnotType.unknot :=
  letI := KnotType.sumCommMonoid
  map_one (Con.lift (conGen KnotType.connectedSumRel) (FreeMonoid.lift id) _)

/-- Distinct knot types have distinct classes in the monoid of knots. -/
theorem of_injective :
    Function.Injective fun K : KnotType => ((FreeMonoid.of K : FreeMonoid KnotType) : KnotMonoid) :=
  fun K K' h => by
    have h' := congrArg toKnotType h
    simpa only [toKnotType_of] using h'

/-- **The monoid of knots is the set of knot types.**  Sending a knot type to its class is a
bijection from the knot types to the monoid of knots. -/
theorem of_bijective :
    Function.Bijective fun K : KnotType =>
      ((FreeMonoid.of K : FreeMonoid KnotType) : KnotMonoid) :=
  ⟨of_injective, exists_of_eq⟩

/-- In the monoid of knots the product of the classes of `K₁` and `K₂` is the class of `K`
exactly when `K` is a connected sum of `K₁` and `K₂`. -/
theorem of_mul_of_eq_iff :
    ((FreeMonoid.of K₁ : FreeMonoid KnotType) : KnotMonoid) *
      ((FreeMonoid.of K₂ : FreeMonoid KnotType) : KnotMonoid) =
      ((FreeMonoid.of K : FreeMonoid KnotType) : KnotMonoid) ↔
      KnotType.IsConnectedSum K₁ K₂ K := by
  refine ⟨fun h => ?_, of_mul_of⟩
  have h' := congrArg toKnotType h
  rw [toKnotType_mul, toKnotType_of, toKnotType_of, toKnotType_of] at h'
  exact KnotType.isConnectedSum_iff_sum_eq.2 h'

/-- The class of a knot type is the unit of the monoid of knots only for the trivial knot
type. -/
theorem of_eq_one_iff :
    ((FreeMonoid.of K : FreeMonoid KnotType) : KnotMonoid) = 1 ↔ K = KnotType.unknot := by
  refine ⟨fun h => ?_, fun h => h ▸ of_unknot⟩
  have h' := congrArg toKnotType h
  rwa [toKnotType_of, toKnotType_one] at h'

/-- The monoid of knots is commutative. -/
protected theorem mul_comm (x y : KnotMonoid) : x * y = y * x := by
  obtain ⟨K₁, rfl⟩ := exists_of_eq x
  obtain ⟨K₂, rfl⟩ := exists_of_eq y
  rw [of_mul_of (KnotType.isConnectedSum_sum K₁ K₂),
    of_mul_of (KnotType.isConnectedSum_sum K₂ K₁), KnotType.sum_comm]

end KnotMonoid

namespace KnotAlgebra

variable {K₁ K₂ K : KnotType}

/-- In the algebra of knots the product of two knot types is their connected sum. -/
theorem of_mul_of (h : KnotType.IsConnectedSum K₁ K₂ K) : of K₁ * of K₂ = of K := by
  rw [of, of, of, ← map_mul, KnotMonoid.of_mul_of h]

/-- The trivial knot type is the unit of the algebra of knots. -/
theorem of_unknot : of KnotType.unknot = 1 := by
  rw [of, KnotMonoid.of_unknot, map_one]

/-- Distinct knot types are distinct elements of the algebra of knots. -/
theorem of_injective : Function.Injective of :=
  fun _ _ h => KnotMonoid.of_injective (MonoidAlgebra.of_injective h)

/-- In the algebra of knots the product of `K₁` and `K₂` is `K` exactly when `K` is a connected
sum of `K₁` and `K₂`. -/
theorem of_mul_of_eq_iff : of K₁ * of K₂ = of K ↔ KnotType.IsConnectedSum K₁ K₂ K := by
  refine ⟨fun h => ?_, of_mul_of⟩
  rw [of, of, of, ← map_mul] at h
  exact KnotMonoid.of_mul_of_eq_iff.1 (MonoidAlgebra.of_injective h)

/-- The algebra of knots is commutative. -/
protected theorem mul_comm (x y : KnotAlgebra) : x * y = y * x := by
  let _ : CommMonoid KnotMonoid := { (inferInstance : Monoid KnotMonoid) with
    mul_comm := KnotMonoid.mul_comm }
  exact mul_comm x y

/-- The knot types are linearly independent over `ℤ` in the algebra of knots. -/
theorem linearIndependent_of : LinearIndependent ℤ of := by
  have h := (MonoidAlgebra.basis KnotMonoid ℤ).linearIndependent.comp _ KnotMonoid.of_injective
  exact h

/-- The knot types span the algebra of knots over `ℤ`: every element is a finite sum of knot
types with integer coefficients. -/
theorem span_range_of : Submodule.span ℤ (Set.range of) = ⊤ := by
  have e : Set.range of = Set.range (MonoidAlgebra.basis KnotMonoid ℤ) := by
    ext x
    constructor
    · rintro ⟨K, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨m, rfl⟩
      obtain ⟨K, rfl⟩ := KnotMonoid.exists_of_eq m
      exact ⟨K, rfl⟩
  rw [e]
  exact (MonoidAlgebra.basis KnotMonoid ℤ).span_eq

end KnotAlgebra
