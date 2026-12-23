import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.Star.StarAlgHom

/-!
# Inductive limits of star algebras

The inductive limit of a directed system of star algebras, with unital star homomorphisms as its
maps, is a star algebra. Compatible maps of the members of the system define maps of the limit.

* `Published3.StarDirectLimit.of`: a member of the system in the limit.
* `Published3.StarDirectLimit.liftLinear`, `Published3.StarDirectLimit.lift`: the universal
  property, for linear maps and for star homomorphisms.
* `Published3.StarDirectLimit.of_injective`: injective maps give injective maps to the limit.
-/

namespace Published3.StarDirectLimit

variable {R ι : Type*} [CommRing R] [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  {A : ι → Type*} [∀ i, Ring (A i)] [∀ i, StarRing (A i)] [∀ i, Algebra R (A i)]
  (f : ∀ i j, i ≤ j → A i →⋆ₐ[R] A j) [DirectedSystem A fun i j h => f i j h]

/-- The limit is a ring. -/
noncomputable abbrev ring : Ring (DirectLimit A f) := inferInstance

/-- The limit is a star ring. -/
noncomputable abbrev starRing : StarRing (DirectLimit A f) := inferInstance

/-- The limit is an algebra. -/
noncomputable abbrev algebra : Algebra R (DirectLimit A f) := inferInstance

/-- The star of the limit is compatible with the scalars. -/
theorem starModule [StarRing R] [∀ i, StarModule R (A i)] : StarModule R (DirectLimit A f) :=
  inferInstance

/-- A member of the system maps to the limit. -/
noncomputable def of (i : ι) : A i →⋆ₐ[R] DirectLimit A f :=
  { DirectLimit.Algebra.of A f i with map_star' := fun x => (DirectLimit.star_def i x).symm }

/-- The maps to the limit are compatible. -/
theorem of_apply {i j : ι} (h : i ≤ j) (x : A i) : of f j (f i j h x) = of f i x :=
  (DirectLimit.eq_of_le (f := f) ⟨i, x⟩ j h).symm

/-- Every element of the limit comes from a member of the system. -/
theorem exists_of (a : DirectLimit A f) : ∃ i x, of f i x = a := by
  induction a using DirectLimit.induction with | _ i x => exact ⟨i, x, rfl⟩

/-- If the maps of the system are injective, so are the maps to the limit. -/
theorem of_injective (hf : ∀ i j h, Function.Injective (f i j h)) (i : ι) :
    Function.Injective (of f i) := fun x y h => by
  obtain ⟨j, hj, hj', hxy⟩ := Quotient.exact h
  exact hf i j hj hxy

/-- Compatible linear maps of the members of the system define a linear map of the limit. -/
noncomputable def liftLinear {M : Type*} [AddCommMonoid M] [Module R M] (g : ∀ i, A i →ₗ[R] M)
    (hg : ∀ i j h x, g j (f i j h x) = g i x) : DirectLimit A f →ₗ[R] M :=
  DirectLimit.Module.lift R ι A f g hg

/-- The linear map of the limit on a member of the system. -/
theorem liftLinear_of {M : Type*} [AddCommMonoid M] [Module R M] (g : ∀ i, A i →ₗ[R] M)
    (hg : ∀ i j h x, g j (f i j h x) = g i x) (i : ι) (x : A i) :
    liftLinear f g hg (of f i x) = g i x := rfl

/-- Compatible star homomorphisms of the members of the system define a star homomorphism of the
limit. -/
noncomputable def lift {B : Type*} [Ring B] [StarRing B] [Algebra R B] (g : ∀ i, A i →⋆ₐ[R] B)
    (hg : ∀ i j h x, g j (f i j h x) = g i x) : DirectLimit A f →⋆ₐ[R] B :=
  { DirectLimit.Algebra.lift A f B (fun i => (g i).toAlgHom) hg with
    map_star' := fun a => by
      obtain ⟨i, x, rfl⟩ := exists_of f a
      exact (congrArg _ (map_star (of f i) x).symm).trans (map_star (g i) x) }

/-- The star homomorphism of the limit on a member of the system. -/
theorem lift_of {B : Type*} [Ring B] [StarRing B] [Algebra R B] (g : ∀ i, A i →⋆ₐ[R] B)
    (hg : ∀ i j h x, g j (f i j h x) = g i x) (i : ι) (x : A i) :
    lift f g hg (of f i x) = g i x := rfl

end Published3.StarDirectLimit
