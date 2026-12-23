import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Set.Finite.Basic

/-!
# The direct sum of a family of algebras

Everything here is a helper; no notion of the library is defined in this file.

For a family of algebras `A b` over `k`, the families of elements that are zero in all but
finitely many of the algebras form a non-unital subalgebra `KLR.blockSum k A` of the product:
the direct sum of the algebras `A b`, which are its blocks.  Each block is included in it, a
family of homomorphisms of the blocks gives a homomorphism of the direct sums, every element
has a two-sided unit that is a finite sum of units of blocks, and there is no unit when
infinitely many blocks are not zero.
-/

universe u v w w'

namespace KLR

variable (k : Type v) [CommRing k] {ι : Type u} (A : ι → Type w) [∀ b, Ring (A b)]
  [∀ b, Algebra k (A b)]

/-- The direct sum of the algebras `A b`: the families of elements that are zero in all but
finitely many of them, with the operations of the product. -/
def blockSum : NonUnitalSubalgebra k (∀ b, A b) where
  carrier := {x | {b | x b ≠ 0}.Finite}
  add_mem' {x y} hx hy := (hx.union hy).subset fun b hb => by
    by_contra h
    rw [Set.mem_union, not_or] at h
    exact hb (by rw [Pi.add_apply, not_not.1 h.1, not_not.1 h.2, add_zero])
  mul_mem' {x y} hx _ := hx.subset fun b hb h => hb (by rw [Pi.mul_apply, h, zero_mul])
  zero_mem' := Set.finite_empty.subset fun b hb => hb rfl
  smul_mem' c x hx := hx.subset fun b hb h => hb (by rw [Pi.smul_apply, h, smul_zero])

namespace blockSum

variable {k A}

/-- The component of a product is the product of the components. -/
theorem mul_apply (x y : blockSum k A) (b : ι) :
    ((x * y : blockSum k A) : ∀ b, A b) b = (x : ∀ b, A b) b * (y : ∀ b, A b) b :=
  rfl

/-- The component of a sum is the sum of the components. -/
theorem sum_apply {κ : Type*} (S : Finset κ) (f : κ → blockSum k A) (b : ι) :
    ((∑ c ∈ S, f c : blockSum k A) : ∀ b, A b) b = ∑ c ∈ S, (f c : ∀ b, A b) b := by
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]

variable (k A)

open Classical in
/-- The inclusion of a block into the direct sum: the family with a given element in one block
and zero in the others. -/
noncomputable def single (b : ι) : A b →ₙₐ[k] blockSum k A where
  toFun x := ⟨Pi.single b x, (Set.finite_singleton b).subset fun c hc => by
    by_contra h
    exact hc (Pi.single_eq_of_ne h x)⟩
  map_smul' c x := Subtype.ext (Pi.single_smul b c x)
  map_zero' := Subtype.ext (Pi.single_zero b)
  map_add' x y := Subtype.ext (Pi.single_add b x y)
  map_mul' x y := Subtype.ext (Pi.single_mul b x y)

variable {A}

/-- The component in its own block of an element of a block. -/
theorem single_apply_self (b : ι) (x : A b) : (single k A b x : ∀ b, A b) b = x := by
  classical
  exact Pi.single_eq_same b x

/-- The components in the other blocks of an element of a block are zero. -/
theorem single_apply_of_ne {b c : ι} (h : c ≠ b) (x : A b) :
    (single k A b x : ∀ b, A b) c = 0 := by
  classical
  exact Pi.single_eq_of_ne h x

/-- The inclusion of a block is injective. -/
theorem single_injective (b : ι) : Function.Injective (single k A b) := by
  intro x y h
  rw [← single_apply_self k b x, ← single_apply_self k b y, h]

/-- Elements of two different blocks multiply to zero. -/
theorem single_mul_single_of_ne {b c : ι} (h : b ≠ c) (x : A b) (y : A c) :
    single k A b x * single k A c y = 0 := by
  refine Subtype.ext (funext fun a => ?_)
  rw [mul_apply]
  by_cases ha : a = b
  · rw [single_apply_of_ne k (ha ▸ h) y, mul_zero]
    rfl
  · rw [single_apply_of_ne k ha x, zero_mul]
    rfl

variable {k}

/-- An element of the direct sum is the sum of its components. -/
theorem eq_sum_single (x : blockSum k A) (hfin : {b | (x : ∀ b, A b) b ≠ 0}.Finite) :
    x = ∑ b ∈ hfin.toFinset, single k A b ((x : ∀ b, A b) b) := by
  classical
  refine Subtype.ext (funext fun c => ?_)
  rw [sum_apply]
  by_cases hc : c ∈ hfin.toFinset
  · rw [Finset.sum_eq_single c (fun b _ hb => single_apply_of_ne k (Ne.symm hb) _)
      (fun h => absurd hc h)]
    exact (single_apply_self k c _).symm
  · rw [Finset.sum_eq_zero fun b hb =>
      single_apply_of_ne k (fun h => hc (by rw [h]; exact hb)) _]
    exact not_not.1 fun h' => hc (hfin.mem_toFinset.2 h')

/-- Every element of the direct sum has a two-sided unit that is the sum of the units of
finitely many blocks. -/
theorem exists_sum_single_one_mul_eq (x : blockSum k A) :
    ∃ S : Finset ι, (∑ b ∈ S, single k A b 1) * x = x ∧ x * (∑ b ∈ S, single k A b 1) = x := by
  classical
  have hfin : {b | (x : ∀ b, A b) b ≠ 0}.Finite := x.2
  have key : ∀ c : ι, ((∑ b ∈ hfin.toFinset, single k A b 1 : blockSum k A) : ∀ b, A b) c =
      if c ∈ hfin.toFinset then 1 else 0 := by
    intro c
    rw [sum_apply]
    have h1 : ∀ b : ι, (single k A b 1 : ∀ b, A b) c = if b = c then 1 else 0 := by
      intro b
      split_ifs with h
      · subst h
        exact single_apply_self k b 1
      · exact single_apply_of_ne k (Ne.symm h) 1
    simp only [h1]
    rw [Finset.sum_ite_eq']
  refine ⟨hfin.toFinset, Subtype.ext (funext fun c => ?_), Subtype.ext (funext fun c => ?_)⟩
  · rw [mul_apply, key]
    split_ifs with h
    · rw [one_mul]
    · rw [zero_mul]
      exact (not_not.1 fun h' => h (hfin.mem_toFinset.2 h')).symm
  · rw [mul_apply, key]
    split_ifs with h
    · rw [mul_one]
    · rw [mul_zero]
      exact (not_not.1 fun h' => h (hfin.mem_toFinset.2 h')).symm

/-- The direct sum has no unit when infinitely many blocks are not zero: an element has
components in finitely many blocks. -/
theorem not_exists_unit (h : {b | Nontrivial (A b)}.Infinite) :
    ¬ ∃ u : blockSum k A, ∀ x : blockSum k A, u * x = x := by
  rintro ⟨u, hu⟩
  have hfin : {b | (u : ∀ b, A b) b ≠ 0}.Finite := u.2
  obtain ⟨b, hb, hb'⟩ := (h.sdiff hfin).nonempty
  have hub : (u : ∀ b, A b) b = 0 := not_not.1 hb'
  have h1 := congrArg (fun x : blockSum k A => (x : ∀ b, A b) b) (hu (single k A b 1))
  simp only [mul_apply, hub, zero_mul, single_apply_self] at h1
  have hnt : Nontrivial (A b) := hb
  exact zero_ne_one h1

/-- Maps of the blocks take two elements of one block to the same family exactly when the map
of this block takes them to the same element. -/
theorem apply_single_eq_iff [DecidableEq ι] {B : ι → Type w'} (f : ∀ b, A b → B b) (b : ι)
    (x y : A b) :
    ((fun c => f c (Pi.single b x c)) = fun c => f c (Pi.single b y c)) ↔ f b x = f b y := by
  constructor
  · intro h
    have h1 := congrFun h b
    rwa [Pi.single_eq_same, Pi.single_eq_same] at h1
  · intro h
    funext c
    by_cases hc : c = b
    · subst hc
      rw [Pi.single_eq_same, Pi.single_eq_same, h]
    · rw [Pi.single_eq_of_ne hc, Pi.single_eq_of_ne hc]

section Map

variable {B : ι → Type w'} [∀ b, Ring (B b)] [∀ b, Algebra k (B b)] (f : ∀ b, A b →ₐ[k] B b)

/-- The homomorphism of direct sums that a family of homomorphisms of the blocks gives: it acts
on each component. -/
def map : blockSum k A →ₙₐ[k] blockSum k B where
  toFun x := ⟨fun b => f b ((x : ∀ b, A b) b), x.2.subset fun b hb h => hb (by
    show f b ((x : ∀ b, A b) b) = 0
    rw [h, map_zero])⟩
  map_smul' c x := Subtype.ext (funext fun b => map_smul (f b) c ((x : ∀ b, A b) b))
  map_zero' := Subtype.ext (funext fun b => map_zero (f b))
  map_add' x y := Subtype.ext (funext fun b => map_add (f b) _ _)
  map_mul' x y := Subtype.ext (funext fun b => map_mul (f b) _ _)

/-- The components of the image of an element. -/
theorem map_apply (x : blockSum k A) (b : ι) :
    (map f x : ∀ b, B b) b = f b ((x : ∀ b, A b) b) :=
  rfl

/-- The image of an element of a block lies in the same block. -/
theorem map_single (b : ι) (x : A b) : map f (single k A b x) = single k B b (f b x) := by
  refine Subtype.ext (funext fun c => ?_)
  rw [map_apply]
  by_cases hc : c = b
  · subst hc
    rw [single_apply_self, single_apply_self]
  · rw [single_apply_of_ne k hc, single_apply_of_ne k hc, map_zero]

/-- An element goes to zero exactly when each of its components does. -/
theorem map_eq_zero_iff (x : blockSum k A) :
    map f x = 0 ↔ ∀ b, f b ((x : ∀ b, A b) b) = 0 := by
  constructor
  · intro h b
    rw [← map_apply, h]
    rfl
  · intro h
    exact Subtype.ext (funext fun b => h b)

/-- The homomorphism of direct sums is onto when the homomorphisms of the blocks are. -/
theorem map_surjective (hf : ∀ b, Function.Surjective (f b)) : Function.Surjective (map f) := by
  classical
  intro y
  have hfin : {b | (y : ∀ b, B b) b ≠ 0}.Finite := y.2
  rw [eq_sum_single y hfin]
  refine ⟨∑ b ∈ hfin.toFinset, single k A b (hf b ((y : ∀ b, B b) b)).choose, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_single, (hf b ((y : ∀ b, B b) b)).choose_spec]

end Map

end blockSum

end KLR
