/-
The grading by `ℤ/2` of a quotient of the tensor algebra of a module with an even and an odd
part by relations between tensors of one degree.
-/
import Mathlib.Algebra.RingQuot
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorAlgebra.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Quotients of the tensor algebra of a super vector space by homogeneous relations

Let `L` be a module over a commutative ring `R` with two complementary submodules `p 0` (even)
and `p 1` (odd). The tensor algebra of `L` has a part of degree `i` in `ℤ/2`, spanned by the
products of homogeneous elements whose degrees add up to `i` (`tensorPart p i`). If a relation
`r` on the tensor algebra only relates tensors of one degree, the quotient `RingQuot r` is a
graded algebra for the images of these parts (`part p r i`): this is `gradedAlgebra`.

The universal enveloping superalgebra of a Lie superalgebra is such a quotient.
-/

open scoped DirectSum

namespace LieSuper.QuotientGrading

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

section Tensor

variable (p : ZMod 2 → Submodule R L)

/-- The products `x₁ ⊗ ⋯ ⊗ x_k` of homogeneous elements whose degrees add up to `i`. -/
def tensorGen (i : ZMod 2) : Set (TensorAlgebra R L) :=
  {t | ∃ l : List (ZMod 2 × L), (∀ q ∈ l, q.2 ∈ p q.1) ∧ (l.map fun q => q.1).sum = i ∧
    t = (l.map fun q => TensorAlgebra.ι R q.2).prod}

/-- The part of degree `i` of the tensor algebra: the span of the products of homogeneous
elements whose degrees add up to `i`. -/
def tensorPart (i : ZMod 2) : Submodule R (TensorAlgebra R L) :=
  Submodule.span R (tensorGen p i)

variable {p}

/-- A homogeneous element of degree `i` lies in the part of degree `i` of the tensor algebra. -/
theorem ι_mem_tensorPart {i : ZMod 2} {x : L} (hx : x ∈ p i) :
    TensorAlgebra.ι R x ∈ tensorPart p i :=
  Submodule.subset_span ⟨[(i, x)], by simpa using hx, by simp, by simp⟩

/-- The product of elements of the parts of degrees `i` and `j` of the tensor algebra lies in the
part of degree `i + j`. -/
theorem mul_mem_tensorPart {i j : ZMod 2} {a b : TensorAlgebra R L} (ha : a ∈ tensorPart p i)
    (hb : b ∈ tensorPart p j) : a * b ∈ tensorPart p (i + j) := by
  have h : tensorPart p i * tensorPart p j ≤ tensorPart p (i + j) := by
    rw [tensorPart, tensorPart, Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨u, ⟨l, hl, rfl, rfl⟩, v, ⟨l', hl', rfl, rfl⟩, rfl⟩
    refine ⟨l ++ l', ?_, by simp, by simp⟩
    intro q hq
    rcases List.mem_append.1 hq with h | h
    · exact hl q h
    · exact hl' q h
  exact h (Submodule.mul_mem_mul ha hb)

end Tensor

variable (p : ZMod 2 → Submodule R L) (r : TensorAlgebra R L → TensorAlgebra R L → Prop)

/-- The map of the module to the quotient of its tensor algebra. -/
noncomputable def ι : L →ₗ[R] RingQuot r :=
  (RingQuot.mkAlgHom R r).toLinearMap ∘ₗ TensorAlgebra.ι R

/-- The part of degree `i` of the quotient: the span of the products of the images of
homogeneous elements whose degrees add up to `i`. -/
noncomputable def part (i : ZMod 2) : Submodule R (RingQuot r) :=
  Submodule.span R {u | ∃ l : List (ZMod 2 × L), (∀ q ∈ l, q.2 ∈ p q.1) ∧
    (l.map fun q => q.1).sum = i ∧ u = (l.map fun q => ι r q.2).prod}

variable {p r}

/-- The image of a homogeneous element of degree `i` lies in the part of degree `i` of the quotient.
-/
theorem ι_mem_part {i : ZMod 2} {x : L} (hx : x ∈ p i) : ι r x ∈ part p r i :=
  Submodule.subset_span ⟨[(i, x)], by simpa using hx, by simp, by simp⟩

/-- The unit of the quotient lies in its part of degree `0`. -/
theorem one_mem_part : (1 : RingQuot r) ∈ part p r 0 :=
  Submodule.subset_span ⟨[], by simp, by simp, by simp⟩

/-- The product of the parts of degrees `i` and `j` of the quotient lies in the part of degree `i +
j`. -/
theorem part_mul_le (i j : ZMod 2) : part p r i * part p r j ≤ part p r (i + j) := by
  rw [part, part, Submodule.span_mul_span]
  apply Submodule.span_mono
  rintro _ ⟨u, ⟨l, hl, rfl, rfl⟩, v, ⟨l', hl', rfl, rfl⟩, rfl⟩
  refine ⟨l ++ l', ?_, by simp, by simp⟩
  intro q hq
  rcases List.mem_append.1 hq with h | h
  · exact hl q h
  · exact hl' q h

/-- The product of elements of the parts of degrees `i` and `j` of the quotient lies in the part of
degree `i + j`. -/
theorem mul_mem_part {i j : ZMod 2} {u v : RingQuot r} (hu : u ∈ part p r i)
    (hv : v ∈ part p r j) : u * v ∈ part p r (i + j) :=
  part_mul_le i j (Submodule.mul_mem_mul hu hv)

/-- The parts of the quotient contain the unit and are closed under products. -/
theorem gradedMonoid : SetLike.GradedMonoid (part p r) where
  one_mem := one_mem_part
  mul_mem _ _ _ _ hu hv := mul_mem_part hu hv

/-- The class of a tensor of degree `i` lies in the part of degree `i` of the quotient. -/
theorem mk_mem_part {i : ZMod 2} {t : TensorAlgebra R L} (ht : t ∈ tensorPart p i) :
    RingQuot.mkAlgHom R r t ∈ part p r i := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨l, hl, rfl, rfl⟩ := ht
    refine Submodule.subset_span ⟨l, hl, rfl, ?_⟩
    rw [map_list_prod, List.map_map]
    rfl
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add u v _ _ ihu ihv =>
    rw [map_add]
    exact Submodule.add_mem _ ihu ihv
  | smul c u _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ c ih

section Decompose

variable (hp : IsCompl (p 0) (p 1))

attribute [local instance] gradedMonoid

/-- The map of the module into the direct sum of the parts of the quotient: an element goes to
the images of its even and of its odd component, each in its degree. -/
noncomputable def gradedι (hp : IsCompl (p 0) (p 1))
    (r : TensorAlgebra R L → TensorAlgebra R L → Prop) :
    L →ₗ[R] ⨁ i : ZMod 2, part p r i :=
  DirectSum.lof R (ZMod 2) (fun i => part p r i) 0 ∘ₗ
      ((ι r).restrict fun _ hx => ι_mem_part hx) ∘ₗ (p 0).projectionOnto (p 1) hp +
    DirectSum.lof R (ZMod 2) (fun i => part p r i) 1 ∘ₗ
      ((ι r).restrict fun _ hx => ι_mem_part hx) ∘ₗ (p 1).projectionOnto (p 0) hp.symm

/-- The map `gradedι` sends a homogeneous element of degree `i` to its image in the summand of
degree `i`. -/
theorem gradedι_apply {i : ZMod 2} {x : L} (hx : x ∈ p i) :
    gradedι hp r x = DirectSum.of (fun i => part p r i) i ⟨ι r x, ι_mem_part hx⟩ := by
  fin_cases i
  · have h0 : (p 0).projectionOnto (p 1) hp x = ⟨x, hx⟩ :=
      Submodule.projectionOnto_apply_of_mem_left hp hx
    have h1 : (p 1).projectionOnto (p 0) hp.symm x = 0 :=
      Submodule.projectionOnto_apply_of_mem_right hp.symm hx
    simp only [gradedι, LinearMap.add_apply, LinearMap.comp_apply, h0, h1, map_zero, add_zero,
      DirectSum.lof_eq_of]
    rfl
  · have h0 : (p 0).projectionOnto (p 1) hp x = 0 :=
      Submodule.projectionOnto_apply_of_mem_right hp hx
    have h1 : (p 1).projectionOnto (p 0) hp.symm x = ⟨x, hx⟩ :=
      Submodule.projectionOnto_apply_of_mem_left hp.symm hx
    simp only [gradedι, LinearMap.add_apply, LinearMap.comp_apply, h0, h1, map_zero, zero_add,
      DirectSum.lof_eq_of]
    rfl

/-- In the direct sum of the parts of the quotient, the product of an element of degree `i` and an
element of degree `j` is their product in the summand of degree `i + j`. -/
theorem of_mul_of_part {i j k : ZMod 2} (a : part p r i) (b : part p r j) (h : i + j = k)
    (hab : (a : RingQuot r) * b ∈ part p r k) :
    DirectSum.of (fun i => part p r i) i a * DirectSum.of (fun i => part p r i) j b =
      DirectSum.of (fun i => part p r i) k ⟨a * b, hab⟩ := by
  subst h
  rw [DirectSum.of_mul_of]
  rfl

/-- The algebra map of the tensor algebra to the direct sum of the parts of the quotient sends a
tensor of degree `i` to its class, in degree `i`. -/
theorem lift_gradedι_of_mem {i : ZMod 2} {t : TensorAlgebra R L} (ht : t ∈ tensorPart p i) :
    TensorAlgebra.lift R (gradedι hp r) t =
      DirectSum.of (fun i => part p r i) i ⟨RingQuot.mkAlgHom R r t, mk_mem_part ht⟩ := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨l, hl, rfl, rfl⟩ := ht
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, map_one]
      rfl
    | cons q l ih =>
      have hq : q.2 ∈ p q.1 := hl q (by simp)
      have hl' : ∀ q' ∈ l, q'.2 ∈ p q'.1 := fun q' hq' => hl q' (by simp [hq'])
      have h1 := ih hl'
      simp only [List.map_cons, List.prod_cons, map_mul, TensorAlgebra.lift_ι_apply]
      rw [h1, gradedι_apply hp hq]
      exact of_mul_of_part _ _ rfl _
  | zero =>
    simp only [map_zero]
    exact (map_zero _).symm
  | add u v hu hv ihu ihv =>
    simp only [map_add]
    rw [ihu, ihv, ← map_add]
    rfl
  | smul c u hu ih =>
    simp only [map_smul]
    rw [ih, ← DirectSum.lof_eq_of R, ← map_smul]
    rfl

variable (hr : ∀ a b, r a b → ∃ k : ZMod 2, a ∈ tensorPart p k ∧ b ∈ tensorPart p k)

/-- The algebra map from the quotient to the direct sum of its parts that splits an element into
its even and its odd component. -/
noncomputable def decomposeHom (hp : IsCompl (p 0) (p 1))
    (hr : ∀ a b, r a b → ∃ k : ZMod 2, a ∈ tensorPart p k ∧ b ∈ tensorPart p k) :
    RingQuot r →ₐ[R] ⨁ i : ZMod 2, part p r i :=
  RingQuot.liftAlgHom R ⟨TensorAlgebra.lift R (gradedι hp r), by
    intro a b hab
    obtain ⟨k, ha, hb⟩ := hr a b hab
    rw [lift_gradedι_of_mem hp ha, lift_gradedι_of_mem hp hb]
    congr 1
    exact Subtype.ext (RingQuot.mkAlgHom_rel R hab)⟩

/-- On the class of a tensor, `decomposeHom` is the algebra map of the tensor algebra that extends
`gradedι`. -/
theorem decomposeHom_mk (t : TensorAlgebra R L) :
    decomposeHom hp hr (RingQuot.mkAlgHom R r t) = TensorAlgebra.lift R (gradedι hp r) t :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

/-- The map `decomposeHom` sends the image of a homogeneous element of degree `i` to that image in
the summand of degree `i`. -/
theorem decomposeHom_ι {i : ZMod 2} {x : L} (hx : x ∈ p i) :
    decomposeHom hp hr (ι r x) =
      DirectSum.of (fun i => part p r i) i ⟨ι r x, ι_mem_part hx⟩ := by
  show decomposeHom hp hr (RingQuot.mkAlgHom R r (TensorAlgebra.ι R x)) = _
  rw [decomposeHom_mk, TensorAlgebra.lift_ι_apply, gradedι_apply hp hx]

/-- The map `decomposeHom` sends an element of the part of degree `i` to that element in the summand
of degree `i`. -/
theorem decomposeHom_of_mem {i : ZMod 2} {u : RingQuot r} (hu : u ∈ part p r i) :
    decomposeHom hp hr u = DirectSum.of (fun i => part p r i) i ⟨u, hu⟩ := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨l, hl, rfl, rfl⟩ := hu
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, map_one]
      rfl
    | cons q l ih =>
      have hq : q.2 ∈ p q.1 := hl q (by simp)
      have hl' : ∀ q' ∈ l, q'.2 ∈ p q'.1 := fun q' hq' => hl q' (by simp [hq'])
      have h1 := ih hl'
      simp only [List.map_cons, List.prod_cons, map_mul]
      rw [h1, decomposeHom_ι hp hr hq]
      exact of_mul_of_part _ _ rfl _
  | zero =>
    rw [map_zero]
    exact (map_zero _).symm
  | add u v hu hv ihu ihv =>
    rw [map_add, ihu, ihv, ← map_add]
    rfl
  | smul c u hu ih =>
    rw [map_smul, ih, ← DirectSum.lof_eq_of R, ← map_smul]
    rfl

/-- If the relation `r` only relates tensors of one degree, the quotient of the tensor algebra
by `r` is a graded algebra for the images of the even and the odd part of the tensor algebra. -/
@[instance_reducible]
noncomputable def gradedAlgebra (hp : IsCompl (p 0) (p 1))
    (hr : ∀ a b, r a b → ∃ k : ZMod 2, a ∈ tensorPart p k ∧ b ∈ tensorPart p k) :
    GradedAlgebra (part p r) :=
  GradedAlgebra.ofAlgHom (part p r) (decomposeHom hp hr)
    (by
      apply RingQuot.ringQuot_ext'
      apply TensorAlgebra.hom_ext
      ext x
      have hx : x ∈ p 0 ⊔ p 1 := by
        rw [hp.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      have h0 := decomposeHom_ι hp hr ha
      have h1 := decomposeHom_ι hp hr hb
      simp only [ι, LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h0 h1
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
        AlgHom.id_apply, map_add, h0, h1, DirectSum.coeAlgHom_of])
    (fun _ x => decomposeHom_of_mem hp hr x.2)

end Decompose

end LieSuper.QuotientGrading
