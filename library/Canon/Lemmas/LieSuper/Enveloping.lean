/-
The universal property and the grading of the universal enveloping superalgebra.
-/
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.LinearAlgebra.Projection
import Canon.LieSuper.Enveloping
import Mathlib.Algebra.DirectSum.Module

/-!
# Lemmas on the universal enveloping superalgebra

* `LieSuper.UniversalEnveloping.ι_mul_ι`: the defining relation.
* `LieSuper.UniversalEnveloping.lift`, `lift_ι`, `hom_ext`: the universal property.
* `LieSuper.UniversalEnveloping.part.gradedAlgebra`: the even and odd parts make `U(g)` a
  `ZMod 2`-graded algebra.
* `LieSuperalgebraB.isInternal_part`: a Lie superalgebra is the internal direct sum of its even
  and its odd part.
-/

namespace LieSuperalgebraB

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- A Lie superalgebra is the internal direct sum of its even and its odd part. -/
theorem isInternal_part (g : LieSuperalgebraB R L) : DirectSum.IsInternal g.part :=
  (DirectSum.isInternal_submodule_iff_isCompl g.part zero_ne_one
    (Set.ext fun i => by
      simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
      exact (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i)).mpr g.isCompl

end LieSuperalgebraB

namespace LieSuper

namespace UniversalEnveloping

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  {g : LieSuperalgebraB R L}

/-- The defining relation of the universal enveloping superalgebra: the supercommutator of the
images of two homogeneous elements is the image of their bracket. -/
theorem ι_mul_ι {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i) (hy : y ∈ g.part j) :
    ι g x * ι g y = (-1 : R) ^ (i.val * j.val) • (ι g y * ι g x) + ι g (g.bracket x y) := by
  have h := RingQuot.mkAlgHom_rel R (show UniversalEnveloping.Rel g _ _ from
    ⟨i, j, x, y, hx, hy, rfl, rfl⟩)
  rw [map_mul, map_add, map_smul, map_mul] at h
  exact h

/-- Two algebra maps out of the universal enveloping superalgebra that agree on the image of the
Lie superalgebra are equal. -/
@[ext]
theorem hom_ext {A : Type*} [Semiring A] [Algebra R A] {F G : UniversalEnveloping g →ₐ[R] A}
    (h : F.toLinearMap ∘ₗ ι g = G.toLinearMap ∘ₗ ι g) : F = G := by
  apply RingQuot.ringQuot_ext'
  apply TensorAlgebra.hom_ext
  exact h

/-- The universal property of the universal enveloping superalgebra: a linear map `f` from `g` to
an algebra `A` under which the supercommutator of the images of homogeneous elements is the image
of their bracket extends to an algebra map on `U(g)`. -/
noncomputable def lift {A : Type*} [Semiring A] [Algebra R A] (f : L →ₗ[R] A)
    (hf : ∀ (i j : ZMod 2) (x y : L), x ∈ g.part i → y ∈ g.part j →
      f x * f y = (-1 : R) ^ (i.val * j.val) • (f y * f x) + f (g.bracket x y)) :
    UniversalEnveloping g →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨TensorAlgebra.lift R f, by
    rintro a b ⟨i, j, x, y, hx, hy, rfl, rfl⟩
    simp only [map_mul, map_add, map_smul, TensorAlgebra.lift_ι_apply]
    exact hf i j x y hx hy⟩

/-- The extension of `f` to `U(g)` restricts to `f` on `g`. -/
@[simp]
theorem lift_ι {A : Type*} [Semiring A] [Algebra R A] (f : L →ₗ[R] A)
    (hf : ∀ (i j : ZMod 2) (x y : L), x ∈ g.part i → y ∈ g.part j →
      f x * f y = (-1 : R) ^ (i.val * j.val) • (f y * f x) + f (g.bracket x y)) (x : L) :
    lift f hf (ι g x) = f x := by
  show RingQuot.liftAlgHom R ⟨TensorAlgebra.lift R f, _⟩
    (RingQuot.mkAlgHom R (UniversalEnveloping.Rel g) (TensorAlgebra.ι R x)) = f x
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, TensorAlgebra.lift_ι_apply]

/-- The unit is a product of no generators, of total degree `0`. -/
theorem one_mem_partGen : (1 : UniversalEnveloping g) ∈ partGen g 0 :=
  ⟨[], by simp, by simp, by simp⟩

/-- The image of a homogeneous element is a product of one generator. -/
theorem ι_mem_partGen {i : ZMod 2} {x : L} (hx : x ∈ g.part i) : ι g x ∈ partGen g i :=
  ⟨[(i, x)], by simpa using hx, by simp, by simp⟩

/-- Products of generators multiply, and their degrees add. -/
theorem mul_mem_partGen {i j : ZMod 2} {u v : UniversalEnveloping g} (hu : u ∈ partGen g i)
    (hv : v ∈ partGen g j) : u * v ∈ partGen g (i + j) := by
  obtain ⟨l, hl, rfl, rfl⟩ := hu
  obtain ⟨l', hl', rfl, rfl⟩ := hv
  refine ⟨l ++ l', ?_, by simp, by simp⟩
  intro p hp
  rcases List.mem_append.1 hp with h | h
  · exact hl p h
  · exact hl' p h

/-- The image of a homogeneous element of `g` of degree `i` lies in the part of degree `i`. -/
theorem ι_mem_part {i : ZMod 2} {x : L} (hx : x ∈ g.part i) : ι g x ∈ part g i :=
  Submodule.subset_span (ι_mem_partGen hx)

/-- The product of the parts of degrees `i` and `j` lies in the part of degree `i + j`. -/
theorem part_mul_le (i j : ZMod 2) : part g i * part g j ≤ part g (i + j) := by
  rw [part, part, Submodule.span_mul_span]
  apply Submodule.span_mono
  rintro _ ⟨u, hu, v, hv, rfl⟩
  exact mul_mem_partGen hu hv

instance part.gradedMonoid : SetLike.GradedMonoid (part g) where
  one_mem := Submodule.subset_span one_mem_partGen
  mul_mem _ _ _ _ hu hv := part_mul_le _ _ (Submodule.mul_mem_mul hu hv)

open scoped DirectSum

variable (g)

/-- The canonical map of `g` into the direct sum of the parts of `U(g)`: an auxiliary construction
for the grading of `U(g)`. -/
noncomputable def gradedι : L →ₗ[R] ⨁ i : ZMod 2, part g i :=
  DirectSum.lof R (ZMod 2) (fun i => part g i) 0 ∘ₗ
      ((ι g).restrict fun _ hx => ι_mem_part hx) ∘ₗ
        (g.part 0).projectionOnto (g.part 1) g.isCompl +
    DirectSum.lof R (ZMod 2) (fun i => part g i) 1 ∘ₗ
      ((ι g).restrict fun _ hx => ι_mem_part hx) ∘ₗ
        (g.part 1).projectionOnto (g.part 0) g.isCompl.symm

variable {g}

/-- On a homogeneous element the auxiliary map is the image placed in its degree. -/
theorem gradedι_apply {i : ZMod 2} {x : L} (hx : x ∈ g.part i) :
    gradedι g x = DirectSum.of (fun i => part g i) i ⟨ι g x, ι_mem_part hx⟩ := by
  fin_cases i
  · have h0 : (g.part 0).projectionOnto (g.part 1) g.isCompl x = ⟨x, hx⟩ :=
      Submodule.projectionOnto_apply_of_mem_left g.isCompl hx
    have h1 : (g.part 1).projectionOnto (g.part 0) g.isCompl.symm x = 0 :=
      Submodule.projectionOnto_apply_of_mem_right g.isCompl.symm hx
    simp only [gradedι, LinearMap.add_apply, LinearMap.comp_apply, h0, h1, map_zero, add_zero,
      DirectSum.lof_eq_of]
    rfl
  · have h0 : (g.part 0).projectionOnto (g.part 1) g.isCompl x = 0 :=
      Submodule.projectionOnto_apply_of_mem_right g.isCompl hx
    have h1 : (g.part 1).projectionOnto (g.part 0) g.isCompl.symm x = ⟨x, hx⟩ :=
      Submodule.projectionOnto_apply_of_mem_left g.isCompl.symm hx
    simp only [gradedι, LinearMap.add_apply, LinearMap.comp_apply, h0, h1, map_zero, zero_add,
      DirectSum.lof_eq_of]
    rfl

/-- Multiplication of homogeneous components in the direct sum of the parts. -/
theorem of_mul_of_part {i j k : ZMod 2} (a : part g i) (b : part g j) (h : i + j = k)
    (hab : (a : UniversalEnveloping g) * b ∈ part g k) :
    DirectSum.of (fun i => part g i) i a * DirectSum.of (fun i => part g i) j b =
      DirectSum.of (fun i => part g i) k ⟨a * b, hab⟩ := by
  subst h
  rw [DirectSum.of_mul_of]
  rfl

/-- The auxiliary map satisfies the defining relation of `U(g)`. -/
theorem gradedι_mul {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i) (hy : y ∈ g.part j) :
    gradedι g x * gradedι g y =
      (-1 : R) ^ (i.val * j.val) • (gradedι g y * gradedι g x) + gradedι g (g.bracket x y) := by
  have hxy : ι g x * ι g y ∈ part g (i + j) :=
    part_mul_le i j (Submodule.mul_mem_mul (ι_mem_part hx) (ι_mem_part hy))
  have hyx : ι g y * ι g x ∈ part g (i + j) :=
    add_comm j i ▸ part_mul_le j i (Submodule.mul_mem_mul (ι_mem_part hy) (ι_mem_part hx))
  rw [gradedι_apply hx, gradedι_apply hy, gradedι_apply (g.bracket_mem i j x y hx hy),
    of_mul_of_part ⟨ι g x, ι_mem_part hx⟩ ⟨ι g y, ι_mem_part hy⟩ rfl hxy,
    of_mul_of_part ⟨ι g y, ι_mem_part hy⟩ ⟨ι g x, ι_mem_part hx⟩ (add_comm j i) hyx]
  simp only [← DirectSum.lof_eq_of R]
  rw [← map_smul, ← map_add]
  congr 1
  exact Subtype.ext (ι_mul_ι hx hy)

/-- Every element of `g` is the sum of an even and an odd element. -/
theorem exists_add_of_mem (x : L) : ∃ a ∈ g.part 0, ∃ b ∈ g.part 1, a + b = x := by
  have h : x ∈ g.part 0 ⊔ g.part 1 := by
    rw [g.isCompl.sup_eq_top]
    exact Submodule.mem_top
  exact Submodule.mem_sup.1 h

variable (g)

/-- The algebra map from `U(g)` to the direct sum of its parts that splits an element into its
even and odd components: an auxiliary construction for the grading of `U(g)`. -/
noncomputable def decomposeHom : UniversalEnveloping g →ₐ[R] ⨁ i : ZMod 2, part g i :=
  lift (g := g) (gradedι g) fun _ _ _ _ hx hy => gradedι_mul hx hy

variable {g}

/-- The splitting map sends the image of a homogeneous element to its degree. -/
theorem decomposeHom_ι {i : ZMod 2} {x : L} (hx : x ∈ g.part i) :
    decomposeHom g (ι g x) = DirectSum.of (fun i => part g i) i ⟨ι g x, ι_mem_part hx⟩ := by
  rw [decomposeHom, lift_ι, gradedι_apply hx]

/-- The splitting map sends an element of the part of degree `i` to that degree. -/
theorem decomposeHom_of_mem {i : ZMod 2} {u : UniversalEnveloping g} (hu : u ∈ part g i) :
    decomposeHom g u = DirectSum.of (fun i => part g i) i ⟨u, hu⟩ := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨l, hl, rfl, rfl⟩ := hu
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, map_one]
      rfl
    | cons p l ih =>
      have hp : p.2 ∈ g.part p.1 := hl p (by simp)
      have hl' : ∀ q ∈ l, q.2 ∈ g.part q.1 := fun q hq => hl q (by simp [hq])
      have h1 := ih hl'
      simp only [List.map_cons, List.prod_cons, map_mul]
      rw [h1, decomposeHom_ι hp]
      exact of_mul_of_part _ _ rfl _
  | zero =>
    rw [map_zero]
    exact (map_zero _).symm
  | add u v hu hv ihu ihv =>
    rw [map_add, ihu, ihv, ← map_add]
    rfl
  | smul r u hu ih =>
    rw [map_smul, ih, ← DirectSum.lof_eq_of R, ← map_smul]
    rfl

/-- The universal enveloping superalgebra is graded by its even and odd parts. -/
noncomputable instance part.gradedAlgebra : GradedAlgebra (part g) :=
  GradedAlgebra.ofAlgHom (part g) (decomposeHom g)
    (by
      apply hom_ext
      ext x
      obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_mem (g := g) x
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
        AlgHom.id_apply, map_add, decomposeHom_ι ha, decomposeHom_ι hb,
        DirectSum.coeAlgHom_of])
    (fun _ x => decomposeHom_of_mem x.2)

/-- An induction principle: a property that holds for the scalars and for the images of the
elements of `g`, and is preserved by sums and products, holds on all of `U(g)`. -/
theorem induction {C : UniversalEnveloping g → Prop}
    (algebraMap : ∀ r : R, C (algebraMap R (UniversalEnveloping g) r))
    (ι : ∀ x : L, C (ι g x)) (mul : ∀ a b, C a → C b → C (a * b))
    (add : ∀ a b, C a → C b → C (a + b)) (a : UniversalEnveloping g) : C a := by
  obtain ⟨t, rfl⟩ := RingQuot.mkAlgHom_surjective R (UniversalEnveloping.Rel g) a
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact algebraMap r
  | ι x => exact ι x
  | mul a b ha hb =>
    rw [map_mul]
    exact mul _ _ ha hb
  | add a b ha hb =>
    rw [map_add]
    exact add _ _ ha hb

/-- An element that commutes with the images of the homogeneous elements of `g` is central. -/
theorem commute_of_commute_ι {z : UniversalEnveloping g}
    (h : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → ι g x * z = z * ι g x)
    (u : UniversalEnveloping g) : u * z = z * u := by
  induction u using induction with
  | algebraMap r => exact Algebra.commutes r z
  | ι x =>
    obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_mem (g := g) x
    rw [map_add, add_mul, mul_add, h 0 a ha, h 1 b hb]
  | mul a b ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [add_mul, mul_add, ha, hb]

end UniversalEnveloping

end LieSuper
