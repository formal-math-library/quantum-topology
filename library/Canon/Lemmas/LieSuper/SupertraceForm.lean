/-
The supertrace form on a Lie superalgebra of matrices.
-/
import Canon.Lemmas.LieSuper.OfSubmodule
import Canon.LieSuper.Form

/-!
# The supertrace form of a Lie superalgebra of matrices

A graded space `S` of matrices over a super vector space that is closed under the supercommutator
is a Lie superalgebra, `LieSuperalgebraB.ofSubmodule`.  It carries the bilinear form
`(X, Y) ↦ sTr (X Y)`, the supertrace form, which is even, supersymmetric and invariant.

## Main definitions

* `LieSuperalgebraB.supertraceFormOn ε S`: the supertrace form on the space `S` of matrices.

## Main results

* `Matrix.supertrace_superCommutator_mul`: `sTr ([X, Y] Z) = sTr (X [Y, Z])` for homogeneous
  matrices.
* `LieSuperalgebraB.isInvariantForm_of_forall_mem_part`: invariance of a bilinear form may be
  checked on homogeneous elements.
* `LieSuperalgebraB.ofSubmodule_isEvenForm_supertraceFormOn`,
  `LieSuperalgebraB.ofSubmodule_isSupersymmetricForm_supertraceFormOn`,
  `LieSuperalgebraB.ofSubmodule_isInvariantForm_supertraceFormOn`: the three properties of the
  supertrace form.
-/

namespace Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ZMod 2)

/-- The supertrace form is invariant under the supercommutator of matrices:
`sTr ([X, Y] Z) = sTr (X [Y, Z])` for homogeneous matrices `X`, `Y`, `Z`. -/
theorem supertrace_superCommutator_mul {i j k : ZMod 2} {X Y Z : Matrix ι ι R}
    (hX : X ∈ parityPart ε i) (hY : Y ∈ parityPart ε j) (hZ : Z ∈ parityPart ε k) :
    supertrace ε (LieSuper.superCommutator (parityPart (R := R) ε) X Y * Z) =
      supertrace ε (X * LieSuper.superCommutator (parityPart (R := R) ε) Y Z) := by
  have hsign : (-1 : R) ^ (i.val * j.val) * (-1 : R) ^ (j.val * (i + k).val) =
      (-1 : R) ^ (j.val * k.val) := by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one k with rfl | rfl <;> simp [ZMod.val_one, h11]
  rw [LieSuper.superCommutator_of_mem hX hY, LieSuper.superCommutator_of_mem hY hZ, sub_mul,
    mul_sub, map_sub, map_sub, smul_mul_assoc, mul_smul_comm, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, Matrix.mul_assoc Y X Z,
    supertrace_mul_comm ε hY (mul_mem_parityPart ε i k X Z hX hZ), ← mul_assoc, hsign,
    Matrix.mul_assoc, Matrix.mul_assoc]

end Matrix

namespace LieSuperalgebraB

open Matrix

variable {R : Type*} [CommRing R]

/-- A bilinear form on a Lie superalgebra is invariant as soon as `B [x, y] z = B x [y, z]` for
homogeneous `x`, `y`, `z`. -/
theorem isInvariantForm_of_forall_mem_part {L : Type*} [AddCommGroup L] [Module R L]
    (g : LieSuperalgebraB R L) (B : LinearMap.BilinForm R L)
    (h : ∀ (i j k : ZMod 2) (x y z : L), x ∈ g.part i → y ∈ g.part j → z ∈ g.part k →
      B (g.bracket x y) z = B x (g.bracket y z)) : g.IsInvariantForm B := by
  have hsplit : ∀ x : L, ∃ a ∈ g.part 0, ∃ b ∈ g.part 1, a + b = x := fun x =>
    Submodule.mem_sup.1 (by rw [g.isCompl.sup_eq_top]; exact Submodule.mem_top)
  intro x y z
  obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := hsplit x
  obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := hsplit y
  obtain ⟨z₀, hz₀, z₁, hz₁, rfl⟩ := hsplit z
  simp only [map_add, LinearMap.add_apply]
  rw [h 0 0 0 x₀ y₀ z₀ hx₀ hy₀ hz₀, h 0 0 1 x₀ y₀ z₁ hx₀ hy₀ hz₁, h 0 1 0 x₀ y₁ z₀ hx₀ hy₁ hz₀,
    h 0 1 1 x₀ y₁ z₁ hx₀ hy₁ hz₁, h 1 0 0 x₁ y₀ z₀ hx₁ hy₀ hz₀, h 1 0 1 x₁ y₀ z₁ hx₁ hy₀ hz₁,
    h 1 1 0 x₁ y₁ z₀ hx₁ hy₁ hz₀, h 1 1 1 x₁ y₁ z₁ hx₁ hy₁ hz₁]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ZMod 2) (S : Submodule R (Matrix ι ι R))

/-- The supertrace form `(X, Y) ↦ sTr (X Y)` on a space of matrices over a super vector space
whose basis vectors have the degrees `ε`. -/
noncomputable def supertraceFormOn : LinearMap.BilinForm R S :=
  ((LinearMap.mul R (Matrix ι ι R)).compr₂ (supertrace ε)).domRestrict₁₂ S S

/-- The value of the supertrace form: the supertrace of the product. -/
theorem supertraceFormOn_apply (X Y : S) :
    supertraceFormOn ε S X Y = supertrace ε ((X : Matrix ι ι R) * (Y : Matrix ι ι R)) :=
  rfl

variable (hcl : ∀ x ∈ S, ∀ y ∈ S, LieSuper.superCommutator (parityPart (R := R) ε) x y ∈ S)
  (hgr : S ≤ (S ⊓ parityPart (R := R) ε 0) ⊔ (S ⊓ parityPart (R := R) ε 1))

/-- On a Lie superalgebra of matrices the supertrace form is even: the product of an even and
an odd matrix is odd, and an odd matrix has supertrace zero. -/
theorem ofSubmodule_isEvenForm_supertraceFormOn :
    (ofSubmodule (parityPart (R := R) ε) S hcl hgr).IsEvenForm (supertraceFormOn ε S) := by
  intro x hx y hy
  refine ⟨supertrace_of_mem_parityPart_one ε ?_, supertrace_of_mem_parityPart_one ε ?_⟩
  · simpa using mul_mem_parityPart ε 0 1 _ _ hx hy
  · simpa using mul_mem_parityPart ε 1 0 _ _ hy hx

/-- On a Lie superalgebra of matrices the supertrace form is supersymmetric. -/
theorem ofSubmodule_isSupersymmetricForm_supertraceFormOn :
    (ofSubmodule (parityPart (R := R) ε) S hcl hgr).IsSupersymmetricForm
      (supertraceFormOn ε S) :=
  fun _ _ _ _ hx hy => supertrace_mul_comm ε hx hy

/-- On a Lie superalgebra of matrices the supertrace form is invariant. -/
theorem ofSubmodule_isInvariantForm_supertraceFormOn :
    (ofSubmodule (parityPart (R := R) ε) S hcl hgr).IsInvariantForm (supertraceFormOn ε S) :=
  isInvariantForm_of_forall_mem_part _ _ fun _ _ _ _ _ _ hx hy hz =>
    supertrace_superCommutator_mul ε hx hy hz

end LieSuperalgebraB
