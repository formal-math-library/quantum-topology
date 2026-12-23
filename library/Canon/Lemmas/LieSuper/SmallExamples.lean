/-
Small Lie superalgebras used as examples: purely even ones given by a bracket, the rotation
algebra, a purely odd plane, and a super line on which the even axis acts on the odd axis.
-/
import Canon.LieSuper.Form
import Canon.Lemmas.LieSuper.Enveloping
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Small Lie superalgebras

* `LieSuperalgebraB.Witness.ofBracket b hskew hjac`: the purely even Lie superalgebra given by an
  antisymmetric bilinear bracket `b` with the Jacobi identity.
* `LieSuperalgebraB.Witness.evenLine`: the abelian Lie algebra of dimension one over `ℚ`.
* `LieSuperalgebraB.Witness.rotation`: the Lie algebra of rotations of three-space, `ℚ³` with the
  cross product, and its invariant form `LieSuperalgebraB.Witness.dotForm`, the dot product.
* `LieSuperalgebraB.Witness.sum_pow_four_of_rotation_relations`: in an algebra with elements
  `a`, `b`, `c` that satisfy the relations of the rotation algebra, the fourth powers that
  polarize the square of `a² + b² + c²` add up to `6 C² + 2 C` for `C = a² + b² + c²`.
* `LieSuperalgebraB.Witness.oddPlane`: the abelian Lie superalgebra with even part zero and odd
  part `ℚ × ℚ`.
* `LieSuperalgebraB.Witness.evenPlane`: the abelian Lie algebra `ℚ × ℚ`.
* `LieSuperalgebraB.Witness.superLine`: the abelian Lie superalgebra on `ℚ × ℚ` with even part the
  first axis and odd part the second axis.
* `LieSuperalgebraB.Witness.twistedSuperLine`: the Lie superalgebra on `ℚ × ℚ` with even basis
  vector `h`, odd basis vector `q` and `[h, q] = q`.
* `LieSuperalgebraB.Witness.pairForm a b c d`: the bilinear form on `ℚ × ℚ` with a given matrix,
  and `LieSuperalgebraB.Witness.diagForm w`: the form `∑ᵢ wᵢ xᵢ yᵢ` on `ℚ³`.
* `LieSuperalgebraB.Witness.oddRescaledForm`: a form on `2 × 2` matrices, the supertrace form
  doubled on the antidiagonal part.
-/

namespace LieSuperalgebraB

namespace Witness

section Even

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- The parts of a purely even super vector space: everything in degree zero. -/
def evenPart : ZMod 2 → Submodule R L := fun i => if i = 0 then ⊤ else ⊥

/-- The even part of a purely even super vector space is everything. -/
theorem evenPart_zero : evenPart (R := R) (L := L) 0 = ⊤ :=
  if_pos rfl

/-- The odd part of a purely even super vector space is zero. -/
theorem evenPart_one : evenPart (R := R) (L := L) 1 = ⊥ :=
  if_neg (by decide)

/-- Every element of a purely even super vector space is even. -/
theorem mem_evenPart_zero (x : L) : x ∈ evenPart (R := R) (L := L) 0 := by
  rw [evenPart_zero]
  exact Submodule.mem_top

/-- The only odd element of a purely even super vector space is zero. -/
theorem eq_zero_of_mem_evenPart_one {x : L} (hx : x ∈ evenPart (R := R) (L := L) 1) : x = 0 := by
  rw [evenPart_one] at hx
  exact (Submodule.mem_bot R).1 hx

/-- The two parts of a purely even super vector space are complementary. -/
theorem isCompl_evenPart :
    IsCompl (evenPart (R := R) (L := L) 0) (evenPart (R := R) (L := L) 1) := by
  rw [evenPart_zero, evenPart_one]
  exact isCompl_top_bot

/-- An element of `ZMod 2` is `0` or `1`. -/
theorem zmod_two_cases (i : ZMod 2) : i = 0 ∨ i = 1 := by
  revert i
  decide

/-- The purely even Lie superalgebra given by an antisymmetric bilinear bracket that satisfies
the Jacobi identity: an ordinary Lie algebra, read as a Lie superalgebra. -/
def ofBracket (b : L →ₗ[R] L →ₗ[R] L) (hskew : ∀ x y, b x y = -b y x)
    (hjac : ∀ x y z, b x (b y z) + b z (b x y) + b y (b z x) = 0) : LieSuperalgebraB R L where
  part := evenPart
  isCompl := isCompl_evenPart
  bracket := b
  bracket_mem := by
    intro i j x y hx hy
    rcases zmod_two_cases i with rfl | rfl
    · rcases zmod_two_cases j with rfl | rfl
      · exact mem_evenPart_zero _
      · rw [eq_zero_of_mem_evenPart_one hy, map_zero]
        exact Submodule.zero_mem _
    · rw [eq_zero_of_mem_evenPart_one hx, map_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
  bracket_skew := by
    intro i j x y hx hy
    rcases zmod_two_cases i with rfl | rfl
    · rw [ZMod.val_zero, zero_mul, pow_zero, one_smul]
      exact hskew x y
    · rw [eq_zero_of_mem_evenPart_one hx, map_zero, LinearMap.zero_apply, map_zero, smul_zero,
        neg_zero]
  jacobi := by
    intro i j l x y z hx hy hz
    rcases zmod_two_cases i with rfl | rfl
    · rcases zmod_two_cases j with rfl | rfl
      · rcases zmod_two_cases l with rfl | rfl
        · simp only [ZMod.val_zero, mul_zero, pow_zero, one_smul]
          exact hjac x y z
        · rw [eq_zero_of_mem_evenPart_one hz]
          simp
      · rw [eq_zero_of_mem_evenPart_one hy]
        simp
    · rw [eq_zero_of_mem_evenPart_one hx]
      simp

end Even

/-- The abelian Lie algebra of dimension one over `ℚ`, as a purely even Lie superalgebra. -/
def evenLine : LieSuperalgebraB ℚ ℚ :=
  ofBracket 0 (fun _ _ => by simp) (fun _ _ _ => by simp)

/-- The bracket of the line is zero. -/
theorem evenLine_bracket : evenLine.bracket = 0 :=
  rfl

/-- Every element of the line is even. -/
theorem mem_evenLine_part_zero (x : ℚ) : x ∈ evenLine.part 0 :=
  mem_evenPart_zero x

/-- The Lie algebra of rotations of three-space: `ℚ³` with the cross product, as a purely even
Lie superalgebra. -/
def rotation : LieSuperalgebraB ℚ (Fin 3 → ℚ) :=
  ofBracket crossProduct (fun x y => (cross_anticomm x y).symm ▸ (neg_neg _).symm)
    (fun x y z => by
      have h := jacobi_cross x y z
      rw [← h]
      abel)

/-- The bracket of the rotation algebra is the cross product. -/
theorem rotation_bracket (x y : Fin 3 → ℚ) : rotation.bracket x y = crossProduct x y :=
  rfl

/-- The adjoint representation of the rotation algebra, extended to its universal enveloping
algebra: the algebra map to the operators on `ℚ³` under which `x` acts as the cross product with
`x`. -/
noncomputable def rotationAd :
    LieSuper.UniversalEnveloping rotation →ₐ[ℚ] Module.End ℚ (Fin 3 → ℚ) :=
  LieSuper.UniversalEnveloping.lift (g := rotation) crossProduct (by
    intro i j x y hx hy
    rcases zmod_two_cases i with rfl | rfl
    · rcases zmod_two_cases j with rfl | rfl
      · rw [ZMod.val_zero, zero_mul, pow_zero, one_smul]
        refine LinearMap.ext fun v => ?_
        simp only [Module.End.mul_apply, LinearMap.add_apply, rotation_bracket]
        rw [leibniz_cross, add_comm]
      · rw [eq_zero_of_mem_evenPart_one hy]
        simp
    · rw [eq_zero_of_mem_evenPart_one hx]
      simp)

/-- Under the adjoint representation the image of `x` in the enveloping algebra of the rotation
algebra acts as the cross product with `x`. -/
theorem rotationAd_ι (x : Fin 3 → ℚ) :
    rotationAd (LieSuper.UniversalEnveloping.ι rotation x) = crossProduct x := by
  rw [rotationAd, LieSuper.UniversalEnveloping.lift_ι]

/-- The third basis vector of the rotation algebra is not zero in the enveloping algebra. -/
theorem ι_rotation_ne_zero : LieSuper.UniversalEnveloping.ι rotation ![0, 0, 1] ≠ 0 := by
  intro h
  have h2 := rotationAd_ι ![0, 0, 1]
  rw [h, map_zero] at h2
  have h3 := congrArg (fun f : Module.End ℚ (Fin 3 → ℚ) => f ![1, 0, 0] 1) h2
  simp [cross_apply] at h3

section RotationRelations

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- Let `a`, `b`, `c` satisfy the relations of the rotation algebra, `[a, b] = c`, `[b, c] = a`,
`[c, a] = b`.  Then the sum of the four words in two `a` and two `b` other than `a² b²` and
`b² a²` is `2 a² b² + 2 b² a² + 2 a² + 2 b² - 3 c²`. -/
theorem mixed_products_of_rotation_relations (a b c : A) (hab : a * b = b * a + c)
    (hbc : b * c = c * b + a) (hca : c * a = a * c + b) :
    a * b * a * b + a * b * b * a + b * a * a * b + b * a * b * a =
      (2 : ℚ) • (a * a * b * b) + (2 : ℚ) • (b * b * a * a) + (2 : ℚ) • (a * a) +
        (2 : ℚ) • (b * b) - (3 : ℚ) • (c * c) := by
  have hba : b * a = a * b - c := by rw [hab]; abel
  have hcb : c * b = b * c - a := by rw [hbc]; abel
  have hba2 : ∀ w : A, b * (a * w) = a * (b * w) - c * w := by
    intro w
    rw [← mul_assoc, hba, sub_mul, mul_assoc]
  simp only [mul_assoc, mul_add, add_mul, mul_sub, sub_mul, hba, hcb, hca, hba2]
  module

/-- The sum of the fourth powers of `x + y` and `x - y` is twice the sum of the words of even
degree in `x` and in `y`. -/
theorem add_pow_four_add_sub_pow_four (x y : A) :
    (x + y) ^ 4 + (x - y) ^ 4 =
      (2 : ℚ) • (x ^ 4 + y ^ 4 + (x * x * y * y + y * y * x * x +
        (x * y * x * y + x * y * y * x + y * x * x * y + y * x * y * x))) := by
  simp only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
  module

/-- The parallelogram law: `(x + y)² + (x - y)² = 2 (x² + y²)`. -/
theorem add_sq_add_sub_sq (x y : A) :
    (x + y) ^ 2 + (x - y) ^ 2 = (2 : ℚ) • (x ^ 2 + y ^ 2) := by
  simp only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul]
  module

/-- Let `a`, `b`, `c` satisfy the relations of the rotation algebra and let `C = a² + b² + c²`.
Then the sum of fourth powers that polarizes the square of `a² + b² + c²` in commuting
variables is `6 C² + 2 C`. -/
theorem sum_pow_four_of_rotation_relations (a b c : A) (hab : a * b = b * a + c)
    (hbc : b * c = c * b + a) (hca : c * a = a * c + b) :
    (2 : ℚ) • (a ^ 4 + b ^ 4 + c ^ 4) +
        ((a + b) ^ 4 + (a - b) ^ 4 + ((b + c) ^ 4 + (b - c) ^ 4) +
          ((c + a) ^ 4 + (c - a) ^ 4)) =
      (6 : ℚ) • ((a * a + b * b + c * c) * (a * a + b * b + c * c)) +
        (2 : ℚ) • (a * a + b * b + c * c) := by
  rw [add_pow_four_add_sub_pow_four a b, add_pow_four_add_sub_pow_four b c,
    add_pow_four_add_sub_pow_four c a, mixed_products_of_rotation_relations a b c hab hbc hca,
    mixed_products_of_rotation_relations b c a hbc hca hab,
    mixed_products_of_rotation_relations c a b hca hab hbc]
  simp only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_assoc]
  module

end RotationRelations

/-- The relations of the rotation algebra in its enveloping algebra: `x y = y x + x × y`. -/
theorem rotation_ι_mul_ι (x y : Fin 3 → ℚ) :
    LieSuper.UniversalEnveloping.ι rotation x * LieSuper.UniversalEnveloping.ι rotation y =
      LieSuper.UniversalEnveloping.ι rotation y * LieSuper.UniversalEnveloping.ι rotation x +
        LieSuper.UniversalEnveloping.ι rotation (crossProduct x y) := by
  have h := LieSuper.UniversalEnveloping.ι_mul_ι (g := rotation) (mem_evenPart_zero x)
    (mem_evenPart_zero y)
  rwa [ZMod.val_zero, zero_mul, pow_zero, one_smul, rotation_bracket] at h

/-- The relations between the images of the basis vectors of the rotation algebra in its
enveloping algebra: `e₀ e₁ = e₁ e₀ + e₂` and its cyclic permutations. -/
theorem rotation_ι_mul_ι_basis :
    LieSuper.UniversalEnveloping.ι rotation ![1, 0, 0] *
          LieSuper.UniversalEnveloping.ι rotation ![0, 1, 0] =
        LieSuper.UniversalEnveloping.ι rotation ![0, 1, 0] *
            LieSuper.UniversalEnveloping.ι rotation ![1, 0, 0] +
          LieSuper.UniversalEnveloping.ι rotation ![0, 0, 1] ∧
      LieSuper.UniversalEnveloping.ι rotation ![0, 1, 0] *
          LieSuper.UniversalEnveloping.ι rotation ![0, 0, 1] =
        LieSuper.UniversalEnveloping.ι rotation ![0, 0, 1] *
            LieSuper.UniversalEnveloping.ι rotation ![0, 1, 0] +
          LieSuper.UniversalEnveloping.ι rotation ![1, 0, 0] ∧
      LieSuper.UniversalEnveloping.ι rotation ![0, 0, 1] *
          LieSuper.UniversalEnveloping.ι rotation ![1, 0, 0] =
        LieSuper.UniversalEnveloping.ι rotation ![1, 0, 0] *
            LieSuper.UniversalEnveloping.ι rotation ![0, 0, 1] +
          LieSuper.UniversalEnveloping.ι rotation ![0, 1, 0] := by
  have e01 : crossProduct ![(1 : ℚ), 0, 0] ![0, 1, 0] = ![0, 0, 1] := by simp [cross_apply]
  have e12 : crossProduct ![(0 : ℚ), 1, 0] ![0, 0, 1] = ![1, 0, 0] := by simp [cross_apply]
  have e20 : crossProduct ![(0 : ℚ), 0, 1] ![1, 0, 0] = ![0, 1, 0] := by simp [cross_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [rotation_ι_mul_ι, e01]
  · rw [rotation_ι_mul_ι, e12]
  · rw [rotation_ι_mul_ι, e20]

/-- The Casimir element `e₀² + e₁² + e₂²` of the enveloping algebra of the rotation algebra is
not zero: in the adjoint representation it acts as `-2`. -/
theorem rotation_casimir_ne_zero :
    LieSuper.UniversalEnveloping.ι rotation ![1, 0, 0] *
          LieSuper.UniversalEnveloping.ι rotation ![1, 0, 0] +
        LieSuper.UniversalEnveloping.ι rotation ![0, 1, 0] *
          LieSuper.UniversalEnveloping.ι rotation ![0, 1, 0] +
        LieSuper.UniversalEnveloping.ι rotation ![0, 0, 1] *
          LieSuper.UniversalEnveloping.ι rotation ![0, 0, 1] ≠ 0 := by
  intro h
  have h2 := congrArg rotationAd h
  rw [map_add, map_add, map_mul, map_mul, map_mul, rotationAd_ι, rotationAd_ι, rotationAd_ι,
    map_zero] at h2
  have h3 := congrArg (fun f : Module.End ℚ (Fin 3 → ℚ) => f ![1, 0, 0] 0) h2
  simp [cross_apply] at h3

/-- The dot product on `ℚ³`, as a bilinear form. -/
def dotForm : LinearMap.BilinForm ℚ (Fin 3 → ℚ) :=
  dotProductBilin ℚ ℚ

/-- The value of the dot product form. -/
theorem dotForm_apply (x y : Fin 3 → ℚ) : dotForm x y = x ⬝ᵥ y :=
  rfl

/-- The abelian Lie superalgebra whose even part is zero and whose odd part is `ℚ × ℚ`. -/
def oddPlane : LieSuperalgebraB ℚ (ℚ × ℚ) where
  part := fun i => if i = 0 then ⊥ else ⊤
  isCompl := by
    rw [if_pos rfl, if_neg (by decide)]
    exact isCompl_bot_top
  bracket := 0
  bracket_mem := fun _ _ _ _ _ _ => Submodule.zero_mem _
  bracket_skew := fun _ _ _ _ _ _ => by simp
  jacobi := fun _ _ _ _ _ _ _ _ _ => by simp

/-- Every element of the odd plane is odd. -/
theorem mem_oddPlane_part_one (x : ℚ × ℚ) : x ∈ oddPlane.part 1 := by
  change x ∈ (if (1 : ZMod 2) = 0 then (⊥ : Submodule ℚ (ℚ × ℚ)) else ⊤)
  rw [if_neg (by decide)]
  exact Submodule.mem_top

/-- The bracket of the odd plane is zero. -/
theorem oddPlane_bracket : oddPlane.bracket = 0 :=
  rfl

/-- The abelian Lie algebra of dimension two over `ℚ`, as a purely even Lie superalgebra. -/
def evenPlane : LieSuperalgebraB ℚ (ℚ × ℚ) :=
  ofBracket 0 (fun _ _ => by simp) (fun _ _ _ => by simp)

/-- The abelian Lie superalgebra on `ℚ × ℚ` whose even part is the first axis and whose odd part
is the second axis. -/
def superLine : LieSuperalgebraB ℚ (ℚ × ℚ) where
  part := fun i =>
    if i = 0 then LinearMap.range (LinearMap.inl ℚ ℚ ℚ) else LinearMap.range (LinearMap.inr ℚ ℚ ℚ)
  isCompl := by
    rw [if_pos rfl, if_neg (by decide)]
    exact LinearMap.isCompl_range_inl_inr
  bracket := 0
  bracket_mem := fun _ _ _ _ _ _ => Submodule.zero_mem _
  bracket_skew := fun _ _ _ _ _ _ => by simp
  jacobi := fun _ _ _ _ _ _ _ _ _ => by simp

/-- The even elements of the super line are those with second coordinate zero. -/
theorem mem_superLine_part_zero {x : ℚ × ℚ} : x ∈ superLine.part 0 ↔ x.2 = 0 := by
  change x ∈ (if (0 : ZMod 2) = 0 then LinearMap.range (LinearMap.inl ℚ ℚ ℚ)
    else LinearMap.range (LinearMap.inr ℚ ℚ ℚ)) ↔ _
  rw [if_pos rfl, LinearMap.range_inl, LinearMap.mem_ker]
  rfl

/-- The odd elements of the super line are those with first coordinate zero. -/
theorem mem_superLine_part_one {x : ℚ × ℚ} : x ∈ superLine.part 1 ↔ x.1 = 0 := by
  change x ∈ (if (1 : ZMod 2) = 0 then LinearMap.range (LinearMap.inl ℚ ℚ ℚ)
    else LinearMap.range (LinearMap.inr ℚ ℚ ℚ)) ↔ _
  rw [if_neg (by decide), LinearMap.range_inr, LinearMap.mem_ker]
  rfl

/-- The bracket `[(a, b), (c, d)] = (0, a d - c b)` on `ℚ × ℚ`. -/
def twistedBracket : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ →ₗ[ℚ] ℚ × ℚ :=
  LinearMap.mk₂ ℚ (fun x y => ((0 : ℚ), x.1 * y.2 - y.1 * x.2))
    (fun x x' y => by
      simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, add_zero, Prod.mk.injEq, true_and]
      ring)
    (fun r x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.smul_mk, mul_zero,
        Prod.mk.injEq, true_and]
      ring)
    (fun x y y' => by
      simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, add_zero, Prod.mk.injEq, true_and]
      ring)
    (fun r x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.smul_mk, mul_zero,
        Prod.mk.injEq, true_and]
      ring)

/-- The value of the twisted bracket. -/
theorem twistedBracket_apply (x y : ℚ × ℚ) :
    twistedBracket x y = ((0 : ℚ), x.1 * y.2 - y.1 * x.2) :=
  rfl

/-- The Lie superalgebra on `ℚ × ℚ` with even part the first axis, spanned by `h = (1, 0)`, and
odd part the second axis, spanned by `q = (0, 1)`, in which the even axis acts on the odd axis by
scaling: `[h, q] = q`, `[q, h] = -q` and `[h, h] = [q, q] = 0`. -/
def twistedSuperLine : LieSuperalgebraB ℚ (ℚ × ℚ) where
  part := superLine.part
  isCompl := superLine.isCompl
  bracket := twistedBracket
  bracket_mem := by
    intro i j x y hx hy
    rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl
    · rw [mem_superLine_part_zero] at hx hy
      rw [twistedBracket_apply, hx, hy, mul_zero, mul_zero, sub_zero]
      exact Submodule.zero_mem _
    · exact mem_superLine_part_one.2 rfl
    · exact mem_superLine_part_one.2 rfl
    · rw [mem_superLine_part_one] at hx hy
      rw [twistedBracket_apply, hx, hy, zero_mul, zero_mul, sub_zero]
      exact Submodule.zero_mem _
  bracket_skew := by
    intro i j x y hx hy
    rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl
    · simp only [ZMod.val_zero, mul_zero, pow_zero, one_smul, twistedBracket_apply, Prod.neg_mk,
        neg_zero, neg_sub]
    · simp only [ZMod.val_zero, zero_mul, pow_zero, one_smul, twistedBracket_apply, Prod.neg_mk,
        neg_zero, neg_sub]
    · simp only [ZMod.val_zero, mul_zero, pow_zero, one_smul, twistedBracket_apply, Prod.neg_mk,
        neg_zero, neg_sub]
    · rw [mem_superLine_part_one] at hx hy
      simp [twistedBracket_apply, hx, hy]
  jacobi := by
    intro i j l x y z hx hy hz
    rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl <;>
      rcases zmod_two_cases l with rfl | rfl <;>
      simp only [mem_superLine_part_zero, mem_superLine_part_one] at hx hy hz <;>
      simp [twistedBracket_apply, hx, hy, hz, ZMod.val_one] <;> ring

/-- The bracket of the twisted super line. -/
theorem twistedSuperLine_bracket (x y : ℚ × ℚ) :
    twistedSuperLine.bracket x y = ((0 : ℚ), x.1 * y.2 - y.1 * x.2) :=
  rfl

/-- The even elements of the twisted super line are those with second coordinate zero. -/
theorem mem_twistedSuperLine_part_zero {x : ℚ × ℚ} : x ∈ twistedSuperLine.part 0 ↔ x.2 = 0 :=
  mem_superLine_part_zero

/-- The odd elements of the twisted super line are those with first coordinate zero. -/
theorem mem_twistedSuperLine_part_one {x : ℚ × ℚ} : x ∈ twistedSuperLine.part 1 ↔ x.1 = 0 :=
  mem_superLine_part_one

/-- The bilinear form on `ℚ × ℚ` with the matrix `(a b; c d)` in the standard basis. -/
def pairForm (a b c d : ℚ) : LinearMap.BilinForm ℚ (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => a * (x.1 * y.1) + b * (x.1 * y.2) + c * (x.2 * y.1) + d * (x.2 * y.2))
    (fun x x' y => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun r x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun r x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- The value of the form with the matrix `(a b; c d)`. -/
theorem pairForm_apply (a b c d : ℚ) (x y : ℚ × ℚ) :
    pairForm a b c d x y =
      a * (x.1 * y.1) + b * (x.1 * y.2) + c * (x.2 * y.1) + d * (x.2 * y.2) :=
  rfl

/-- The form with the matrix `(a b; c d)` is non-degenerate when `a d - b c ≠ 0`. -/
theorem pairForm_nondegenerate {a b c d : ℚ} (h : a * d - b * c ≠ 0) :
    (pairForm a b c d).Nondegenerate := by
  constructor
  · intro x hx
    have h1 := hx (1, 0)
    have h2 := hx (0, 1)
    simp only [pairForm_apply, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    have e1 : (a * d - b * c) * x.1 = 0 := by linear_combination d * h1 - c * h2
    have e2 : (a * d - b * c) * x.2 = 0 := by linear_combination a * h2 - b * h1
    exact Prod.ext ((mul_eq_zero.1 e1).resolve_left h) ((mul_eq_zero.1 e2).resolve_left h)
  · intro y hy
    have h1 := hy (1, 0)
    have h2 := hy (0, 1)
    simp only [pairForm_apply, one_mul, zero_mul] at h1 h2
    have e1 : (a * d - b * c) * y.1 = 0 := by linear_combination d * h1 - b * h2
    have e2 : (a * d - b * c) * y.2 = 0 := by linear_combination a * h2 - c * h1
    exact Prod.ext ((mul_eq_zero.1 e1).resolve_left h) ((mul_eq_zero.1 e2).resolve_left h)

/-- The bilinear form `(x, y) ↦ ∑ᵢ wᵢ xᵢ yᵢ` on `ℚ³`. -/
def diagForm (w : Fin 3 → ℚ) : LinearMap.BilinForm ℚ (Fin 3 → ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => w 0 * (x 0 * y 0) + w 1 * (x 1 * y 1) + w 2 * (x 2 * y 2))
    (fun x x' y => by simp only [Pi.add_apply]; ring)
    (fun r x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Pi.add_apply]; ring)
    (fun r x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The value of the form with weights `w`. -/
theorem diagForm_apply (w x y : Fin 3 → ℚ) :
    diagForm w x y = w 0 * (x 0 * y 0) + w 1 * (x 1 * y 1) + w 2 * (x 2 * y 2) :=
  rfl

/-- The form on `gl(1|1)` that is the supertrace form on the even part and twice the supertrace
form on the odd part. -/
def oddRescaledForm : LinearMap.BilinForm ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  LinearMap.mk₂ ℚ
    (fun x y => x 0 0 * y 0 0 + 2 * x 0 1 * y 1 0 - 2 * x 1 0 * y 0 1 - x 1 1 * y 1 1)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

end Witness

end LieSuperalgebraB
