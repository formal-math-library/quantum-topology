/-
Values of the projections of the symmetric algebra of a Lie superalgebra, of the symmetrization
map and of the adjoint action.
-/
import Canon.LieSuper.SymmetricAlgebra
import Canon.Lemmas.LieSuper.Coproduct
import Canon.Lemmas.LieSuper.EnvelopingInduction
import Canon.Lemmas.LieSuper.SmallExamples
import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Lemmas on the symmetric algebra of a Lie superalgebra

## The algebra

* `SuperSymmetricAlgebra.ι_mul_ι`, `ι_mul_ι_of_even`, `ι_mul_ι_of_odd`: homogeneous elements of
  `g` commute in `S(g)` up to the Koszul sign.
* `SuperSymmetricAlgebra.ι_injective`: the canonical map `g → S(g)` is injective.
* `SuperSymmetricAlgebra.ι_mul_self_of_odd`: the square of an odd element of `g` is zero.
* `SuperSymmetricAlgebra.equivSymmetricAlgebra`, `equivExteriorAlgebra`: for a purely even `g` the
  algebra `S(g)` is the symmetric algebra of Mathlib, for a purely odd one the exterior algebra.
* `twistedSuperLine_ι_pow_mul_ι_ne_zero`: on the super line with an even basis vector `h` and an
  odd basis vector `q` the monomials `hⁿ q` of `S(g)` are not zero.

## The symmetrization map

* `symmetrization_one`, `symmetrization_ι`: `χ 1 = 1` and `χ x = x`.
* `symmetrization_ι_mul_ι`: `χ (x y) = (x y + (-1)^(|x| |y|) y x) / 2`.
* `symmetrization_ι_pow`: `χ (xⁿ) = xⁿ` for even `x`.
* `symmetrization_prod_eq_sum_perm`: `χ (y₀ ⋯ yₙ₋₁)` is the average of the products of the
  even elements `yᵢ` in `U(g)` over all orders; `symmetrization_prod` is the recursion on the
  first factor and `symmetrization_ι_mul_ι_mul_ι` the case of three factors.

## The adjoint action

* `adjointAction_one`, `adjointAction_ι`: `x · 1 = 0` and `x · y = [x, y]`.
* `adjointAction_ι_mul_ι`, `adjointAction_ι_mul_ι_leibniz`: the Leibniz rule with the Koszul sign
  on a product of two homogeneous elements of `g`.
* `mem_symmetricInvariants_iff`: an element is invariant if every `x ∈ g` annihilates it.
* `adjointAction_ι_mul`, `adjointAction_mul`: the adjoint action of a homogeneous `x ∈ g` is a
  derivation in the graded sense, `x · (a b) = (x · a) b + (-1)^(|x| |a|) a (x · b)`.
* `adjointAction_mem_part`: a homogeneous `x ∈ g` of degree `p` raises the degree by `p`.
* `mul_mem_symmetricInvariants`: the invariants are closed under products.
* `adjointAction_mul_of_even`: for a purely even `g` the adjoint action is a derivation.
* `symmetrization_adjointAction_of_even`: for a purely even `g` the symmetrization map is a map
  of `g`-modules, `χ (x · u) = x χ(u) - χ(u) x`.
* `symmetrization_mem_center_of_even`: for a purely even `g` the symmetrization map sends the
  invariants of `S(g)` into the centre of `U(g)`.
* `rotation_symmetrization_casimir_sq`: on the rotation algebra the symmetrization map sends
  the square of the Casimir element to `C² + C / 3`.
-/

namespace LieSuper

namespace SuperSymmetricAlgebra

open scoped TensorProduct

variable {R : Type*} {L : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup L] [Module R L]
  {g : LieSuperalgebraB R L}

/-- In the symmetric algebra homogeneous elements of `g` commute up to the Koszul sign. -/
theorem ι_mul_ι {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i) (hy : y ∈ g.part j) :
    ι g x * ι g y = (-1 : R) ^ (i.val * j.val) • (ι g y * ι g x) := by
  exact UniversalEnveloping.ι_mul_ι_of_bracket_eq_zero (bracket_eq_zero g) hx hy

/-- An even element of `g` commutes with every homogeneous element of `g` in the symmetric
algebra. -/
theorem ι_mul_ι_of_even {j : ZMod 2} {x y : L} (hx : x ∈ g.part 0) (hy : y ∈ g.part j) :
    ι g x * ι g y = ι g y * ι g x := by
  have h := ι_mul_ι hx hy
  rwa [ZMod.val_zero, zero_mul, pow_zero, one_smul] at h

/-- Two odd elements of `g` anticommute in the symmetric algebra. -/
theorem ι_mul_ι_of_odd {x y : L} (hx : x ∈ g.part 1) (hy : y ∈ g.part 1) :
    ι g x * ι g y = -(ι g y * ι g x) := by
  have h := ι_mul_ι hx hy
  rwa [ZMod.val_one, mul_one, pow_one, neg_one_smul] at h

/-- The canonical map from `g` to its symmetric algebra is injective. -/
theorem ι_injective : Function.Injective (ι g) :=
  UniversalEnveloping.ι_injective_of_bracket_eq_zero (bracket_eq_zero g)

/-- An even element of `g` commutes with every element of `g` in the symmetric algebra. -/
theorem commute_ι_of_even {y : L} (hy : y ∈ g.part 0) (z : L) : Commute (ι g y) (ι g z) := by
  rw [← Submodule.projection_add_projection_eq_self g.isCompl z, map_add]
  exact (show Commute (ι g y) (ι g _) from
      ι_mul_ι_of_even hy (Submodule.projection_apply_mem g.isCompl z)).add_right
    (show Commute (ι g y) (ι g _) from
      ι_mul_ι_of_even hy (Submodule.projection_apply_mem g.isCompl.symm z))

/-- An even element of `g` is central in the symmetric algebra. -/
theorem commute_ι_of_even_left {y : L} (hy : y ∈ g.part 0) (a : SuperSymmetricAlgebra g) :
    Commute (ι g y) a := by
  induction a using UniversalEnveloping.induction_left with
  | one => exact Commute.one_right _
  | add u v hu hv => exact hu.add_right hv
  | smul r u hu => exact hu.smul_right r
  | ι_mul z u hu => exact (commute_ι_of_even hy z).mul_right hu

/-- For a purely even `g`, that is, for a Lie algebra, the symmetric algebra is commutative. -/
theorem mul_comm_of_even (h : ∀ x : L, x ∈ g.part 0) (a b : SuperSymmetricAlgebra g) :
    a * b = b * a := by
  change Commute a b
  induction a using UniversalEnveloping.induction_left with
  | one => exact Commute.one_left _
  | add u v hu hv => exact hu.add_left hv
  | smul r u hu => exact hu.smul_left r
  | ι_mul y u hu => exact (commute_ι_of_even_left (h y) b).mul_left hu

/-- For a purely even `g` the symmetric algebra is a commutative ring. -/
@[reducible]
noncomputable def commRingOfEven (h : ∀ x : L, x ∈ g.part 0) :
    CommRing (SuperSymmetricAlgebra g) :=
  { (inferInstance : Ring (SuperSymmetricAlgebra g)) with mul_comm := mul_comm_of_even h }

/-- For a purely even `g`, the algebra map from `S(g)` to the symmetric algebra of Mathlib that
is the canonical map on `g`. -/
noncomputable def toSymmetricAlgebra (h : ∀ x : L, x ∈ g.part 0) :
    SuperSymmetricAlgebra g →ₐ[R] SymmetricAlgebra R L :=
  UniversalEnveloping.lift (g := LieSuperalgebraB.abelian g.part g.isCompl)
    (SymmetricAlgebra.ι R L) (by
      intro i j x y hx hy
      have hcases : ∀ l : ZMod 2, l = 0 ∨ l = 1 := by decide
      have hb : (LieSuperalgebraB.abelian g.part g.isCompl).bracket x y = 0 := rfl
      rw [hb, map_zero, add_zero]
      rcases hcases i with rfl | rfl
      · rw [ZMod.val_zero, zero_mul, pow_zero, one_smul, mul_comm]
      · have hx0 : x = 0 := (Submodule.disjoint_def.1 g.isCompl.disjoint) x (h x) hx
        rw [hx0, map_zero, zero_mul, mul_zero, smul_zero])

/-- The map to the symmetric algebra of Mathlib is the canonical map on `g`. -/
theorem toSymmetricAlgebra_ι (h : ∀ x : L, x ∈ g.part 0) (x : L) :
    toSymmetricAlgebra h (ι g x) = SymmetricAlgebra.ι R L x :=
  UniversalEnveloping.lift_ι _ _ x

/-- For a purely even `g`, the algebra map from the symmetric algebra of Mathlib to `S(g)` that
is the canonical map on `g`. -/
noncomputable def ofSymmetricAlgebra (h : ∀ x : L, x ∈ g.part 0) :
    SymmetricAlgebra R L →ₐ[R] SuperSymmetricAlgebra g :=
  letI := commRingOfEven h
  SymmetricAlgebra.lift (ι g)

/-- The map from the symmetric algebra of Mathlib is the canonical map on `g`. -/
theorem ofSymmetricAlgebra_ι (h : ∀ x : L, x ∈ g.part 0) (x : L) :
    ofSymmetricAlgebra h (SymmetricAlgebra.ι R L x) = ι g x := by
  let _ := commRingOfEven h
  exact SymmetricAlgebra.lift_ι_apply (ι g) x

/-- For a purely even `g`, that is, for a Lie algebra, `S(g)` is the symmetric algebra of Mathlib:
the algebra isomorphism that is the canonical map on `g`. -/
noncomputable def equivSymmetricAlgebra (h : ∀ x : L, x ∈ g.part 0) :
    SuperSymmetricAlgebra g ≃ₐ[R] SymmetricAlgebra R L :=
  AlgEquiv.ofAlgHom (toSymmetricAlgebra h) (ofSymmetricAlgebra h)
    (by
      apply SymmetricAlgebra.algHom_ext
      ext x
      show toSymmetricAlgebra h (ofSymmetricAlgebra h (SymmetricAlgebra.ι R L x)) =
        SymmetricAlgebra.ι R L x
      rw [ofSymmetricAlgebra_ι, toSymmetricAlgebra_ι])
    (by
      apply UniversalEnveloping.hom_ext
      ext x
      show ofSymmetricAlgebra h (toSymmetricAlgebra h (ι g x)) = ι g x
      rw [toSymmetricAlgebra_ι, ofSymmetricAlgebra_ι])

/-- The isomorphism with the symmetric algebra of Mathlib is the canonical map on `g`. -/
theorem equivSymmetricAlgebra_ι (h : ∀ x : L, x ∈ g.part 0) (x : L) :
    equivSymmetricAlgebra h (ι g x) = SymmetricAlgebra.ι R L x :=
  toSymmetricAlgebra_ι h x

/-- For a purely even `g`, the isomorphism of `S(g)` with the symmetric algebra of Mathlib carries
the coproduct of `S(g)` to the coproduct of the bialgebra structure of Mathlib. -/
theorem map_equivSymmetricAlgebra_comul (h : ∀ x : L, x ∈ g.part 0)
    (u : SuperSymmetricAlgebra g) :
    TensorProduct.map (equivSymmetricAlgebra h).toLinearMap (equivSymmetricAlgebra h).toLinearMap
        (UniversalEnveloping.comul (LieSuperalgebraB.abelian g.part g.isCompl) u) =
      Coalgebra.comul (R := R) (equivSymmetricAlgebra h u) := by
  have hm : ∀ X t : SuperSymmetricAlgebra g ⊗[R] SuperSymmetricAlgebra g,
      TensorProduct.map (equivSymmetricAlgebra h).toLinearMap
          (equivSymmetricAlgebra h).toLinearMap (X * t) =
        TensorProduct.map (equivSymmetricAlgebra h).toLinearMap
            (equivSymmetricAlgebra h).toLinearMap X *
          TensorProduct.map (equivSymmetricAlgebra h).toLinearMap
            (equivSymmetricAlgebra h).toLinearMap t :=
    fun X t => map_mul (Algebra.TensorProduct.map (equivSymmetricAlgebra h).toAlgHom
      (equivSymmetricAlgebra h).toAlgHom) X t
  induction u using UniversalEnveloping.induction_left with
  | one =>
    rw [UniversalEnveloping.comul_one, TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply, map_one,
      Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | smul r a ha => rw [map_smul, map_smul, ha, map_smul, map_smul]
  | ι_mul y v hv =>
    have hy : y ∈ (LieSuperalgebraB.abelian g.part g.isCompl).part 0 := h y
    rw [UniversalEnveloping.comul_ι_mul_of_even hy, hm, hv, map_mul, Bialgebra.comul_mul,
      equivSymmetricAlgebra_ι, SymmetricAlgebra.comul_ι, map_add, TensorProduct.map_tmul,
      TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply, AlgEquiv.toLinearMap_apply,
      equivSymmetricAlgebra_ι, map_one]

/-- In the symmetric algebra the square of an odd element of `g` is zero: the relation gives
`2 x² = 0` and `2` is invertible. -/
theorem ι_mul_self_of_odd {x : L} (hx : x ∈ g.part 1) : ι g x * ι g x = 0 := by
  have h := ι_mul_ι_of_odd hx hx
  have h2 : (2 : R) • (ι g x * ι g x) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  have h3 := congrArg (fun a : SuperSymmetricAlgebra g => (⅟(2 : R)) • a) h2
  simpa only [smul_smul, invOf_mul_self, one_smul, smul_zero] using h3

/-- For a purely odd `g`, the algebra map from `S(g)` to the exterior algebra that is the
canonical map on `g`. -/
noncomputable def toExteriorAlgebra (h : ∀ x : L, x ∈ g.part 1) :
    SuperSymmetricAlgebra g →ₐ[R] ExteriorAlgebra R L :=
  UniversalEnveloping.lift (g := LieSuperalgebraB.abelian g.part g.isCompl)
    (ExteriorAlgebra.ι R) (by
      intro i j x y hx hy
      have hcases : ∀ l : ZMod 2, l = 0 ∨ l = 1 := by decide
      have hb : (LieSuperalgebraB.abelian g.part g.isCompl).bracket x y = 0 := rfl
      rw [hb, map_zero, add_zero]
      rcases hcases i with rfl | rfl
      · have hx0 : x = 0 := (Submodule.disjoint_def.1 g.isCompl.disjoint) x hx (h x)
        rw [hx0, map_zero, zero_mul, mul_zero, smul_zero]
      · rcases hcases j with rfl | rfl
        · have hy0 : y = 0 := (Submodule.disjoint_def.1 g.isCompl.disjoint) y hy (h y)
          rw [hy0, map_zero, zero_mul, mul_zero, smul_zero]
        · rw [ZMod.val_one, mul_one, pow_one, neg_one_smul, eq_neg_iff_add_eq_zero]
          exact ExteriorAlgebra.ι_add_mul_swap x y)

/-- The map to the exterior algebra is the canonical map on `g`. -/
theorem toExteriorAlgebra_ι (h : ∀ x : L, x ∈ g.part 1) (x : L) :
    toExteriorAlgebra h (ι g x) = ExteriorAlgebra.ι R x :=
  UniversalEnveloping.lift_ι _ _ x

/-- For a purely odd `g`, the algebra map from the exterior algebra to `S(g)` that is the
canonical map on `g`. -/
noncomputable def ofExteriorAlgebra (h : ∀ x : L, x ∈ g.part 1) :
    ExteriorAlgebra R L →ₐ[R] SuperSymmetricAlgebra g :=
  ExteriorAlgebra.lift R ⟨ι g, fun x => ι_mul_self_of_odd (h x)⟩

/-- The map from the exterior algebra is the canonical map on `g`. -/
theorem ofExteriorAlgebra_ι (h : ∀ x : L, x ∈ g.part 1) (x : L) :
    ofExteriorAlgebra h (ExteriorAlgebra.ι R x) = ι g x :=
  ExteriorAlgebra.lift_ι_apply R _ _ x

/-- For a purely odd `g`, `S(g)` is the exterior algebra of the underlying module: the algebra
isomorphism that is the canonical map on `g`. -/
noncomputable def equivExteriorAlgebra (h : ∀ x : L, x ∈ g.part 1) :
    SuperSymmetricAlgebra g ≃ₐ[R] ExteriorAlgebra R L :=
  AlgEquiv.ofAlgHom (toExteriorAlgebra h) (ofExteriorAlgebra h)
    (by
      apply ExteriorAlgebra.hom_ext
      ext x
      show toExteriorAlgebra h (ofExteriorAlgebra h (ExteriorAlgebra.ι R x)) =
        ExteriorAlgebra.ι R x
      rw [ofExteriorAlgebra_ι, toExteriorAlgebra_ι])
    (by
      apply UniversalEnveloping.hom_ext
      ext x
      show ofExteriorAlgebra h (toExteriorAlgebra h (ι g x)) = ι g x
      rw [toExteriorAlgebra_ι, ofExteriorAlgebra_ι])

/-- The isomorphism with the exterior algebra is the canonical map on `g`. -/
theorem equivExteriorAlgebra_ι (h : ∀ x : L, x ∈ g.part 1) (x : L) :
    equivExteriorAlgebra h (ι g x) = ExteriorAlgebra.ι R x :=
  toExteriorAlgebra_ι h x

end SuperSymmetricAlgebra

section Symmetrization

open UniversalEnveloping SuperSymmetricAlgebra

variable {k : Type*} {L : Type*} [Field k] [CharZero k] [AddCommGroup L] [Module k L]
  {g : LieSuperalgebraB k L}

/-- The projection of `S(g)` onto `g` followed by the inclusion into `U(g)` vanishes at `1`. -/
theorem ι_linearPart_one :
    (UniversalEnveloping.ι g ∘ₗ linearPart g) 1 = 0 := by
  rw [LinearMap.comp_apply, linearPart_one, map_zero]

variable (g) in
/-- The symmetrization map sends the unit to the unit. -/
theorem symmetrization_one : symmetrization g 1 = 1 := by
  rw [symmetrization, byDegree_one, LinearMap.smul_apply, convPow_zero_one]
  simp

/-- The symmetrization map is the canonical map on `g`. -/
theorem symmetrization_ι (x : L) :
    symmetrization g (SuperSymmetricAlgebra.ι g x) = UniversalEnveloping.ι g x := by
  rw [symmetrization, byDegree_ι, LinearMap.smul_apply, convPow_one_ι ι_linearPart_one,
    LinearMap.comp_apply, linearPart_ι]
  simp

/-- The symmetrization map on a product of two homogeneous elements of `g` is half the sum of the
two products in `U(g)`, the second with the Koszul sign. -/
theorem symmetrization_ι_mul_ι {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i)
    (hy : y ∈ g.part j) :
    symmetrization g (SuperSymmetricAlgebra.ι g x * SuperSymmetricAlgebra.ι g y) =
      (2 : k)⁻¹ • (UniversalEnveloping.ι g x * UniversalEnveloping.ι g y +
        (-1 : k) ^ (i.val * j.val) • (UniversalEnveloping.ι g y * UniversalEnveloping.ι g x)) := by
  have hx' : x ∈ (LieSuperalgebraB.abelian g.part g.isCompl).part i := hx
  have hy' : y ∈ (LieSuperalgebraB.abelian g.part g.isCompl).part j := hy
  rw [symmetrization, byDegree_ι_mul_ι, LinearMap.smul_apply,
    convPow_two_ι_mul_ι ι_linearPart_one hx' hy']
  simp only [LinearMap.comp_apply, linearPart_ι]
  norm_num [Nat.factorial]

/-- The `n`-fold convolution power of `S(g) → g → U(g)` sends the `n`-th power of an even element
`x` to `n! xⁿ`. -/
theorem convPow_ι_linearPart_ι_pow {x : L} (hx : x ∈ g.part 0) (n : ℕ) :
    convPow (LieSuperalgebraB.abelian g.part g.isCompl)
        (UniversalEnveloping.ι g ∘ₗ linearPart g) n (SuperSymmetricAlgebra.ι g x ^ n) =
      n.factorial • UniversalEnveloping.ι g x ^ n := by
  have hx' : x ∈ (LieSuperalgebraB.abelian g.part g.isCompl).part 0 := hx
  have h := convPow_ι_pow_self (g := LieSuperalgebraB.abelian g.part g.isCompl)
    (f := UniversalEnveloping.ι g ∘ₗ linearPart g) ι_linearPart_one hx'
    (fun m => by rw [LinearMap.comp_apply, linearPart_ι_pow, map_zero]) n
  rwa [LinearMap.comp_apply, linearPart_ι] at h

/-- The symmetrization map sends the `n`-th power of an even element of `g` to its `n`-th power
in `U(g)`. -/
theorem symmetrization_ι_pow {x : L} (hx : x ∈ g.part 0) (n : ℕ) :
    symmetrization g (SuperSymmetricAlgebra.ι g x ^ n) = UniversalEnveloping.ι g x ^ n := by
  rw [symmetrization, byDegree_ι_pow, LinearMap.smul_apply, convPow_ι_linearPart_ι_pow hx,
    ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀, one_smul]
  exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)

end Symmetrization

section Invariants


open UniversalEnveloping SuperSymmetricAlgebra

variable {R : Type*} {L : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup L] [Module R L]
  {g : LieSuperalgebraB R L}

/-- The adjoint action annihilates the unit. -/
theorem adjointAction_one (x : L) : adjointAction g x 1 = 0 := by
  rw [adjointAction, convolve_one, LinearMap.comp_apply, LinearMap.comp_apply, linearPart_one,
    map_zero, map_zero, zero_mul]

/-- The adjoint action on `g` is the bracket. -/
theorem adjointAction_ι (x y : L) :
    adjointAction g x (SuperSymmetricAlgebra.ι g y) =
      SuperSymmetricAlgebra.ι g (g.bracket x y) := by
  rw [adjointAction, convolve_ι]
  simp only [LinearMap.comp_apply, linearPart_ι, linearPart_one, map_zero, zero_mul, add_zero,
    LinearMap.id_apply, mul_one]

/-- The adjoint action on a product of two homogeneous elements `y`, `z` of `g`:
`x · (y z) = [x, y] z + (-1)^(|y| |z|) [x, z] y`. -/
theorem adjointAction_ι_mul_ι (x : L) {j l : ZMod 2} {y z : L} (hy : y ∈ g.part j)
    (hz : z ∈ g.part l) :
    adjointAction g x (SuperSymmetricAlgebra.ι g y * SuperSymmetricAlgebra.ι g z) =
      SuperSymmetricAlgebra.ι g (g.bracket x y) * SuperSymmetricAlgebra.ι g z +
        (-1 : R) ^ (j.val * l.val) •
          (SuperSymmetricAlgebra.ι g (g.bracket x z) * SuperSymmetricAlgebra.ι g y) := by
  have hy' : y ∈ (LieSuperalgebraB.abelian g.part g.isCompl).part j := hy
  have hz' : z ∈ (LieSuperalgebraB.abelian g.part g.isCompl).part l := hz
  rw [adjointAction, convolve_ι_mul_ι _ _ hy' hz']
  simp only [LinearMap.comp_apply, linearPart_ι, linearPart_one, linearPart_ι_mul_ι, map_zero,
    zero_mul, add_zero, zero_add, LinearMap.id_apply]

/-- The adjoint action on a product of two homogeneous elements of `g`, for homogeneous `x`, is
the Leibniz rule with the Koszul sign: `x · (y z) = [x, y] z + (-1)^(|x| |y|) y [x, z]`. -/
theorem adjointAction_ι_mul_ι_leibniz {i j l : ZMod 2} {x y z : L} (hx : x ∈ g.part i)
    (hy : y ∈ g.part j) (hz : z ∈ g.part l) :
    adjointAction g x (SuperSymmetricAlgebra.ι g y * SuperSymmetricAlgebra.ι g z) =
      SuperSymmetricAlgebra.ι g (g.bracket x y) * SuperSymmetricAlgebra.ι g z +
        (-1 : R) ^ (i.val * j.val) •
          (SuperSymmetricAlgebra.ι g y * SuperSymmetricAlgebra.ι g (g.bracket x z)) := by
  rw [adjointAction_ι_mul_ι x hy hz,
    SuperSymmetricAlgebra.ι_mul_ι hy (g.bracket_mem i l x z hx hz), smul_smul, ← pow_add]
  have key : ∀ a b c : ZMod 2,
      Even (b.val * c.val) ↔ Even (a.val * b.val + b.val * (a + c).val) := by decide
  rw [neg_one_pow_congr (R := R) (key i j l)]

/-- The Leibniz rule for the adjoint action on a product with an even element `y` of `g` on the
left: `x · (y u) = [x, y] u + y (x · u)`. -/
theorem adjointAction_ι_mul_of_even (x : L) {y : L} (hy : y ∈ g.part 0)
    (u : SuperSymmetricAlgebra g) :
    adjointAction g x (SuperSymmetricAlgebra.ι g y * u) =
      SuperSymmetricAlgebra.ι g (g.bracket x y) * u +
        SuperSymmetricAlgebra.ι g y * adjointAction g x u := by
  have hy' : y ∈ (LieSuperalgebraB.abelian g.part g.isCompl).part 0 := hy
  have h1 : (SuperSymmetricAlgebra.ι g ∘ₗ g.bracket x ∘ₗ linearPart g) ∘ₗ
      LinearMap.mulLeft R (SuperSymmetricAlgebra.ι g y) =
        LinearMap.mulLeft R (SuperSymmetricAlgebra.ι g (g.bracket x y)) ∘ₗ
          (Algebra.linearMap R (SuperSymmetricAlgebra g) ∘ₗ
            (counit (LieSuperalgebraB.abelian g.part g.isCompl)).toLinearMap) := by
    ext v
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
      Algebra.linearMap_apply]
    rw [linearPart_ι_mul_eq_counit_smul, map_smul, map_smul, Algebra.smul_def]
    exact Algebra.commutes _ _
  have e1 : convolve (LieSuperalgebraB.abelian g.part g.isCompl)
      ((SuperSymmetricAlgebra.ι g ∘ₗ g.bracket x ∘ₗ linearPart g) ∘ₗ
        LinearMap.mulLeft R (SuperSymmetricAlgebra.ι g y)) LinearMap.id u =
      SuperSymmetricAlgebra.ι g (g.bracket x y) * u := by
    rw [h1, convolve_mulLeft_comp]
    exact congrArg _ (counit_convolve_id u)
  have e2 : convolve (LieSuperalgebraB.abelian g.part g.isCompl)
      (SuperSymmetricAlgebra.ι g ∘ₗ g.bracket x ∘ₗ linearPart g)
      (LinearMap.id ∘ₗ LinearMap.mulLeft R (SuperSymmetricAlgebra.ι g y)) u =
      SuperSymmetricAlgebra.ι g y * adjointAction g x u := by
    rw [LinearMap.id_comp, ← LinearMap.comp_id (LinearMap.mulLeft R (SuperSymmetricAlgebra.ι g y)),
      convolve_comp_mulLeft_of_commute]
    · rfl
    · intro v
      exact SuperSymmetricAlgebra.commute_ι_of_even hy _
  rw [adjointAction, convolve_ι_mul_of_even _ _ hy']
  exact congrArg₂ (· + ·) e1 e2

/-- For a purely even `g`, that is, for a Lie algebra, the adjoint action of `x ∈ g` on the
symmetric algebra is a derivation: `x · (a b) = (x · a) b + a (x · b)`. -/
theorem adjointAction_mul_of_even (h : ∀ y : L, y ∈ g.part 0) (x : L)
    (a b : SuperSymmetricAlgebra g) :
    adjointAction g x (a * b) = adjointAction g x a * b + a * adjointAction g x b := by
  induction a using UniversalEnveloping.induction_left with
  | one => rw [one_mul, adjointAction_one, zero_mul, zero_add, one_mul]
  | add u v hu hv => rw [add_mul, map_add, hu, hv, map_add, add_mul, add_mul]; abel
  | smul r u hu => rw [smul_mul_assoc, map_smul, hu, map_smul, smul_add, smul_mul_assoc,
      smul_mul_assoc]
  | ι_mul y u hu =>
    rw [mul_assoc, adjointAction_ι_mul_of_even x (h y), hu, adjointAction_ι_mul_of_even x (h y),
      add_mul, mul_add, mul_assoc, mul_assoc, mul_assoc, add_assoc]

/-- An element of the symmetric algebra is invariant if and only if the adjoint action of every
element of `g` annihilates it. -/
theorem mem_symmetricInvariants_iff (u : SuperSymmetricAlgebra g) :
    u ∈ symmetricInvariants g ↔ ∀ x : L, adjointAction g x u = 0 := by
  simp [symmetricInvariants, Submodule.mem_iInf]

/-- The unit of the symmetric algebra is invariant. -/
theorem one_mem_symmetricInvariants : (1 : SuperSymmetricAlgebra g) ∈ symmetricInvariants g :=
  (mem_symmetricInvariants_iff 1).2 adjointAction_one

/-- When the bracket of `g` is zero, the adjoint action on the symmetric algebra is zero. -/
theorem adjointAction_eq_zero_of_bracket_eq_zero (hg : g.bracket = 0) (x : L) :
    adjointAction g x = 0 := by
  rw [adjointAction, hg, LinearMap.zero_apply, LinearMap.zero_comp, LinearMap.comp_zero]
  ext v
  rw [convolve_apply, TensorProduct.map_zero_left, LinearMap.zero_apply, map_zero,
    LinearMap.zero_apply]

/-- When the bracket of `g` is zero, every element of the symmetric algebra is invariant. -/
theorem symmetricInvariants_eq_top_of_bracket_eq_zero (hg : g.bracket = 0) :
    symmetricInvariants g = ⊤ := by
  refine eq_top_iff.2 fun u _ => (mem_symmetricInvariants_iff u).2 fun x => ?_
  rw [adjointAction_eq_zero_of_bracket_eq_zero hg, LinearMap.zero_apply]

end Invariants

section SuperInvariants

open UniversalEnveloping SuperSymmetricAlgebra

open scoped TensorProduct

variable {R : Type*} {L : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup L] [Module R L]
  {g : LieSuperalgebraB R L}

omit [Invertible (2 : R)] in
/-- The Koszul signs of moving `y` past an element of degree `i` and then past one of degree
`p + i` multiply to the sign of moving `y` past an element of degree `p`. -/
theorem neg_one_pow_mul_neg_one_pow_add (p i j : ZMod 2) :
    (-1 : R) ^ (j.val * i.val) * (-1 : R) ^ ((p + i).val * j.val) = (-1 : R) ^ (p.val * j.val) := by
  have h : ∀ p i j : ZMod 2, (j.val * i.val + (p + i).val * j.val) % 2 = (p.val * j.val) % 2 := by
    decide
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

/-- The Leibniz rule for the adjoint action of a homogeneous `x ∈ g` on a product with a
homogeneous element `y` of `g` on the left:
`x · (y u) = [x, y] u + (-1)^(|x| |y|) y (x · u)`. -/
theorem adjointAction_ι_mul {p j : ZMod 2} {x y : L} (hx : x ∈ g.part p) (hy : y ∈ g.part j)
    (u : SuperSymmetricAlgebra g) :
    adjointAction g x (SuperSymmetricAlgebra.ι g y * u) =
      SuperSymmetricAlgebra.ι g (g.bracket x y) * u +
        (-1 : R) ^ (p.val * j.val) •
          (SuperSymmetricAlgebra.ι g y * adjointAction g x u) := by
  have hy' : y ∈ (LieSuperalgebraB.abelian g.part g.isCompl).part j := hy
  have key : ∀ t : SuperSymmetricAlgebra g ⊗[R] SuperSymmetricAlgebra g,
      LinearMap.mul' R (SuperSymmetricAlgebra g)
        (TensorProduct.map (SuperSymmetricAlgebra.ι g ∘ₗ g.bracket x ∘ₗ linearPart g)
          LinearMap.id
          ((GradedTensorProduct.of R (part (LieSuperalgebraB.abelian g.part g.isCompl))
              (part (LieSuperalgebraB.abelian g.part g.isCompl))).symm
            (comulAlgHom (LieSuperalgebraB.abelian g.part g.isCompl)
                (SuperSymmetricAlgebra.ι g y) *
              GradedTensorProduct.of R (part (LieSuperalgebraB.abelian g.part g.isCompl))
                (part (LieSuperalgebraB.abelian g.part g.isCompl)) t))) =
        SuperSymmetricAlgebra.ι g (g.bracket x y) *
            LinearMap.mul' R (SuperSymmetricAlgebra g)
              (TensorProduct.map (Algebra.linearMap R (SuperSymmetricAlgebra g) ∘ₗ
                (counit (LieSuperalgebraB.abelian g.part g.isCompl)).toLinearMap)
                LinearMap.id t) +
          (-1 : R) ^ (p.val * j.val) • (SuperSymmetricAlgebra.ι g y *
            LinearMap.mul' R (SuperSymmetricAlgebra g)
              (TensorProduct.map (SuperSymmetricAlgebra.ι g ∘ₗ g.bracket x ∘ₗ linearPart g)
                LinearMap.id t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, mul_zero, smul_zero, add_zero]
    | add t t' ht ht' =>
      rw [map_add, mul_add, map_add, map_add, map_add, ht, ht', map_add, map_add, map_add,
        map_add, mul_add, mul_add, smul_add]
      abel
    | tmul a b =>
      induction a using DirectSum.Decomposition.inductionOn
        (part (LieSuperalgebraB.abelian g.part g.isCompl)) with
      | zero => simp only [TensorProduct.zero_tmul, map_zero, mul_zero, smul_zero, add_zero]
      | add c d hc hd =>
        rw [TensorProduct.add_tmul, map_add, mul_add, map_add, map_add, map_add, hc, hd,
          map_add, map_add, map_add, map_add, mul_add, mul_add, smul_add]
        abel
      | @homogeneous i c =>
        have hl : linearPart g (c : SuperSymmetricAlgebra g) ∈
            (LieSuperalgebraB.abelian g.part g.isCompl).part i :=
          linearPart_mem_part (SuperSymmetricAlgebra.bracket_eq_zero g) c.2
        have hl' : linearPart g (c : SuperSymmetricAlgebra g) ∈ g.part i := hl
        have hz : g.bracket x (linearPart g (c : SuperSymmetricAlgebra g)) ∈ g.part (p + i) :=
          g.bracket_mem p i x _ hx hl'
        have hcomm := SuperSymmetricAlgebra.ι_mul_ι hz hy
        rw [comulAlgHom_ι_mul_tmul hy' c.2 b, map_add, map_smul, map_add, map_smul,
          TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
          TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.mul'_apply,
          LinearMap.mul'_apply, LinearMap.mul'_apply]
        simp only [LinearMap.comp_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply,
          Algebra.linearMap_apply]
        rw [linearPart_ι_mul_eq_counit_smul, map_smul, map_smul, ← mul_assoc, hcomm,
          smul_mul_assoc (_ : R) (SuperSymmetricAlgebra.ι g y * _), smul_smul,
          neg_one_pow_mul_neg_one_pow_add, mul_assoc, ← Algebra.smul_def, mul_smul_comm,
          smul_mul_assoc]
  have e : comul (LieSuperalgebraB.abelian g.part g.isCompl) (SuperSymmetricAlgebra.ι g y * u) =
      (GradedTensorProduct.of R (part (LieSuperalgebraB.abelian g.part g.isCompl))
          (part (LieSuperalgebraB.abelian g.part g.isCompl))).symm
        (comulAlgHom (LieSuperalgebraB.abelian g.part g.isCompl) (SuperSymmetricAlgebra.ι g y) *
          GradedTensorProduct.of R (part (LieSuperalgebraB.abelian g.part g.isCompl))
            (part (LieSuperalgebraB.abelian g.part g.isCompl))
            (comul (LieSuperalgebraB.abelian g.part g.isCompl) u)) := by
    rw [comul_apply, comul_apply u, LinearEquiv.apply_symm_apply, map_mul]
  rw [adjointAction, convolve_apply, e, key, ← convolve_apply, ← convolve_apply]
  congr 2
  exact counit_convolve_id u

/-- The adjoint action is additive in the element of `g`. -/
theorem adjointAction_add (x x' : L) :
    adjointAction g (x + x') = adjointAction g x + adjointAction g x' := by
  rw [adjointAction, adjointAction, adjointAction, map_add, LinearMap.add_comp,
    LinearMap.comp_add, convolve_add_left]

omit [Invertible (2 : R)] in
/-- The sign of moving an element of degree `p` past a product is the product of the signs of
moving it past the factors. -/
theorem neg_one_pow_val_mul_val_add (p i j : ZMod 2) :
    (-1 : R) ^ (p.val * (j + i).val) = (-1 : R) ^ (p.val * j.val) * (-1 : R) ^ (p.val * i.val) := by
  have h : ∀ p i j : ZMod 2, (p.val * (j + i).val) % 2 = (p.val * j.val + p.val * i.val) % 2 := by
    decide
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

/-- The adjoint action of a homogeneous `x ∈ g` is a derivation of `S(g)` in the graded sense:
`x · (a b) = (x · a) b + (-1)^(|x| |a|) a (x · b)` for homogeneous `a`. -/
theorem adjointAction_mul {p i : ZMod 2} {x : L} (hx : x ∈ g.part p)
    {a : SuperSymmetricAlgebra g} (ha : a ∈ part (LieSuperalgebraB.abelian g.part g.isCompl) i)
    (b : SuperSymmetricAlgebra g) :
    adjointAction g x (a * b) =
      adjointAction g x a * b + (-1 : R) ^ (p.val * i.val) • (a * adjointAction g x b) := by
  revert b
  refine part_induction_left (P := fun i a => ∀ b : SuperSymmetricAlgebra g,
    adjointAction g x (a * b) =
      adjointAction g x a * b + (-1 : R) ^ (p.val * i.val) • (a * adjointAction g x b))
    ?_ ?_ ?_ ?_ ?_ ha
  · intro b
    rw [one_mul, adjointAction_one, zero_mul, zero_add, one_mul, ZMod.val_zero, mul_zero,
      pow_zero, one_smul]
  · intro i b
    rw [zero_mul, map_zero, zero_mul, zero_mul, smul_zero, add_zero]
  · intro i a a' h h' b
    rw [add_mul, map_add, h, h', map_add, add_mul, add_mul, smul_add]
    abel
  · intro i r a h b
    rw [smul_mul_assoc, map_smul, h, map_smul, smul_add, smul_mul_assoc, smul_mul_assoc,
      smul_comm]
  · intro i j y u hy _ h b
    have hy' : y ∈ g.part j := hy
    rw [mul_assoc, adjointAction_ι_mul hx hy', h, adjointAction_ι_mul hx hy', add_mul, mul_add,
      smul_add, mul_smul_comm, smul_smul, ← neg_one_pow_val_mul_val_add, smul_mul_assoc,
      mul_assoc, mul_assoc, mul_assoc, add_assoc]

/-- The adjoint action of a homogeneous `x ∈ g` of degree `p` raises the degree by `p`: an odd
element acts by an odd map. -/
theorem adjointAction_mem_part {p i : ZMod 2} {x : L} (hx : x ∈ g.part p)
    {a : SuperSymmetricAlgebra g} (ha : a ∈ part (LieSuperalgebraB.abelian g.part g.isCompl) i) :
    adjointAction g x a ∈ part (LieSuperalgebraB.abelian g.part g.isCompl) (p + i) := by
  refine part_induction_left (P := fun i a =>
    adjointAction g x a ∈ part (LieSuperalgebraB.abelian g.part g.isCompl) (p + i))
    ?_ ?_ ?_ ?_ ?_ ha
  · rw [adjointAction_one]
    exact Submodule.zero_mem _
  · intro i
    rw [map_zero]
    exact Submodule.zero_mem _
  · intro i a a' h h'
    rw [map_add]
    exact Submodule.add_mem _ h h'
  · intro i r a h
    rw [map_smul]
    exact Submodule.smul_mem _ r h
  · intro i j y u hy hu h
    have hy' : y ∈ g.part j := hy
    have hb : g.bracket x y ∈ (LieSuperalgebraB.abelian g.part g.isCompl).part (p + j) :=
      g.bracket_mem p j x y hx hy'
    rw [adjointAction_ι_mul hx hy']
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
    · have h1 := part_mul_le (p + j) i (Submodule.mul_mem_mul (ι_mem_part hb) hu)
      rwa [add_assoc] at h1
    · have h2 := part_mul_le j (p + i) (Submodule.mul_mem_mul (ι_mem_part hy) h)
      rwa [add_left_comm] at h2

/-- If a homogeneous `x ∈ g` annihilates `b`, then `x · (a b) = (x · a) b` for every `a`. -/
theorem adjointAction_mul_of_apply_eq_zero {p : ZMod 2} {x : L} (hx : x ∈ g.part p)
    {b : SuperSymmetricAlgebra g} (hb : adjointAction g x b = 0) (a : SuperSymmetricAlgebra g) :
    adjointAction g x (a * b) = adjointAction g x a * b := by
  have hom : ∀ (j : ZMod 2) (y : L), y ∈ g.part j → ∀ v : SuperSymmetricAlgebra g,
      adjointAction g x (v * b) = adjointAction g x v * b →
        adjointAction g x (SuperSymmetricAlgebra.ι g y * v * b) =
          adjointAction g x (SuperSymmetricAlgebra.ι g y * v) * b := by
    intro j y hy v hv
    rw [mul_assoc, adjointAction_ι_mul hx hy, hv, adjointAction_ι_mul hx hy, add_mul, mul_assoc,
      smul_mul_assoc, mul_assoc]
  induction a using UniversalEnveloping.induction_left with
  | one => rw [one_mul, hb, adjointAction_one, zero_mul]
  | add u v hu hv => rw [add_mul, map_add, hu, hv, map_add, add_mul]
  | smul r u hu => rw [smul_mul_assoc, map_smul, hu, map_smul, smul_mul_assoc]
  | ι_mul y v hv =>
    have h0 := hom 0 _ (Submodule.projection_apply_mem g.isCompl y) v hv
    have h1 := hom 1 _ (Submodule.projection_apply_mem g.isCompl.symm y) v hv
    have hy := Submodule.projection_add_projection_eq_self g.isCompl y
    have e : ∀ w : SuperSymmetricAlgebra g, SuperSymmetricAlgebra.ι g y * w =
        SuperSymmetricAlgebra.ι g ((g.part 0).projection (g.part 1) g.isCompl y) * w +
          SuperSymmetricAlgebra.ι g ((g.part 1).projection (g.part 0) g.isCompl.symm y) * w := by
      intro w
      rw [← add_mul, ← map_add, hy]
    rw [e v, add_mul, map_add, h0, h1, map_add, add_mul]

/-- The product of two invariants of the symmetric algebra is invariant. -/
theorem mul_mem_symmetricInvariants {a b : SuperSymmetricAlgebra g}
    (ha : a ∈ symmetricInvariants g) (hb : b ∈ symmetricInvariants g) :
    a * b ∈ symmetricInvariants g := by
  refine (mem_symmetricInvariants_iff _).2 fun x => ?_
  rw [← Submodule.projection_add_projection_eq_self g.isCompl x, adjointAction_add,
    LinearMap.add_apply,
    adjointAction_mul_of_apply_eq_zero (Submodule.projection_apply_mem g.isCompl x)
      ((mem_symmetricInvariants_iff b).1 hb _),
    adjointAction_mul_of_apply_eq_zero (Submodule.projection_apply_mem g.isCompl.symm x)
      ((mem_symmetricInvariants_iff b).1 hb _),
    (mem_symmetricInvariants_iff a).1 ha, (mem_symmetricInvariants_iff a).1 ha, zero_mul,
    add_zero]

end SuperInvariants

section Equivariance

open UniversalEnveloping SuperSymmetricAlgebra

variable {R : Type*} {L : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup L] [Module R L]
  {g : LieSuperalgebraB R L}

/-- The adjoint action after the multiplication by an even `y ∈ g`:
`x · (y u) = [x, y] u + y (x · u)`, as an identity of linear maps. -/
theorem adjointAction_comp_mulLeft (x : L) {y : L} (hy : y ∈ g.part 0) :
    adjointAction g x ∘ₗ LinearMap.mulLeft R (SuperSymmetricAlgebra.ι g y) =
      LinearMap.mulLeft R (SuperSymmetricAlgebra.ι g (g.bracket x y)) +
        LinearMap.mulLeft R (SuperSymmetricAlgebra.ι g y) ∘ₗ adjointAction g x := by
  ext u
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, adjointAction_ι_mul_of_even x hy,
    LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]

/-- For a purely even `g`, the adjoint action is compatible with the coproduct of `S(g)`: in a
convolution it acts on one of the two maps. -/
theorem convolve_adjointAction (h : ∀ y : L, y ∈ g.part 0) (x : L) {A : Type*} [Ring A]
    [Algebra R A] (f f' : SuperSymmetricAlgebra g →ₗ[R] A) (u : SuperSymmetricAlgebra g) :
    convolve (LieSuperalgebraB.abelian g.part g.isCompl) f f' (adjointAction g x u) =
      convolve (LieSuperalgebraB.abelian g.part g.isCompl) (f ∘ₗ adjointAction g x) f' u +
        convolve (LieSuperalgebraB.abelian g.part g.isCompl) f (f' ∘ₗ adjointAction g x) u := by
  induction u using UniversalEnveloping.induction_left generalizing f f' with
  | one =>
    rw [adjointAction_one, map_zero, convolve_one, convolve_one, LinearMap.comp_apply,
      LinearMap.comp_apply, adjointAction_one, map_zero, map_zero, zero_mul, mul_zero, add_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]; abel
  | smul r a ha => rw [map_smul, map_smul, ha, map_smul, map_smul, smul_add]
  | ι_mul y v hv =>
    have hy' : y ∈ (LieSuperalgebraB.abelian g.part g.isCompl).part 0 := h y
    have hb' : g.bracket x y ∈ (LieSuperalgebraB.abelian g.part g.isCompl).part 0 := h _
    have e1 : ∀ F : SuperSymmetricAlgebra g →ₗ[R] A,
        (F ∘ₗ adjointAction g x) ∘ₗ LinearMap.mulLeft R (SuperSymmetricAlgebra.ι g y) =
          F ∘ₗ LinearMap.mulLeft R (SuperSymmetricAlgebra.ι g (g.bracket x y)) +
            (F ∘ₗ LinearMap.mulLeft R (SuperSymmetricAlgebra.ι g y)) ∘ₗ adjointAction g x := by
      intro F
      rw [LinearMap.comp_assoc, adjointAction_comp_mulLeft x (h y), LinearMap.comp_add,
        LinearMap.comp_assoc]
    rw [adjointAction_ι_mul_of_even x (h y), map_add, convolve_ι_mul_of_even _ _ hb',
      convolve_ι_mul_of_even _ _ hy', hv, hv, convolve_ι_mul_of_even _ _ hy',
      convolve_ι_mul_of_even _ _ hy', e1 f, e1 f', convolve_add_left, convolve_add_right,
      LinearMap.add_apply, LinearMap.add_apply]
    abel

/-- For a purely even `g`, the adjoint action has values in the kernel of the counit. -/
theorem counit_adjointAction (h : ∀ y : L, y ∈ g.part 0) (x : L) (u : SuperSymmetricAlgebra g) :
    counit (LieSuperalgebraB.abelian g.part g.isCompl) (adjointAction g x u) = 0 := by
  induction u using UniversalEnveloping.induction_left with
  | one => rw [adjointAction_one, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | smul r a ha => rw [map_smul, map_smul, ha, smul_zero]
  | ι_mul y v _ =>
    rw [adjointAction_ι_mul_of_even x (h y), map_add, map_mul, map_mul, counit_ι, counit_ι,
      zero_mul, zero_mul, add_zero]

/-- For a purely even `g`, the adjoint action on `S(g)` is the adjoint map on the component of
degree one. -/
theorem linearPart_adjointAction (h : ∀ y : L, y ∈ g.part 0) (x : L)
    (u : SuperSymmetricAlgebra g) :
    linearPart g (adjointAction g x u) = g.bracket x (linearPart g u) := by
  induction u using UniversalEnveloping.induction_left with
  | one => rw [adjointAction_one, map_zero, linearPart_one, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | smul r a ha => rw [map_smul, map_smul, ha, map_smul, map_smul]
  | ι_mul y v _ =>
    rw [adjointAction_ι_mul_of_even x (h y), map_add, linearPart_ι_mul_eq_counit_smul,
      linearPart_ι_mul_eq_counit_smul, linearPart_ι_mul_eq_counit_smul,
      counit_adjointAction h, zero_smul, add_zero, map_smul]

/-- For a purely even `g`, the maps `byDegree` are compatible with the adjoint action, which
preserves the degree. -/
theorem byDegree_adjointAction (h : ∀ y : L, y ∈ g.part 0) (x : L) {M : Type*}
    [AddCommGroup M] [Module R M] (f : ℕ → SuperSymmetricAlgebra g →ₗ[R] M)
    (u : SuperSymmetricAlgebra g) :
    SuperSymmetricAlgebra.byDegree g f (adjointAction g x u) =
      SuperSymmetricAlgebra.byDegree g (fun n => f n ∘ₗ adjointAction g x) u := by
  induction u using UniversalEnveloping.induction_left generalizing f with
  | one =>
    rw [adjointAction_one, map_zero, byDegree_one, LinearMap.comp_apply, adjointAction_one,
      map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | smul r a ha => rw [map_smul, map_smul, ha, map_smul]
  | ι_mul y v hv =>
    have e1 : (fun n => (f (n + 1) ∘ₗ adjointAction g x) ∘ₗ
        LinearMap.mulLeft R (SuperSymmetricAlgebra.ι g y)) =
        fun n => f (n + 1) ∘ₗ LinearMap.mulLeft R (SuperSymmetricAlgebra.ι g (g.bracket x y)) +
          (f (n + 1) ∘ₗ LinearMap.mulLeft R (SuperSymmetricAlgebra.ι g y)) ∘ₗ
            adjointAction g x := by
      funext n
      rw [LinearMap.comp_assoc, adjointAction_comp_mulLeft x (h y), LinearMap.comp_add,
        LinearMap.comp_assoc]
    rw [adjointAction_ι_mul_of_even x (h y), map_add, byDegree_ι_mul, byDegree_ι_mul, hv,
      byDegree_ι_mul, e1, byDegree_add]

end Equivariance

section EquivarianceField

open UniversalEnveloping SuperSymmetricAlgebra

variable {k : Type*} {L : Type*} [Field k] [CharZero k] [AddCommGroup L] [Module k L]
  {g : LieSuperalgebraB k L}

/-- For a purely even `g`, the map `S(g) → g → U(g)` intertwines the adjoint action on `S(g)`
with the commutator in `U(g)`. -/
theorem ι_linearPart_adjointAction (h : ∀ y : L, y ∈ g.part 0) (x : L)
    (u : SuperSymmetricAlgebra g) :
    (UniversalEnveloping.ι g ∘ₗ linearPart g) (adjointAction g x u) =
      UniversalEnveloping.ι g x * (UniversalEnveloping.ι g ∘ₗ linearPart g) u -
        (UniversalEnveloping.ι g ∘ₗ linearPart g) u * UniversalEnveloping.ι g x := by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, linearPart_adjointAction h]
  have hrel := UniversalEnveloping.ι_mul_ι (g := g) (h x) (h (linearPart g u))
  rw [ZMod.val_zero, zero_mul, pow_zero, one_smul] at hrel
  rw [hrel, add_sub_cancel_left]

/-- For a purely even `g`, the convolution powers of `S(g) → g → U(g)` intertwine the adjoint
action on `S(g)` with the commutator in `U(g)`. -/
theorem convPow_ι_linearPart_adjointAction (h : ∀ y : L, y ∈ g.part 0) (x : L) (n : ℕ)
    (u : SuperSymmetricAlgebra g) :
    convPow (LieSuperalgebraB.abelian g.part g.isCompl)
        (UniversalEnveloping.ι g ∘ₗ linearPart g) n (adjointAction g x u) =
      UniversalEnveloping.ι g x * convPow (LieSuperalgebraB.abelian g.part g.isCompl)
          (UniversalEnveloping.ι g ∘ₗ linearPart g) n u -
        convPow (LieSuperalgebraB.abelian g.part g.isCompl)
          (UniversalEnveloping.ι g ∘ₗ linearPart g) n u * UniversalEnveloping.ι g x := by
  induction n generalizing u with
  | zero =>
    rw [convPow_zero_apply, convPow_zero_apply, counit_adjointAction h, map_zero,
      Algebra.commutes, sub_self]
  | succ n ih =>
    have e1 : (UniversalEnveloping.ι g ∘ₗ linearPart g) ∘ₗ adjointAction g x =
        LinearMap.mulLeft k (UniversalEnveloping.ι g x) ∘ₗ
            (UniversalEnveloping.ι g ∘ₗ linearPart g) -
          LinearMap.mulRight k (UniversalEnveloping.ι g x) ∘ₗ
            (UniversalEnveloping.ι g ∘ₗ linearPart g) := by
      ext w
      rw [LinearMap.comp_apply, ι_linearPart_adjointAction h]
      rfl
    have e2 : convPow (LieSuperalgebraB.abelian g.part g.isCompl)
        (UniversalEnveloping.ι g ∘ₗ linearPart g) n ∘ₗ adjointAction g x =
        LinearMap.mulLeft k (UniversalEnveloping.ι g x) ∘ₗ
            convPow (LieSuperalgebraB.abelian g.part g.isCompl)
              (UniversalEnveloping.ι g ∘ₗ linearPart g) n -
          LinearMap.mulRight k (UniversalEnveloping.ι g x) ∘ₗ
            convPow (LieSuperalgebraB.abelian g.part g.isCompl)
              (UniversalEnveloping.ι g ∘ₗ linearPart g) n := by
      ext w
      rw [LinearMap.comp_apply, ih]
      rfl
    rw [convPow_succ, convolve_adjointAction h, e1, e2, mul_convolve_sub_convolve_mul]

/-- For a purely even `g`, that is, for a Lie algebra, the symmetrization map is a map of
`g`-modules: it intertwines the adjoint action on `S(g)` with the commutator in `U(g)`,
`χ (x · u) = x χ(u) - χ(u) x`. -/
theorem symmetrization_adjointAction_of_even (h : ∀ y : L, y ∈ g.part 0) (x : L)
    (u : SuperSymmetricAlgebra g) :
    symmetrization g (adjointAction g x u) =
      UniversalEnveloping.ι g x * symmetrization g u -
        symmetrization g u * UniversalEnveloping.ι g x := by
  have e : (fun n : ℕ => ((n.factorial : k)⁻¹ •
      convPow (LieSuperalgebraB.abelian g.part g.isCompl)
        (UniversalEnveloping.ι g ∘ₗ linearPart g) n) ∘ₗ adjointAction g x) =
      fun n : ℕ => (LinearMap.mulLeft k (UniversalEnveloping.ι g x) -
        LinearMap.mulRight k (UniversalEnveloping.ι g x)) ∘ₗ ((n.factorial : k)⁻¹ •
          convPow (LieSuperalgebraB.abelian g.part g.isCompl)
            (UniversalEnveloping.ι g ∘ₗ linearPart g) n) := by
    funext n
    ext w
    rw [LinearMap.comp_apply, LinearMap.smul_apply, convPow_ι_linearPart_adjointAction h,
      LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, LinearMap.smul_apply, smul_sub, mul_smul_comm, smul_mul_assoc]
  rw [symmetrization, byDegree_adjointAction h, e, byDegree_comp_left, LinearMap.sub_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply]

/-- For a purely even `g`, the symmetrization of an invariant of `S(g)` commutes with every
element of `U(g)`. -/
theorem commute_symmetrization_of_even (h : ∀ y : L, y ∈ g.part 0)
    {u : SuperSymmetricAlgebra g} (hu : u ∈ symmetricInvariants g) (a : UniversalEnveloping g) :
    Commute a (symmetrization g u) := by
  induction a using UniversalEnveloping.induction_left with
  | one => exact Commute.one_left _
  | add v w hv hw => exact hv.add_left hw
  | smul r v hv => exact hv.smul_left r
  | ι_mul x v hv =>
    have hx := symmetrization_adjointAction_of_even h x u
    rw [(mem_symmetricInvariants_iff u).1 hu x, map_zero] at hx
    exact (show Commute (UniversalEnveloping.ι g x) (symmetrization g u) from
      (sub_eq_zero.1 hx.symm)).mul_left hv

/-- For a purely even `g`, the symmetrization map sends the invariants of `S(g)` into the centre
of `U(g)`. -/
theorem symmetrization_mem_center_of_even (h : ∀ y : L, y ∈ g.part 0)
    {u : SuperSymmetricAlgebra g} (hu : u ∈ symmetricInvariants g) :
    symmetrization g u ∈ Subalgebra.center k (UniversalEnveloping g) :=
  Subalgebra.mem_center_iff.2 fun a => (commute_symmetrization_of_even h hu a).eq

end EquivarianceField

section SymmetrizationMonomials

open UniversalEnveloping SuperSymmetricAlgebra

variable {k : Type*} {L : Type*} [Field k] [CharZero k] [AddCommGroup L] [Module k L]
  {g : LieSuperalgebraB k L}

/-- The symmetrization map on a product `y₀ ⋯ yₙ` of even elements of `g` is the average, over the
choice of the factor `yᵢ` that comes first, of `yᵢ` times the symmetrization of the product of
the other factors. -/
theorem symmetrization_prod (n : ℕ) (y : Fin (n + 1) → L) (hy : ∀ i, y i ∈ g.part 0) :
    symmetrization g (List.ofFn fun i => SuperSymmetricAlgebra.ι g (y i)).prod =
      ((n + 1 : ℕ) : k)⁻¹ • ∑ i : Fin (n + 1), UniversalEnveloping.ι g (y i) *
        symmetrization g
          (List.ofFn fun j => SuperSymmetricAlgebra.ι g (y (i.succAbove j))).prod := by
  have hy' : ∀ i, y i ∈ (LieSuperalgebraB.abelian g.part g.isCompl).part 0 := hy
  have hi : ∀ i : Fin (n + 1),
      symmetrization g (List.ofFn fun j => SuperSymmetricAlgebra.ι g (y (i.succAbove j))).prod =
        (n.factorial : k)⁻¹ • convPow (LieSuperalgebraB.abelian g.part g.isCompl)
          (UniversalEnveloping.ι g ∘ₗ linearPart g) n
          (List.ofFn fun j => SuperSymmetricAlgebra.ι g (y (i.succAbove j))).prod := by
    intro i
    rw [symmetrization, byDegree_prod, LinearMap.smul_apply]
  rw [Finset.sum_congr rfl fun i _ => by rw [hi i], symmetrization, byDegree_prod,
    LinearMap.smul_apply, convPow_succ, convolve_linearPart_prod _ _ _ n y hy', Finset.smul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv]

end SymmetrizationMonomials

/-- The sum over the permutations of `Fin (n + 1)`, sorted by the value `i` at `0` and by the
permutation `τ` of `Fin n` that lists the other values in the order in which they are taken:
the permutation with `0 ↦ i` and `j + 1 ↦ i.succAbove (τ j)`. -/
theorem sum_perm_fin_succ {M : Type*} [AddCommMonoid M] {n : ℕ}
    (F : Equiv.Perm (Fin (n + 1)) → M) :
    ∑ σ, F σ = ∑ i : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n),
      F (i.cycleRange.symm * Equiv.Perm.decomposeFin.symm (0, τ)) := by
  have hinj : Function.Injective fun p : Fin (n + 1) × Equiv.Perm (Fin n) =>
      p.1.cycleRange.symm * Equiv.Perm.decomposeFin.symm (0, p.2) := by
    rintro ⟨i, τ⟩ ⟨i', τ'⟩ h
    have h0 := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ 0) h
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin_symm_apply_zero,
      Fin.cycleRange_symm_zero] at h0
    subst h0
    have h1 := mul_left_cancel h
    have h2 := Equiv.Perm.decomposeFin.symm.injective h1
    rw [Prod.mk.injEq] at h2
    exact Prod.ext rfl h2.2
  have hbij := (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_perm, Fintype.card_perm,
      Fintype.card_fin, Fintype.card_fin, Nat.factorial_succ]⟩
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_bijective _ hbij _ _ fun _ => rfl).symm

section SymmetrizationPerm

open UniversalEnveloping SuperSymmetricAlgebra

variable {k : Type*} {L : Type*} [Field k] [CharZero k] [AddCommGroup L] [Module k L]
  {g : LieSuperalgebraB k L}

/-- The symmetrization map sends a product `y₀ ⋯ yₙ₋₁` of even elements of `g` to the average of
the products of the `yᵢ` in `U(g)` over all orders. -/
theorem symmetrization_prod_eq_sum_perm (n : ℕ) (y : Fin n → L) (hy : ∀ i, y i ∈ g.part 0) :
    symmetrization g (List.ofFn fun i => SuperSymmetricAlgebra.ι g (y i)).prod =
      (n.factorial : k)⁻¹ • ∑ σ : Equiv.Perm (Fin n),
        (List.ofFn fun i => UniversalEnveloping.ι g (y (σ i))).prod := by
  induction n with
  | zero =>
    rw [List.ofFn_zero, List.prod_nil, symmetrization_one, Nat.factorial_zero, Nat.cast_one,
      inv_one, one_smul, Finset.univ_unique, Finset.sum_singleton, List.ofFn_zero, List.prod_nil]
  | succ n ih =>
    rw [symmetrization_prod n y hy, sum_perm_fin_succ, Nat.factorial_succ, Nat.cast_mul, mul_inv,
      ← smul_smul]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih (fun j => y (i.succAbove j)) (fun j => hy _), mul_smul_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [List.ofFn_succ (n := n), List.prod_cons]
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
      Fin.cycleRange_symm_zero, Fin.cycleRange_symm_succ]

end SymmetrizationPerm


section Three

open UniversalEnveloping SuperSymmetricAlgebra

variable {k : Type*} {L : Type*} [Field k] [CharZero k] [AddCommGroup L] [Module k L]
  {g : LieSuperalgebraB k L}

/-- The symmetrization map sends a product of three even elements of `g` to the average of their
six products in `U(g)`. -/
theorem symmetrization_ι_mul_ι_mul_ι {x y z : L} (hx : x ∈ g.part 0) (hy : y ∈ g.part 0)
    (hz : z ∈ g.part 0) :
    symmetrization g (SuperSymmetricAlgebra.ι g x * SuperSymmetricAlgebra.ι g y *
        SuperSymmetricAlgebra.ι g z) =
      (6 : k)⁻¹ •
        (UniversalEnveloping.ι g x * UniversalEnveloping.ι g y * UniversalEnveloping.ι g z +
        UniversalEnveloping.ι g x * UniversalEnveloping.ι g z * UniversalEnveloping.ι g y +
        UniversalEnveloping.ι g y * UniversalEnveloping.ι g x * UniversalEnveloping.ι g z +
        UniversalEnveloping.ι g y * UniversalEnveloping.ι g z * UniversalEnveloping.ι g x +
        UniversalEnveloping.ι g z * UniversalEnveloping.ι g x * UniversalEnveloping.ι g y +
        UniversalEnveloping.ι g z * UniversalEnveloping.ι g y * UniversalEnveloping.ι g x) := by
  have h := symmetrization_prod (g := g) 2 ![x, y, z] (by
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz)
  have e : ∀ a b : L, a ∈ g.part 0 → b ∈ g.part 0 →
      symmetrization g (SuperSymmetricAlgebra.ι g a * SuperSymmetricAlgebra.ι g b) =
        (2 : k)⁻¹ • (UniversalEnveloping.ι g a * UniversalEnveloping.ι g b +
          UniversalEnveloping.ι g b * UniversalEnveloping.ι g a) := by
    intro a b ha hb
    rw [symmetrization_ι_mul_ι ha hb, ZMod.val_zero, zero_mul, pow_zero, one_smul]
  simp [List.ofFn_succ, Fin.sum_univ_three, Fin.succAbove, e _ _ hx hy, e _ _ hx hz,
    e _ _ hy hz, ← mul_assoc] at h
  rw [h]
  simp only [mul_add, mul_smul_comm, mul_assoc]
  module

end Three

section Rotation

open UniversalEnveloping SuperSymmetricAlgebra LieSuperalgebraB.Witness

/-- In the symmetric algebra of the rotation algebra, six times the square of the Casimir
element `e₀² + e₁² + e₂²` is a combination of fourth powers of elements of `g`. -/
theorem rotation_casimir_sq_eq :
    (6 : ℚ) • ((SuperSymmetricAlgebra.ι rotation ![1, 0, 0] *
            SuperSymmetricAlgebra.ι rotation ![1, 0, 0] +
          SuperSymmetricAlgebra.ι rotation ![0, 1, 0] *
            SuperSymmetricAlgebra.ι rotation ![0, 1, 0] +
          SuperSymmetricAlgebra.ι rotation ![0, 0, 1] *
            SuperSymmetricAlgebra.ι rotation ![0, 0, 1]) *
        (SuperSymmetricAlgebra.ι rotation ![1, 0, 0] *
            SuperSymmetricAlgebra.ι rotation ![1, 0, 0] +
          SuperSymmetricAlgebra.ι rotation ![0, 1, 0] *
            SuperSymmetricAlgebra.ι rotation ![0, 1, 0] +
          SuperSymmetricAlgebra.ι rotation ![0, 0, 1] *
            SuperSymmetricAlgebra.ι rotation ![0, 0, 1])) =
      (2 : ℚ) • (SuperSymmetricAlgebra.ι rotation ![1, 0, 0] ^ 4 +
          SuperSymmetricAlgebra.ι rotation ![0, 1, 0] ^ 4 +
          SuperSymmetricAlgebra.ι rotation ![0, 0, 1] ^ 4) +
        (SuperSymmetricAlgebra.ι rotation (![1, 0, 0] + ![0, 1, 0]) ^ 4 +
          SuperSymmetricAlgebra.ι rotation (![1, 0, 0] - ![0, 1, 0]) ^ 4 +
          (SuperSymmetricAlgebra.ι rotation (![0, 1, 0] + ![0, 0, 1]) ^ 4 +
            SuperSymmetricAlgebra.ι rotation (![0, 1, 0] - ![0, 0, 1]) ^ 4) +
          (SuperSymmetricAlgebra.ι rotation (![0, 0, 1] + ![1, 0, 0]) ^ 4 +
            SuperSymmetricAlgebra.ι rotation (![0, 0, 1] - ![1, 0, 0]) ^ 4)) := by
  apply (SuperSymmetricAlgebra.equivSymmetricAlgebra (g := rotation) mem_evenPart_zero).injective
  simp only [map_add, map_sub, map_mul, map_pow, Algebra.smul_def, map_ofNat]
  ring

/-- On the rotation algebra the symmetrization map sends the square of the Casimir element
`e₀² + e₁² + e₂²` of the symmetric algebra to `C² + C / 3`, where `C` is the Casimir element of
the enveloping algebra. -/
theorem rotation_symmetrization_casimir_sq :
    symmetrization rotation
        ((SuperSymmetricAlgebra.ι rotation ![1, 0, 0] *
            SuperSymmetricAlgebra.ι rotation ![1, 0, 0] +
          SuperSymmetricAlgebra.ι rotation ![0, 1, 0] *
            SuperSymmetricAlgebra.ι rotation ![0, 1, 0] +
          SuperSymmetricAlgebra.ι rotation ![0, 0, 1] *
            SuperSymmetricAlgebra.ι rotation ![0, 0, 1]) *
        (SuperSymmetricAlgebra.ι rotation ![1, 0, 0] *
            SuperSymmetricAlgebra.ι rotation ![1, 0, 0] +
          SuperSymmetricAlgebra.ι rotation ![0, 1, 0] *
            SuperSymmetricAlgebra.ι rotation ![0, 1, 0] +
          SuperSymmetricAlgebra.ι rotation ![0, 0, 1] *
            SuperSymmetricAlgebra.ι rotation ![0, 0, 1])) =
      (UniversalEnveloping.ι rotation ![1, 0, 0] * UniversalEnveloping.ι rotation ![1, 0, 0] +
          UniversalEnveloping.ι rotation ![0, 1, 0] * UniversalEnveloping.ι rotation ![0, 1, 0] +
          UniversalEnveloping.ι rotation ![0, 0, 1] * UniversalEnveloping.ι rotation ![0, 0, 1]) *
        (UniversalEnveloping.ι rotation ![1, 0, 0] * UniversalEnveloping.ι rotation ![1, 0, 0] +
          UniversalEnveloping.ι rotation ![0, 1, 0] * UniversalEnveloping.ι rotation ![0, 1, 0] +
          UniversalEnveloping.ι rotation ![0, 0, 1] * UniversalEnveloping.ι rotation ![0, 0, 1]) +
      (1 / 3 : ℚ) •
        (UniversalEnveloping.ι rotation ![1, 0, 0] * UniversalEnveloping.ι rotation ![1, 0, 0] +
          UniversalEnveloping.ι rotation ![0, 1, 0] * UniversalEnveloping.ι rotation ![0, 1, 0] +
          UniversalEnveloping.ι rotation ![0, 0, 1] *
            UniversalEnveloping.ι rotation ![0, 0, 1]) := by
  obtain ⟨hab, hbc, hca⟩ := rotation_ι_mul_ι_basis
  have h6 := congrArg (symmetrization rotation) rotation_casimir_sq_eq
  have hpow : ∀ y : Fin 3 → ℚ, symmetrization rotation (SuperSymmetricAlgebra.ι rotation y ^ 4) =
      UniversalEnveloping.ι rotation y ^ 4 :=
    fun y => symmetrization_ι_pow (g := rotation) (mem_evenPart_zero y) 4
  simp only [(symmetrization rotation).map_add, (symmetrization rotation).map_smul, hpow] at h6
  simp only [map_add, map_sub] at h6
  rw [sum_pow_four_of_rotation_relations _ _ _ hab hbc hca] at h6
  apply smul_right_injective _ (show (6 : ℚ) ≠ 0 by norm_num)
  change (6 : ℚ) • _ = (6 : ℚ) • _
  rw [h6]
  module

end Rotation

section MixedLine

open UniversalEnveloping SuperSymmetricAlgebra LieSuperalgebraB.Witness

/-- The linear map from `ℚ × ℚ` to the dual numbers `ℚ[X][ε]` over the polynomial ring that sends
the first basis vector to `X` and the second to `ε`. -/
noncomputable def superLineToDual :
    ℚ × ℚ →ₗ[ℚ] TrivSqZeroExt (Polynomial ℚ) (Polynomial ℚ) :=
  (LinearMap.toSpanSingleton ℚ _ (TrivSqZeroExt.inl Polynomial.X)).coprod
    (LinearMap.toSpanSingleton ℚ _ (TrivSqZeroExt.inr 1))

/-- The value of the map to the dual numbers: `(a, b) ↦ a X + b ε`. -/
theorem superLineToDual_apply (x : ℚ × ℚ) :
    superLineToDual x =
      TrivSqZeroExt.inl (x.1 • Polynomial.X) + TrivSqZeroExt.inr (x.2 • (1 : Polynomial ℚ)) := by
  simp [superLineToDual, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply,
    TrivSqZeroExt.inl_smul, TrivSqZeroExt.inr_smul]

/-- The algebra map from the symmetric algebra of the super line with an even basis vector `h`
and an odd basis vector `q` to the dual numbers over `ℚ[X]`, with `h ↦ X` and `q ↦ ε`. -/
noncomputable def twistedSuperLineToDual :
    SuperSymmetricAlgebra twistedSuperLine →ₐ[ℚ] TrivSqZeroExt (Polynomial ℚ) (Polynomial ℚ) :=
  UniversalEnveloping.lift
    (g := LieSuperalgebraB.abelian twistedSuperLine.part twistedSuperLine.isCompl)
    superLineToDual (by
      intro i j x y hx hy
      have hcases : ∀ l : ZMod 2, l = 0 ∨ l = 1 := by decide
      have hb : (LieSuperalgebraB.abelian twistedSuperLine.part
          twistedSuperLine.isCompl).bracket x y = 0 := rfl
      rw [hb, map_zero, add_zero]
      rcases hcases i with rfl | rfl
      · rw [ZMod.val_zero, zero_mul, pow_zero, one_smul, mul_comm]
      · rcases hcases j with rfl | rfl
        · rw [ZMod.val_zero, mul_zero, pow_zero, one_smul, mul_comm]
        · have hx1 : x.1 = 0 := mem_twistedSuperLine_part_one.1 hx
          have hy1 : y.1 = 0 := mem_twistedSuperLine_part_one.1 hy
          rw [superLineToDual_apply, superLineToDual_apply, hx1, hy1, zero_smul,
            TrivSqZeroExt.inl_zero, zero_add, zero_add, TrivSqZeroExt.inr_mul_inr,
            TrivSqZeroExt.inr_mul_inr, smul_zero])

/-- The algebra map to the dual numbers is `(a, b) ↦ a X + b ε` on the super line. -/
theorem twistedSuperLineToDual_ι (x : ℚ × ℚ) :
    twistedSuperLineToDual (SuperSymmetricAlgebra.ι twistedSuperLine x) = superLineToDual x :=
  UniversalEnveloping.lift_ι _ _ x

/-- In the symmetric algebra of the super line with an even basis vector `h` and an odd basis
vector `q` the monomials `hⁿ q` are not zero. -/
theorem twistedSuperLine_ι_pow_mul_ι_ne_zero (n : ℕ) :
    SuperSymmetricAlgebra.ι twistedSuperLine (1, 0) ^ n *
      SuperSymmetricAlgebra.ι twistedSuperLine (0, 1) ≠ 0 := by
  intro h
  have h1 := congrArg twistedSuperLineToDual h
  rw [map_mul, map_pow, map_zero, twistedSuperLineToDual_ι, twistedSuperLineToDual_ι,
    superLineToDual_apply, superLineToDual_apply] at h1
  simp only [one_smul, zero_smul, TrivSqZeroExt.inr_zero, add_zero, TrivSqZeroExt.inl_zero,
    zero_add] at h1
  rw [TrivSqZeroExt.inl_pow, TrivSqZeroExt.inl_mul_inr] at h1
  have h2 : Polynomial.X ^ n • (1 : Polynomial ℚ) = 0 :=
    TrivSqZeroExt.inr_injective (h1.trans (TrivSqZeroExt.inr_zero (Polynomial ℚ)).symm)
  rw [smul_eq_mul, mul_one] at h2
  exact pow_ne_zero n Polynomial.X_ne_zero h2

end MixedLine

end LieSuper
