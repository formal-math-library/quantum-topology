/-
Graded algebras with a Cartan part and their tensor powers.
-/
import Canon.Lemmas.HenningsSmall.PathSum
import Mathlib.LinearAlgebra.Multilinear.DFinsupp
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Ring

/-!
# Graded algebras with a Cartan part

A `ℤ`-graded algebra `A` with elements `K ^ n` of degree zero such that
`K ^ n * a = q ^ (2 n d) • a * K ^ n` for `a` of degree `d`. Maps on a tensor power of `A` are
given by their values on tensors of homogeneous elements.

## Main definitions

* `HenningsSmall.CartanGrading`: the data.
* `HenningsSmall.liftHom`: the linear map on a tensor power with given multilinear values on
  homogeneous tensors.

## Main results

* `HenningsSmall.induction_homogeneous`: induction over homogeneous tensors.
* `HenningsSmall.CartanGrading.prod_mul_K`: moving the Cartan factors of a product to its end.
-/

noncomputable section

open scoped TensorProduct DirectSum

namespace HenningsSmall

/-- The scalar `q ^ n`. -/
def qp {k : Type*} [CommMonoid k] (q : kˣ) (n : ℤ) : k := ((q ^ n : kˣ) : k)

section qp

variable {k : Type*} [CommMonoid k] (q : kˣ)

/-- Exponents add. -/
theorem qp_add (a b : ℤ) : qp q (a + b) = qp q a * qp q b := by simp [qp, zpow_add]

/-- The exponent zero. -/
@[simp] theorem qp_zero : qp q 0 = 1 := by simp [qp]

end qp

/-- A `ℤ`-grading of an algebra with powers of a Cartan element that act on the component of
degree `d` by `q ^ (2 d)`. -/
structure CartanGrading {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A] (q : kˣ)
    (𝒜 : ℤ → Submodule k A) where
  /-- The power `K ^ n`. -/
  Kz : ℤ → A
  Kz_zero : Kz 0 = 1
  Kz_add : ∀ a b, Kz (a + b) = Kz a * Kz b
  Kz_mem : ∀ n, Kz n ∈ 𝒜 0
  Kz_mul : ∀ (n d : ℤ) (a : A), a ∈ 𝒜 d → Kz n * a = qp q (2 * n * d) • (a * Kz n)

section Homogeneous

variable {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A] (𝒜 : ℤ → Submodule k A)
  [GradedAlgebra 𝒜] {ι : Type*}

/-- A statement about the tensor power that is linear holds if it holds for tensors of homogeneous
elements. -/
theorem induction_homogeneous [Fintype ι] [DecidableEq ι] {P : (⨂[k] _ : ι, A) → Prop}
    (h : ∀ (d : ι → ℤ) (a : ι → A), (∀ p, a p ∈ 𝒜 (d p)) → P (PiTensorProduct.tprod k a))
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (r : k) x, P x → P (r • x))
    (x : ⨂[k] _ : ι, A) : P x := by
  classical
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => exact hadd x y hx hy
  | smul_tprod r f =>
    refine hsmul r _ ?_
    have hf : f = fun p => ∑ i ∈ (DirectSum.decompose 𝒜 (f p)).support,
        (DirectSum.decompose 𝒜 (f p) i : A) :=
      funext fun p => (DirectSum.sum_support_decompose 𝒜 (f p)).symm
    rw [hf, MultilinearMap.map_sum_finset]
    exact Finset.sum_induction _ P hadd h0 fun g _ => h g _ fun p => Submodule.coe_mem _

variable [Fintype ι] [DecidableEq ι] {N : Type*} [AddCommMonoid N] [Module k N]

/-- The linear map on a tensor power whose value on a tensor of homogeneous elements of degrees
`d` is given by the multilinear map `F d`. -/
def liftHom (F : (ι → ℤ) → MultilinearMap k (fun _ : ι => A) N) : (⨂[k] _ : ι, A) →ₗ[k] N :=
  PiTensorProduct.lift
    ((MultilinearMap.fromDFinsuppEquiv (fun _ : ι => ℤ) k
        (fun d => (F d).compLinearMap fun p => (𝒜 (d p)).subtype)).compLinearMap
      fun _ => (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap)

/-- The value of `liftHom` on a tensor of homogeneous elements. -/
theorem liftHom_tprod (F : (ι → ℤ) → MultilinearMap k (fun _ : ι => A) N) {d : ι → ℤ} {a : ι → A}
    (ha : ∀ p, a p ∈ 𝒜 (d p)) : liftHom 𝒜 F (PiTensorProduct.tprod k a) = F d a := by
  have hd : (fun p => (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap (a p)) =
      fun p => DFinsupp.single (d p) ⟨a p, ha p⟩ := funext fun p =>
    (DirectSum.decompose_of_mem 𝒜 (ha p))
  rw [liftHom, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply, hd]
  exact (MultilinearMap.fromDFinsuppEquiv_single (κ := fun _ : ι => ℤ) (R := k)
    (M := fun _ j => ↥(𝒜 j))
    (fun e : ι → ℤ => (F e).compLinearMap fun p => (𝒜 (e p)).subtype) d
    (fun p => ⟨a p, ha p⟩)).trans rfl

end Homogeneous

namespace CartanGrading

variable {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A] {q : kˣ}
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] (D : CartanGrading q 𝒜) {ι : Type*}

/-- A product of homogeneous elements along a list is homogeneous. -/
theorem prod_mem {d : ι → ℤ} {b : ι → A} (hb : ∀ p, b p ∈ 𝒜 (d p)) (l : List ι) :
    (l.map b).prod ∈ 𝒜 (l.map d).sum := by
  induction l with
  | nil => simpa using SetLike.one_mem_graded 𝒜
  | cons a l ih => simpa using SetLike.mul_mem_graded (hb a) ih

/-- The Cartan factors of a product are moved to its end. -/
theorem prod_mul_K {d : ι → ℤ} {b : ι → A} (hb : ∀ p, b p ∈ 𝒜 (d p)) (x : ι → ℤ) (l : List ι) :
    (l.map fun p => b p * D.Kz (x p)).prod =
      qp q (2 * tailPair l x d) • ((l.map b).prod * D.Kz (l.map x).sum) := by
  induction l with
  | nil => simp [tailPair, D.Kz_zero]
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, tailPair]
    rw [mul_smul_comm, mul_assoc (b a), ← mul_assoc (D.Kz (x a)), D.Kz_mul _ _ _ (prod_mem hb l),
      smul_mul_assoc, mul_smul_comm, smul_smul, ← qp_add, mul_assoc _ (D.Kz (x a)), ← D.Kz_add,
      mul_assoc (b a)]
    congr 2
    ring

end CartanGrading

end HenningsSmall
