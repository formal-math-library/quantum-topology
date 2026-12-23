/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.TensorAssoc
import Canon.Lemmas.FurtherProofs.PushForward.TorusLine.Basic
import Mathlib.LinearAlgebra.Determinant

/-!
# Lines on a product of tori and determinants

The classes of a compact space with trivial action form a commutative ring.  The line with the
theta functions of type `B` on a product of tori is a product of pull-backs of the line of degree
one.  An additive function of the classes that vanishes on those which are constant along a
circle in the first factor is alternating in the rows of `B`.

## Main definitions

* `KTheory.SpaceK.commRing`: the ring structure.

## Main results

* `KTheory.SpaceK.map_thetaClass_eq_det`: the value at the line of type `B` is `det B` times that
  at the line of type `1`.
-/

noncomputable section

open Matrix

namespace KTheory.SpaceK

variable {G X Y Z : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z]

/-- The trivial line is the unit. -/
theorem mul_one_left (z : SpaceK G X) : mul (one G X) z = z := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext (φ := mul (one G X))
    (ψ := AddMonoidHom.id (SpaceK G X)) fun P => ?_) z
  have hP : Intertwines 1 P.rep P.rep P.matrix := P.equivariant
  have h : Continuous (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) := continuous_const
  rw [AddMonoidHom.id_apply, show equivariantK0.of P = idemClass 1 P.rep P.continuous_rep P.matrix
    P.isIdempotentElem hP from (idemClass_matrix P).symm]
  refine (k0Product_idemClass (isCommutingPair_id G X) h IsIdempotentElem.one intertwines_one
    P.continuous_rep P.isIdempotentElem hP).trans (idemClass_congr _ _ _ _ _ _ ?_).symm
  let a : Fin 1 × Fin P.rank ≃ Fin P.rank := Equiv.uniqueProd (Fin P.rank) (Fin 1)
  have hrep : ∀ g, tensorRep (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) P.rep g =
      (P.rep g).submatrix a a := fun g => by
    ext ⟨i, x⟩ ⟨j, y⟩
    simp [a, Subsingleton.elim i j]
  have hmat : tensorMatrix (AlgHom.id ℂ C(X, ℂ)) (AlgHom.id ℂ C(X, ℂ))
      (1 : Matrix (Fin 1) (Fin 1) C(X, ℂ)) P.matrix = P.matrix.submatrix a a := by
    ext ⟨i, x⟩ ⟨j, y⟩
    simp [a, Subsingleton.elim i j]
  rw [hmat, funext hrep]
  exact idemEquiv_submatrix a P.isIdempotentElem P.equivariant

/-- The classes of a space form a commutative ring. -/
instance commRing : CommRing (SpaceK G X) where
  __ := (inferInstance : AddCommGroup (SpaceK G X))
  mul a b := mul a b
  one := one G X
  mul_comm _ _ := k0Product_comm _ _ _ _
  mul_assoc := k0Product_assoc _ _ _ _ (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  one_mul := mul_one_left
  mul_one a := (k0Product_comm _ _ _ _).trans (mul_one_left a)
  left_distrib a := map_add (mul a)
  right_distrib a b := DFunLike.congr_fun (map_add mul a b)
  zero_mul := DFunLike.congr_fun (map_zero mul)
  mul_zero a := map_zero (mul a)

theorem mul_eq (a b : SpaceK G X) : mul a b = a * b :=
  rfl

variable (G X) in
theorem one_eq : one G X = 1 :=
  rfl

theorem prod_eq {n : ℕ} (a : Fin n → SpaceK G X) : prod a = ∏ i, a i := by
  induction n with
  | zero => rfl
  | succ n h => rw [Fin.prod_univ_succ, prod, h, mul_eq]

/-- The pull-back is multiplicative. -/
theorem pull_mul (f : C(X, Y)) (a b : SpaceK G Y) : pull f (a * b) = pull f a * pull f b := by
  let q := ContinuousMap.compRightAlgHom ℂ ℂ f
  have h : IsCommutingPair (1 : G →* (C(Y, ℂ) →ₐ[ℂ] C(Y, ℂ))) 1
      (1 : G →* (C(X, ℂ) →ₐ[ℂ] C(X, ℂ))) q q :=
    ⟨fun _ _ => Commute.all _ _, fun _ _ => rfl, fun _ _ => rfl⟩
  exact (map_k0Product (isCommutingPair_id G Y) q (fun _ _ => rfl) h a b).trans
    (k0Product_map (isCommutingPair_id G X) q (fun _ _ => rfl) q (fun _ _ => rfl) h a b).symm

/-- The pull-back of the trivial line. -/
theorem pull_one (f : C(X, Y)) : pull f (1 : SpaceK G Y) = 1 :=
  (map_idemClass _ _ _ _ _).trans
    (idemClass_of_eq _ _ _ _ _ (Matrix.map_one _ (map_zero _) (map_one _)))

/-- The pull-back as a homomorphism of rings. -/
def pullHom (f : C(X, Y)) : SpaceK G Y →+* SpaceK G X where
  __ := pull f
  map_one' := pull_one f
  map_mul' := pull_mul f

/-- The pull-back along a composite. -/
theorem pullHom_pull (f : C(X, Y)) (g : C(Y, Z)) (h : C(X, Z)) (hh : ∀ x, g (f x) = h x)
    (a : SpaceK G Z) : pullHom f (pull g a) = pull h a := by
  obtain rfl : g.comp f = h := ContinuousMap.ext hh
  exact k0_map_map _ _ _ _ _ a

section

variable (ℓ : SpaceK G (Circle × Circle)) {n : ℕ}

/-- The factor `ℓ(x_i, ∏ y_j ^ a_j)` of the classes of integral matrices. -/
def thetaFactor (i : Fin n) (a : Fin n → ℤ) : SpaceK G (Torus n) :=
  pull ⟨fun p => (p.1 i, ∏ j, p.2 j ^ a j), by fun_prop⟩ ℓ

theorem thetaClass_eq_prod (B : Matrix (Fin n) (Fin n) ℤ) :
    thetaClass ℓ B = ∏ i, thetaFactor ℓ i (B i) :=
  prod_eq _

variable {ℓ} (hℓ : IsTorusLine ℓ)

include hℓ

/-- The factors are additive in the second variable, up to the trivial line. -/
theorem thetaFactor_add (i : Fin n) (a b : Fin n → ℤ) :
    thetaFactor ℓ i (a + b) = thetaFactor ℓ i a + thetaFactor ℓ i b - 1 := by
  have h := congrArg (pullHom (X := Torus n) ⟨fun p => (p.1 i, ∏ j, p.2 j ^ a j, ∏ j, p.2 j ^ b j),
    by fun_prop⟩) hℓ.pull_mul_right
  rw [map_add, map_add, one_eq, map_one] at h
  rw [eq_sub_iff_add_eq]
  refine Eq.trans ?_ (h.trans ?_)
  · refine congrArg (· + 1) (pullHom_pull _ _ _ (fun p => Prod.ext rfl ?_) ℓ).symm
    simp [_root_.zpow_add, Finset.prod_mul_distrib]
  · exact congrArg₂ (· + ·) (pullHom_pull _ _ _ (fun _ => rfl) ℓ)
      (pullHom_pull _ _ _ (fun _ => rfl) ℓ)

/-- Products in the first variable. -/
theorem pull_mul_eq (f g h : C(X, Circle)) : pull ⟨fun x => (f x * g x, h x), by fun_prop⟩ ℓ =
    pull ⟨fun x => (f x, h x), by fun_prop⟩ ℓ * pull ⟨fun x => (g x, h x), by fun_prop⟩ ℓ := by
  have h := congrArg (pullHom (X := X) ⟨fun x => (f x, g x, h x), by fun_prop⟩) hℓ.pull_mul_left
  rw [mul_eq, map_mul] at h
  exact (pullHom_pull _ _ _ (fun _ => rfl) ℓ).symm.trans (h.trans (congrArg₂ (· * ·)
    (pullHom_pull _ _ _ (fun _ => rfl) ℓ) (pullHom_pull _ _ _ (fun _ => rfl) ℓ)))

variable {A : Type*} [AddCommGroup A] (N : SpaceK G (Torus n) →+ A)
  (h₀ : ∀ i w, pull ⟨fun p => (Function.update p.1 i 1, p.2), by fun_prop⟩ w = w → N w = 0)
  (h₁ : ∀ i j w, i ≠ j →
    pull ⟨fun p => (Function.update (Function.update p.1 i (p.1 i * p.1 j)) j 1, p.2),
      by fun_prop⟩ w = w → N w = 0)

include h₀ in
/-- Additivity in one row. -/
theorem map_prod_update_add [DecidableEq (Fin n)] (B : Fin n → Fin n → ℤ) (i : Fin n)
    (a b : Fin n → ℤ) : N (∏ k, thetaFactor ℓ k (Function.update B i (a + b) k)) =
      N (∏ k, thetaFactor ℓ k (Function.update B i a k)) +
        N (∏ k, thetaFactor ℓ k (Function.update B i b k)) := by
  have h (c : Fin n → ℤ) : ∏ k, thetaFactor ℓ k (Function.update B i c k) =
      thetaFactor ℓ i c * ∏ k ∈ Finset.univ.erase i, thetaFactor ℓ k (B k) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
  rw [h, h, h, thetaFactor_add hℓ, sub_mul, add_mul, map_sub, map_add, one_mul, sub_eq_self]
  exact h₀ i _ ((map_prod (pullHom _) _ _).trans (Finset.prod_congr rfl fun k hk =>
    pullHom_pull _ _ _ (fun p => by simp [Finset.ne_of_mem_erase hk]) ℓ))

include h₁ in
/-- The value is zero if two rows agree. -/
theorem map_prod_eq_zero (B : Fin n → Fin n → ℤ) {i j : Fin n} (h : B i = B j) (hij : i ≠ j) :
    N (∏ k, thetaFactor ℓ k (B k)) = 0 := by
  refine h₁ i j _ hij ((map_prod (pullHom _) _ _).trans ?_)
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
  simp only [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ hj,
    ← mul_assoc]
  let z : C(Torus n, Circle) := ⟨fun p => ∏ k, p.2 k ^ B i k, by fun_prop⟩
  let x (k : Fin n) : C(Torus n, Circle) := ⟨fun p => p.1 k, by fun_prop⟩
  have hx : thetaFactor ℓ i (B i) * thetaFactor ℓ j (B j) =
      pull ⟨fun p => (x i p * x j p, z p), by fun_prop⟩ ℓ := by
    rw [pull_mul_eq hℓ, ← h]
    rfl
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun k hk => ?_)
  · rw [hx]
    refine Eq.trans ?_ ((pull_mul_eq hℓ (x i * x j) 1 z).symm.trans ?_)
    · refine congrArg₂ (· * ·) (pullHom_pull _ _ _ (fun p => ?_) ℓ)
        (pullHom_pull _ _ _ (fun p => ?_) ℓ)
      · simp [x, z, hij]
      · simp [z, h]
    · congr 2
      simp
  · have hk' := Finset.mem_erase.1 hk
    exact pullHom_pull _ _ _ (fun p => congrArg (fun x : Circle => (x, ∏ j, p.2 j ^ B k j))
      ((Function.update_of_ne hk'.1 ..).trans
        (Function.update_of_ne (Finset.ne_of_mem_erase hk'.2) ..))) ℓ

end

/-- **The value at the line of type `B`.** An additive function that vanishes on the classes which
are constant along a circle of translations of the first factor takes the line of type `B` to
`det B` times its value on the line of type `1`. -/
theorem map_thetaClass_eq_det {ℓ : SpaceK G (Circle × Circle)} (hℓ : IsTorusLine ℓ) {n : ℕ}
    {A : Type*} [AddCommGroup A] (N : SpaceK G (Torus n) →+ A)
    (h₀ : ∀ i w, pull ⟨fun p => (Function.update p.1 i 1, p.2), by fun_prop⟩ w = w → N w = 0)
    (h₁ : ∀ i j w, i ≠ j →
      pull ⟨fun p => (Function.update (Function.update p.1 i (p.1 i * p.1 j)) j 1, p.2),
        by fun_prop⟩ w = w → N w = 0)
    (B : Matrix (Fin n) (Fin n) ℤ) : N (thetaClass ℓ B) = B.det • N (thetaClass ℓ 1) := by
  let f : (Fin n → ℤ) [⋀^Fin n]→ₗ[ℤ] A :=
    { toFun := fun B => N (∏ k, thetaFactor ℓ k (B k))
      map_update_add' := fun B i a b => map_prod_update_add hℓ N h₀ B i a b
      map_update_smul' := fun B i c a => map_zsmul (AddMonoidHom.mk' (fun a => N (∏ k,
        thetaFactor ℓ k (Function.update B i a k))) (map_prod_update_add hℓ N h₀ B i)) c a
      map_eq_zero_of_eq' := fun B i j => map_prod_eq_zero hℓ N h₁ B }
  have hf (B : Matrix (Fin n) (Fin n) ℤ) : N (thetaClass ℓ B) = f B :=
    congrArg N (thetaClass_eq_prod ℓ B)
  let b := Pi.basisFun ℤ (Fin n)
  have hb : (b : Fin n → Fin n → ℤ) = (1 : Matrix (Fin n) (Fin n) ℤ) := by
    ext i j
    simp [b, Matrix.one_apply, Pi.single_apply, eq_comm]
  have h : f = (LinearMap.toSpanSingleton ℤ A (f b)).compAlternatingMap detRowAlternating := by
    refine b.ext_alternating fun v hv => ?_
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective v (Finite.injective_iff_bijective.1 hv)
    have h1 : detRowAlternating (b : Fin n → Fin n → ℤ) = 1 :=
      (congrArg detRowAlternating hb).trans det_one
    change f (b ∘ σ) = detRowAlternating (b ∘ σ) • f b
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm, h1]
    simp [Units.smul_def]
  exact (hf B).trans ((DFunLike.congr_fun h B).trans
    (congrArg (B.det • ·) ((congrArg f hb).trans (hf 1).symm)))

end KTheory.SpaceK
