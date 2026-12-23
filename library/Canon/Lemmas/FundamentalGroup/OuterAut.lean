import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.PathClassCancel
import Canon.Lemmas.FundamentalGroup.Torus
import Mathlib.GroupTheory.Perm.Basic

/-!
# Maps of the circle and of the torus on fundamental groups, up to change of base point

A continuous map `φ` of a space to itself, followed by the change of base point along a path
from `φ x` back to `x`, acts on the fundamental group at `x`.  This file computes this action in
two cases, in terms of the isomorphisms `Circle.fundamentalGroupEquiv` and
`FundamentalGroup.torusEquiv` of the lemma library:

* `Circle.fundamentalGroupEquiv_mulEquivOfPath_map_inv`: the inversion of the circle acts on
  `ℤ` as the negation;
* `FundamentalGroup.torusEquiv_mulEquivOfPath_map`: a map `(a, b) ↦ (a, aⁿ b)` of the torus
  acts on `ℤ × ℤ` as `(k, l) ↦ (k, n k + l)`.

It also contains two rules of calculation with homotopy classes of paths (reversing twice,
reversing a composite), and three remarks on groups: conjugation by a transposition of three
letters is not the identity, the conjugation by an element is the identity exactly when the
element is central, and a homomorphism to a commutative group takes the same value on conjugate
elements.
-/

open unitInterval

namespace Path.Homotopic.Quotient

variable {X : Type*} [TopologicalSpace X]

/-- Reversing a path class twice gives it back. -/
theorem symm_symm_eq {x y : X} (P : Path.Homotopic.Quotient x y) : P.symm.symm = P := by
  induction P using Path.Homotopic.Quotient.ind with
  | mk p => rw [← mk_symm, ← mk_symm, Path.symm_symm]

/-- The reverse of a composite is the composite of the reverses, in the opposite order. -/
theorem symm_trans_eq {x y z : X} (P : Path.Homotopic.Quotient x y)
    (Q : Path.Homotopic.Quotient y z) : (P.trans Q).symm = Q.symm.trans P.symm := by
  induction P using Path.Homotopic.Quotient.ind with
  | mk p =>
    induction Q using Path.Homotopic.Quotient.ind with
    | mk q => rw [← mk_trans, ← mk_symm, Path.trans_symm, mk_trans, mk_symm, mk_symm]

end Path.Homotopic.Quotient

/-- Conjugation by the transposition `(0 1)` of three letters is not the identity
automorphism. -/
theorem Equiv.Perm.conj_swap_zero_one_ne_one :
    MulAut.conj (Equiv.swap (0 : Fin 3) 1) ≠ 1 := by
  intro h
  have := DFunLike.congr_fun h (Equiv.swap 1 2)
  revert this
  simp only [MulAut.conj_apply, MulAut.one_apply]
  decide

/-- The elements whose conjugation is the identity automorphism are the central ones. -/
theorem MulAut.ker_conj_eq_center (H : Type*) [Group H] :
    (MulAut.conj : H →* MulAut H).ker = Subgroup.center H := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
  constructor
  · intro h y
    have := DFunLike.congr_fun h y
    rw [MulAut.conj_apply, MulAut.one_apply] at this
    rw [← this, inv_mul_cancel_right, this]
  · intro h
    refine MulEquiv.ext fun y => ?_
    rw [MulAut.conj_apply, MulAut.one_apply, ← h y, mul_inv_cancel_right]

/-- A homomorphism to a commutative group does not see conjugation, also when the product is
the opposite one. -/
theorem MulOpposite.map_unop_conj_eq {G A F : Type*} [Group G] [CommGroup A] [FunLike F G A]
    [MonoidHomClass F G A] (φ : F) (g y : Gᵐᵒᵖ) : φ (g * y * g⁻¹).unop = φ y.unop := by
  rw [MulOpposite.unop_mul, MulOpposite.unop_mul, MulOpposite.unop_inv, map_mul, map_mul,
    map_inv, mul_comm, mul_assoc, mul_inv_cancel, mul_one]

namespace Circle

/-- The inversion of the circle, followed by any change of base point back to the original
base point, reverses winding numbers. -/
theorem fundamentalGroupEquiv_mulEquivOfPath_map_inv (z : Circle)
    (γ : Path ((Homeomorph.inv Circle) z) z) (p : FundamentalGroup Circle z) :
    fundamentalGroupEquiv z (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
      (FundamentalGroup.map ((Homeomorph.inv Circle : Circle ≃ₜ Circle) : C(Circle, Circle)) z p)) =
      (fundamentalGroupEquiv z p)⁻¹ := by
  have key₁ : fundamentalGroupEquiv ((zpowMap (-1)) z) (FundamentalGroup.map (zpowMap (-1)) z p) =
      (fundamentalGroupEquiv z p)⁻¹ := fundamentalGroupEquiv_map_inv z p
  have key₂ : ∀ (φ : C(Circle, Circle)), φ = zpowMap (-1) → ∀ γ : Path (φ z) z,
      fundamentalGroupEquiv z (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
        (FundamentalGroup.map φ z p)) = (fundamentalGroupEquiv z p)⁻¹ := by
    rintro φ rfl γ
    rw [fundamentalGroupEquiv_mulEquivOfPath]
    exact key₁
  exact key₂ ((Homeomorph.inv Circle : Circle ≃ₜ Circle) : C(Circle, Circle))
    (ContinuousMap.ext fun w => (zpow_neg_one w).symm) γ

end Circle

namespace FundamentalGroup

/-- Independence of the base point: carrying a loop class of the torus along a path does not
change its pair of winding numbers. -/
theorem torusEquiv_mulEquivOfPath {z w z' w' : Circle} (q : Path (z, w) (z', w'))
    (α : FundamentalGroup (Circle × Circle) (z, w)) :
    torusEquiv z' w' (fundamentalGroupMulEquivOfPath q α) = torusEquiv z w α := by
  refine Prod.ext ?_ ?_
  · rw [torusEquiv_fst, torusEquiv_fst, map_fundamentalGroupMulEquivOfPath]
    exact Circle.fundamentalGroupEquiv_mulEquivOfPath _ _
  · rw [torusEquiv_snd, torusEquiv_snd, map_fundamentalGroupMulEquivOfPath]
    exact Circle.fundamentalGroupEquiv_mulEquivOfPath _ _

/-- A map `(a, b) ↦ (a, aⁿ b)` of the torus acts on pairs of winding numbers as
`(k, l) ↦ (k, n k + l)`. -/
theorem torusEquiv_map_of_forall (φ : C(Circle × Circle, Circle × Circle)) (n : ℤ)
    (hφ : ∀ a b : Circle, φ (a, b) = (a, a ^ n * b)) (z w : Circle)
    (α : FundamentalGroup (Circle × Circle) (z, w)) :
    torusEquiv (φ (z, w)).1 (φ (z, w)).2 (map φ (z, w) α) =
      ((torusEquiv z w α).1, (torusEquiv z w α).1 ^ n * (torusEquiv z w α).2) := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (toPath α)
  obtain ⟨Γ₁, h₁⟩ := Circle.isAddQuotientCoveringMap_exp.exists_lift (γ.map continuous_fst)
  obtain ⟨Γ₂, h₂⟩ := Circle.isAddQuotientCoveringMap_exp.exists_lift (γ.map continuous_snd)
  set k : ℤ := Multiplicative.toAdd (torusEquiv z w
    (fromPath (Path.Homotopic.Quotient.mk γ))).1 with hk
  set l : ℤ := Multiplicative.toAdd (torusEquiv z w
    (fromPath (Path.Homotopic.Quotient.mk γ))).2 with hl
  have h := (torusEquiv_apply_eq_iff γ Γ₁ Γ₂ h₁ h₂ k l).1 rfl
  have h' : torusEquiv (φ (z, w)).1 (φ (z, w)).2
      (fromPath (Path.Homotopic.Quotient.mk (γ.map φ.continuous))) =
      (Multiplicative.ofAdd k, Multiplicative.ofAdd (n * k + l)) := by
    refine (torusEquiv_apply_eq_iff (γ.map φ.continuous) Γ₁
      ⟨fun t => n • Γ₁ t + Γ₂ t, by fun_prop⟩ (fun t => ?_) (fun t => ?_) k (n * k + l)).2
      ⟨h.1, ?_⟩
    · rw [Path.map_coe, Function.comp_apply, ← Prod.mk.eta (p := γ t), hφ]
      exact h₁ t
    · rw [Path.map_coe, Function.comp_apply, ← Prod.mk.eta (p := γ t), hφ]
      show Circle.exp (n • Γ₁ t + Γ₂ t) = (γ t).1 ^ n * (γ t).2
      rw [Circle.exp_add, Circle.exp_zsmul]
      exact congrArg₂ (fun a b => a ^ n * b) (h₁ t) (h₂ t)
    · show n • Γ₁ 1 + Γ₂ 1 = n • Γ₁ 0 + Γ₂ 0 + ((n * k + l : ℤ) : ℝ) * (2 * Real.pi)
      rw [h.1, h.2]
      push_cast
      simp only [zsmul_eq_mul]
      ring
  exact h'

/-- A map `(a, b) ↦ (a, aⁿ b)` of the torus, followed by any change of base point back to the
original base point, acts on pairs of winding numbers as `(k, l) ↦ (k, n k + l)`. -/
theorem torusEquiv_mulEquivOfPath_map (φ : C(Circle × Circle, Circle × Circle)) (n : ℤ)
    (hφ : ∀ a b : Circle, φ (a, b) = (a, a ^ n * b)) (z w : Circle)
    (γ : Path (φ (z, w)) (z, w)) (α : FundamentalGroup (Circle × Circle) (z, w)) :
    torusEquiv z w (fundamentalGroupMulEquivOfPath γ (map φ (z, w) α)) =
      ((torusEquiv z w α).1, (torusEquiv z w α).1 ^ n * (torusEquiv z w α).2) := by
  rw [← torusEquiv_map_of_forall φ n hφ z w α]
  exact torusEquiv_mulEquivOfPath (z := (φ (z, w)).1) (w := (φ (z, w)).2) γ _

end FundamentalGroup
