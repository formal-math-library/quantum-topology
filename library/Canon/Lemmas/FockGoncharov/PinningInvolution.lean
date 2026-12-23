/-
The involution of a pinning and the contragredient.
-/
import Canon.Lemmas.FockGoncharov.DualFlag
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The involution of a pinning

The involution `*` of a group with a pinning exchanges the simple root subgroups of opposite
simple roots and carries an element `h` of the torus to `w₀⁻¹ h⁻¹ w₀`. In `PGL_m` the standard
pinning is given by the matrices `1 + a E_{i,i+1}` and `1 + a E_{i+1,i}` and the diagonal torus,
and the longest element `w₀` of the Weyl group lifts to an antidiagonal matrix with alternating
signs.

* `FockGoncharov.longestLift`: the lift `w̄₀` of `w₀`.
* `FockGoncharov.rootElement`, `FockGoncharov.torusGL`: the root subgroups and the torus.
* `FockGoncharov.isPinningInvolution_iff`: **the involution `*` of `PGL_m` is the contragredient
  `g ↦ (gᵀ)⁻¹` followed by the conjugation with the lift of `w₀`.**
-/

open Matrix
open scoped MatrixGroups

namespace FockGoncharov

variable {K : Type*} [Field K] {m : ℕ}

/-- The invertible diagonal matrix with the entries `d`. -/
def torusGL (d : Fin m → Kˣ) : GL (Fin m) K where
  val := diagonal fun i => (d i : K)
  inv := diagonal fun i => ((d i)⁻¹ : Kˣ)
  val_inv := by simp
  inv_val := by simp

/-- The lift `w̄₀` of the longest element of the Weyl group: the antidiagonal matrix with the
entries `1, -1, 1, …`, from the first row to the last. -/
def longestLift (K : Type*) [Field K] (m : ℕ) : GL (Fin m) K :=
  torusGL (fun i => (-1) ^ (i : ℕ)) * permGL Fin.revPerm

/-- The entries of `w̄₀`. -/
theorem longestLift_apply (i j : Fin m) :
    (longestLift K m : Matrix (Fin m) (Fin m) K) i j = if i.rev = j then (-1) ^ (i : ℕ) else 0 := by
  rw [longestLift, mul_permGL]
  simp [torusGL, diagonal_apply, Fin.rev_eq_iff]

/-- Multiplication with `w̄₀` on the left turns the rows about. -/
theorem longestLift_mul_apply (A : Matrix (Fin m) (Fin m) K) (i j : Fin m) :
    ((longestLift K m : Matrix (Fin m) (Fin m) K) * A) i j = (-1) ^ (i : ℕ) * A i.rev j := by
  simp [Matrix.mul_apply, longestLift_apply]

/-- Multiplication with `w̄₀` on the right turns the columns about. -/
theorem mul_longestLift_apply (A : Matrix (Fin m) (Fin m) K) (i j : Fin m) :
    (A * (longestLift K m : Matrix (Fin m) (Fin m) K)) i j = A i j.rev * (-1) ^ (j.rev : ℕ) := by
  simp [Matrix.mul_apply, longestLift_apply, Fin.rev_eq_iff]

/-- The element `1 + a E_{ij}` of `PGL_m`, of the root subgroup of `e_i - e_j`. -/
def rootElement {i j : Fin m} (h : i ≠ j) (a : K) : PGL(m, K) :=
  ProjGenLinGroup.mk (SpecialLinearGroup.toGL (SpecialLinearGroup.transvection h a))

/-- The contragredient of a root element, followed by the conjugation with the lift of `w₀`. -/
theorem conj_contragredient_rootElement {i j : Fin m} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i)
    (hij : i ≠ j) (a : K) :
    ProjGenLinGroup.mk (longestLift K m) * contragredient (rootElement hij a) *
      (ProjGenLinGroup.mk (longestLift K m))⁻¹ =
      rootElement (i := j.rev) (j := i.rev) (by simpa using hij.symm) a := by
  rw [rootElement, contragredient_mk, mul_inv_eq_iff_eq_mul, rootElement, ← map_mul, ← map_mul]
  refine congrArg _ (Units.ext ?_)
  ext k l
  rw [Units.val_mul, Units.val_mul, longestLift_mul_apply, mul_longestLift_apply]
  have e : (((SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij a))⁻¹ : GL (Fin m) K) :
      Matrix (Fin m) (Fin m) K) = 1 + single i j (-a) := by
    rw [← map_inv, SpecialLinearGroup.transvection_inv]
    rfl
  change _ * ((((SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij a))⁻¹ :
    GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) l k.rev =
    ((1 : Matrix (Fin m) (Fin m) K) + single j.rev i.rev a) k l.rev * _
  rw [e, Matrix.add_apply, Matrix.add_apply, one_apply, one_apply, single_apply, single_apply]
  rcases eq_or_ne l k.rev with rfl | hl
  · have h₁ : ¬ (i = k.rev ∧ j = k.rev) := fun h => hij (h.1.trans h.2.symm)
    have h₂ : ¬ (j.rev = k ∧ i.rev = k) := fun h => hij (Fin.rev_injective (h.2.trans h.1.symm))
    simp [h₁, h₂]
  have hk : k ≠ l.rev := fun h => hl (by simp [h])
  by_cases h₁ : i = l ∧ j = k.rev
  · obtain ⟨rfl, rfl⟩ := h₁
    have e : (i.rev : ℕ) = k + 1 ∨ (k : ℕ) = i.rev + 1 := by
      rw [Fin.val_rev] at h ⊢
      omega
    rcases e with e | e <;> simp [hl, hk, e, pow_succ, mul_comm, -Fin.val_rev]
  · have h₂ : ¬ (j.rev = k ∧ i = l) := fun h => h₁ ⟨h.2, by simp [← h.1]⟩
    simp [hl, hk, h₁, h₂]

/-- The class of the lift of `w₀` is its own inverse. -/
theorem mk_longestLift_mul_self :
    ProjGenLinGroup.mk (longestLift K m) * ProjGenLinGroup.mk (longestLift K m) = 1 := by
  rw [← map_mul, ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.center_eq_range_scalar]
  refine ⟨(-1) ^ (m - 1), Units.ext ?_⟩
  ext i j
  rw [Units.val_mul, longestLift_mul_apply, longestLift_apply, Fin.rev_rev,
    GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, diagonal_apply]
  have e : (i : ℕ) + i.rev = m - 1 := by
    rw [Fin.val_rev]
    omega
  split_ifs <;> simp [← pow_add, e, -Fin.val_rev]

/-- The contragredient of an element of the torus, followed by the conjugation with the lift of
`w₀`. -/
theorem conj_contragredient_torus (d : Fin m → Kˣ) :
    ProjGenLinGroup.mk (longestLift K m) * contragredient (ProjGenLinGroup.mk (torusGL d)) *
      (ProjGenLinGroup.mk (longestLift K m))⁻¹ =
      (ProjGenLinGroup.mk (longestLift K m))⁻¹ * (ProjGenLinGroup.mk (torusGL d))⁻¹ *
        ProjGenLinGroup.mk (longestLift K m) := by
  rw [inv_eq_of_mul_eq_one_left mk_longestLift_mul_self, contragredient_mk, ← map_inv]
  congr 3
  exact Units.ext (diagonal_transpose _)

/-- A root element is the commutator of two shorter ones. -/
theorem transvection_commutator {i j k : Fin m} (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) (a : K) :
    SpecialLinearGroup.transvection hij a =
      SpecialLinearGroup.transvection hik a * SpecialLinearGroup.transvection hkj 1 *
        (SpecialLinearGroup.transvection hik a)⁻¹ * (SpecialLinearGroup.transvection hkj 1)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]
  refine Subtype.ext ?_
  simp [SpecialLinearGroup.transvection_coe, mul_add, add_mul, hkj.symm, hij.symm]
  abel

/-- The simple root subgroups and the torus generate the group. -/
theorem eq_top_of_pinning {H : Subgroup PGL(m, K)}
    (h : ∀ (i j : Fin m) (hij : i ≠ j), (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
      ∀ a : K, rootElement hij a ∈ H) (hd : ∀ d, ProjGenLinGroup.mk (torusGL d) ∈ H) : H = ⊤ := by
  have hr (n : ℕ) : ∀ (i j : Fin m) (hij : i ≠ j),
      (i : ℕ) + (n + 1) = j ∨ (j : ℕ) + (n + 1) = i → ∀ a : K, rootElement hij a ∈ H := by
    induction n with
    | zero => exact h
    | succ n ih =>
      intro i j hij hn a
      obtain ⟨k, hk, hk'⟩ : ∃ k : Fin m, ((i : ℕ) + 1 = k ∨ (k : ℕ) + 1 = i) ∧
          ((k : ℕ) + (n + 1) = j ∨ (j : ℕ) + (n + 1) = k) := by
        rcases hn with hn | hn
        · exact ⟨⟨i + 1, by omega⟩, .inl rfl, .inl (by simp; omega)⟩
        · exact ⟨⟨i - 1, by omega⟩, .inr (by simp; omega), .inr (by simp; omega)⟩
      have hik : i ≠ k := fun e => by subst e; omega
      have hkj : k ≠ j := fun e => by subst e; omega
      rw [rootElement, transvection_commutator hik hkj hij, map_mul, map_mul, map_mul, map_mul,
        map_mul, map_mul, map_inv, map_inv, map_inv, map_inv]
      exact H.mul_mem (H.mul_mem (H.mul_mem (h i k hik hk a) (ih k j hkj hk' 1))
        (H.inv_mem (h i k hik hk a))) (H.inv_mem (ih k j hkj hk' 1))
  refine eq_top_iff.2 fun A _ => ?_
  induction A using ProjGenLinGroup.induction_on with
  | mk g =>
    refine diagonal_transvection_induction_of_det_ne_zero
      (fun M => ∀ g : GL (Fin m) K, (g : Matrix (Fin m) (Fin m) K) = M → ProjGenLinGroup.mk g ∈ H)
      g.1 g.det.ne_zero (fun D hD g hg => ?_) (fun t g hg => ?_)
      (fun A B hA hB ihA ihB g hg => ?_) g rfl
    · rw [det_diagonal, Finset.prod_ne_zero_iff] at hD
      rw [show g = torusGL fun i => Units.mk0 (D i) (hD i (Finset.mem_univ i)) from Units.ext hg]
      exact hd _
    · obtain ⟨i, j, hij, c⟩ := t
      rw [show g = SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij c) from
        Units.ext hg]
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
      · exact hr (j - i - 1) i j hij (by omega) c
      · exact hr (i - j - 1) i j hij (by omega) c
    · rw [show g = .mkOfDetNeZero A hA * .mkOfDetNeZero B hB from Units.ext hg, map_mul]
      exact H.mul_mem (ihA _ rfl) (ihB _ rfl)

/-- **The involution `*` of `PGL_m` is the contragredient followed by a conjugation.** A
homomorphism of `PGL_m` carries the simple root subgroups to those of the opposite simple roots,
`1 + a E_{ij}` to `1 + a E_{j*,i*}` with `i* = m - 1 - i` for `i` and `j` neighbours, and every
element `h` of the diagonal torus to `w̄₀⁻¹ h⁻¹ w̄₀`, if and only if it is
`g ↦ w̄₀ (gᵀ)⁻¹ w̄₀⁻¹`. -/
theorem isPinningInvolution_iff (σ : PGL(m, K) →* PGL(m, K)) :
    ((∀ (i j : Fin m) (hij : i ≠ j), (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i → ∀ a : K,
        σ (rootElement hij a) = rootElement (Fin.rev_injective.ne hij.symm) a) ∧
      ∀ d, σ (ProjGenLinGroup.mk (torusGL d)) =
        (ProjGenLinGroup.mk (longestLift K m))⁻¹ * (ProjGenLinGroup.mk (torusGL d))⁻¹ *
          ProjGenLinGroup.mk (longestLift K m)) ↔
      ∀ g, σ g = ProjGenLinGroup.mk (longestLift K m) * contragredient g *
        (ProjGenLinGroup.mk (longestLift K m))⁻¹ := by
  refine ⟨fun h g => ?_, fun h => ⟨fun i j hij hn a => ?_, fun d => ?_⟩⟩
  · have e := eq_top_of_pinning (H := σ.eqLocus ((MulAut.conj
        (ProjGenLinGroup.mk (longestLift K m))).toMonoidHom.comp contragredient))
      (fun i j hij hn a => (h.1 i j hij hn a).trans
        (conj_contragredient_rootElement hn hij a).symm)
      fun d => (h.2 d).trans (conj_contragredient_torus d).symm
    exact (e ▸ Subgroup.mem_top g : g ∈ σ.eqLocus _)
  · rw [h, conj_contragredient_rootElement hn]
  · rw [h, conj_contragredient_torus]

end FockGoncharov
