/-
The triangles of the subdivision of matched bent surfaces have reversed orientations.
-/
import Canon.Lemmas.Kleinian.Gluing.Pairing.CellPiece
import Canon.Lemmas.Kleinian.Gluing.Pairing.Midpoints
import Canon.Lemmas.Kleinian.Gluing.Pairing.Orientation

/-!
# The orientation of the subdivided flags

The three triangles cut from one half of a flag by midpoints span, with the normal of their plane,
negative multiples of the volume of the flag.  So on two matched surfaces whose flags have opposite
orientations the linear map between corresponding triangles that keeps the normal reverses the
orientation.

## Main results

* `Kleinian.Gluing.Pairing.exists_det_neg`: the map between two oppositely oriented frames.
* `Kleinian.Gluing.Pairing.IsMatchedFrames.isReversedPair_midPos`: the triangles are reversed.
-/

open Set Relation
open Hyperbolic Hyperbolic.UpperHalfSpace

noncomputable section

namespace Kleinian.Gluing.Pairing

/-- Two bases with volumes of opposite signs differ by a map reversing the orientation. -/
theorem exists_det_neg {a b c d a' b' c' d' : Fin 4 → ℝ}
    (h : vol4 a b c d * vol4 a' b' c' d' < 0) :
    ∃ L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ),
      LinearMap.det L < 0 ∧ L a = a' ∧ L b = b' ∧ L c = c' ∧ L d = d' := by
  obtain ⟨hli, hsp⟩ := ((Pi.basisFun ℝ (Fin 4)).is_basis_iff_det (v := ![a, b, c, d])).2
    (left_ne_zero_of_mul h.ne).isUnit
  let B := Module.Basis.mk hli hsp.ge
  let L := B.constr ℕ ![a', b', c', d']
  have hB : ∀ i, L (![a, b, c, d] i) = ![a', b', c', d'] i := fun i => by
    rw [← Module.Basis.mk_apply hli hsp.ge i]
    exact B.constr_basis ℕ _ i
  refine ⟨L, ?_, hB 0, hB 1, hB 2, hB 3⟩
  have hdet := (Pi.basisFun ℝ (Fin 4)).det_comp L ![a, b, c, d]
  rw [show (L ∘ ![a, b, c, d]) = ![a', b', c', d'] from funext hB] at hdet
  simp only [vol4, hdet] at h
  rw [mul_left_comm] at h
  exact neg_of_mul_neg_left h (mul_self_nonneg _)

/-- The volumes of the triangles cut from half of a triangle. -/
theorem vol4_midVector (x y z ν : Fin 4 → ℝ) :
    vol4 x (midVector x (midVector y z)) (midVector x y) ν =
        -((-lorentz x (midVector y z))⁻¹ * (-lorentz x y)⁻¹ * (-lorentz y z)⁻¹) * vol4 x y z ν ∧
      vol4 (midVector x y) (midVector x (midVector y z)) (midVector y z) ν =
        -((-lorentz x (midVector y z))⁻¹ * (-lorentz x y)⁻¹ * (-lorentz y z)⁻¹) * vol4 x y z ν ∧
      vol4 (midVector x y) (midVector y z) y ν =
        -((-lorentz x y)⁻¹ * (-lorentz y z)⁻¹) * vol4 x y z ν := by
  simp only [midVector]
  generalize (-lorentz x ((-lorentz y z)⁻¹ • (y + z)))⁻¹ = p
  generalize (-lorentz x y)⁻¹ = q
  generalize (-lorentz y z)⁻¹ = r
  simp only [vol4, Pi.basisFun_det_apply]
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring

variable {ι : Type*} {P P' : RightAngledWalls ι} {A : Set ι} {C C' : ι → Fin 4 → ℝ}

namespace IsMatchedFrames

variable (h : IsMatchedFrames P P' A C C')
  (hsign : ∀ u v w, u ∈ A → IsOrth P u v → IsOrth P v w → IsOrth P w u →
    vol4 (P.wall u).normalVector (P.wall v).normalVector (P.wall w).normalVector
        (toHyperboloid basePoint) *
      vol4 (P'.wall u).normalVector (P'.wall v).normalVector (P'.wall w).normalVector
        (toHyperboloid basePoint) < 0)
  (hlink : ∀ u ∈ A, ∀ v ∈ A, ReflTransGen (fun x y => y ∈ A ∧ IsOrth P x y) u v)
  {u₀ v₀ w₀ : ι} (hu₀ : u₀ ∈ A) (huv : IsOrth P u₀ v₀) (hvw : IsOrth P v₀ w₀)
  (hwu : IsOrth P w₀ u₀)
include h hsign hlink hu₀ huv hvw hwu

open Classical in
/-- **The triangles of the subdivision are reversed.** -/
theorem isReversedPair_midPos {n : ι} {s t : Finset ι} (hf : IsFlag P A n s t)
    {c : Finset (Finset (ι ⊕ Finset ι))}
    (hc : c = {{Sum.inl n}, {Sum.inl n, Sum.inr s, Sum.inr t}, {Sum.inl n, Sum.inr s}} ∨
      c = {{Sum.inl n, Sum.inr s}, {Sum.inl n, Sum.inr s, Sum.inr t}, {Sum.inr s, Sum.inr t}} ∨
      c = {{Sum.inl n, Sum.inr s}, {Sum.inr s, Sum.inr t}, {Sum.inr s}}) :
    IsReversedPair P P' (midPos P C) (midPos P' C') c {n} := by
  have hne : s ≠ t := hf.2.2.2.1
  have hf' := h.isFlag_iff.1 hf
  have hvol := h.vol4_flag_mul_neg hsign hlink hu₀ huv hvw hwu hf
  obtain ⟨p₁, -, p₃⟩ := h.left.lorentz_flag_neg hf
  obtain ⟨q₁, -, q₃⟩ := h.right.lorentz_flag_neg hf'
  obtain ⟨v₁, v₂, v₃⟩ := vol4_midVector (C n) (cornerVector P s) (cornerVector P t)
    (P.wall n).normalVector
  obtain ⟨w₁, w₂, w₃⟩ := vol4_midVector (C' n) (cornerVector P' s) (cornerVector P' t)
    (P'.wall n).normalVector
  have kp : 0 < (-lorentz (C n) (cornerVector P s))⁻¹ *
      (-lorentz (cornerVector P s) (cornerVector P t))⁻¹ :=
    mul_pos (inv_pos.2 (neg_pos.2 p₁)) (inv_pos.2 (neg_pos.2 p₃))
  have kq : 0 < (-lorentz (C' n) (cornerVector P' s))⁻¹ *
      (-lorentz (cornerVector P' s) (cornerVector P' t))⁻¹ :=
    mul_pos (inv_pos.2 (neg_pos.2 q₁)) (inv_pos.2 (neg_pos.2 q₃))
  have mp := inv_pos.2 (neg_pos.2 (h.left.lorentz_centre_midVector_neg hf))
  have mq := inv_pos.2 (neg_pos.2 (h.right.lorentz_centre_midVector_neg hf'))
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := midPos_flag (P := P) (C := C) n hne
  obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := midPos_flag (P := P') (C := C') n hne
  rcases hc with rfl | rfl | rfl
  · obtain ⟨L, hL, l₁, l₂, l₃, l₄⟩ := exists_det_neg (a := midPos P C {Sum.inl n})
      (b := midPos P C {Sum.inl n, Sum.inr s, Sum.inr t})
      (c := midPos P C {Sum.inl n, Sum.inr s}) (d := (P.wall n).normalVector)
      (a' := midPos P' C' {Sum.inl n})
      (b' := midPos P' C' {Sum.inl n, Sum.inr s, Sum.inr t})
      (c' := midPos P' C' {Sum.inl n, Sum.inr s}) (d' := (P'.wall n).normalVector) (by
        rw [e₁, e₂, e₃, f₁, f₂, f₃, v₁, w₁, mul_mul_mul_comm, neg_mul_neg, mul_assoc _ _ (_⁻¹)]
        exact mul_neg_of_pos_of_neg (mul_pos (mul_pos mp kp)
          (by rw [mul_assoc]; exact mul_pos mq kq)) hvol)
    exact ⟨L, hL, by simp [l₁, l₂, l₃], by simpa using l₄⟩
  · obtain ⟨L, hL, l₁, l₂, l₃, l₄⟩ := exists_det_neg (a := midPos P C {Sum.inl n, Sum.inr s})
      (b := midPos P C {Sum.inl n, Sum.inr s, Sum.inr t})
      (c := midPos P C {Sum.inr s, Sum.inr t}) (d := (P.wall n).normalVector)
      (a' := midPos P' C' {Sum.inl n, Sum.inr s})
      (b' := midPos P' C' {Sum.inl n, Sum.inr s, Sum.inr t})
      (c' := midPos P' C' {Sum.inr s, Sum.inr t}) (d' := (P'.wall n).normalVector) (by
        rw [e₃, e₂, e₄, f₃, f₂, f₄, v₂, w₂, mul_mul_mul_comm, neg_mul_neg, mul_assoc _ _ (_⁻¹)]
        exact mul_neg_of_pos_of_neg (mul_pos (mul_pos mp kp)
          (by rw [mul_assoc]; exact mul_pos mq kq)) hvol)
    exact ⟨L, hL, by simp [l₁, l₂, l₃], by simpa using l₄⟩
  · obtain ⟨L, hL, l₁, l₂, l₃, l₄⟩ := exists_det_neg (a := midPos P C {Sum.inl n, Sum.inr s})
      (b := midPos P C {Sum.inr s, Sum.inr t}) (c := midPos P C {Sum.inr s})
      (d := (P.wall n).normalVector) (a' := midPos P' C' {Sum.inl n, Sum.inr s})
      (b' := midPos P' C' {Sum.inr s, Sum.inr t}) (c' := midPos P' C' {Sum.inr s})
      (d' := (P'.wall n).normalVector) (by
        rw [e₃, e₄, e₅, f₃, f₄, f₅, v₃, w₃, mul_mul_mul_comm, neg_mul_neg]
        exact mul_neg_of_pos_of_neg (mul_pos kp kq) hvol)
    exact ⟨L, hL, by simp [l₁, l₂, l₃], by simpa using l₄⟩

end IsMatchedFrames

end Kleinian.Gluing.Pairing
