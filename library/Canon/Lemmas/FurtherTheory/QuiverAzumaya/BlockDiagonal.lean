/-
The diagonal entries of the block homomorphisms on the generators of a quiver.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.LambdaCartan

/-!
# The diagonal entries of the block homomorphisms

The diagonal entries of `Λ^±_v` multiply an entry of a matrix that they transform by blocks by a
power of `q`, the two signs by inverse powers.
-/

namespace FurtherTheory.QuiverAzumaya

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius

variable {k : Type*} [Field k] {V : Type*} [DecidableEq V] {d : V → ℕ}

/-- The weight of a basis vector `i` at the vertex `r` for the index `a` of the vertex `v`: `q` if
they are equal and `1` otherwise. -/
def legWeight (q : kˣ) {v : V} (a : Fin (d v)) (r : V) (i : Fin (d r)) : kˣ :=
  if r = v ∧ (i : ℕ) = a then q else 1

/-- The diagonal entries of the blocks. -/
theorem vertexFamily_glBlock_apply_self (q : kˣ) (σ : Bool) {v : V} (a : Fin (d v)) (r : V)
    (i u : Fin (d r)) : vertexFamily d v (glBlock q (d v) σ) r i u a a =
      if u = i then ((if σ then legWeight q a r i else (legWeight q a r i)⁻¹ : kˣ) : k) else 0 := by
  by_cases hr : r = v
  · subst hr
    rw [vertexFamily_self]
    cases σ
    · rw [glBlock_false_apply, if_neg (c := u = a ∧ _) (by grind), add_zero]
      by_cases hu : u = i <;> by_cases ha : a = i <;> simp [hu, ha, legWeight, eq_comm]
      rw [if_neg fun h => ha (Fin.ext h.symm), Units.val_one]
    · rw [glBlock_true_apply, if_neg (c := u = a ∧ _) (by grind), add_zero]
      by_cases hu : u = i <;> by_cases ha : a = i <;> simp [hu, ha, legWeight]
      rw [if_neg fun h => ha (Fin.ext h.symm), Units.val_one]
  · rw [vertexFamily_ne d v _ hr]
    by_cases hu : u = i
    · subst hu
      cases σ <;> simp [legWeight, hr]
    · rw [Matrix.one_apply_ne (Ne.symm hu), if_neg hu, Matrix.zero_apply]

variable {q : kˣ} {A : Type*} [Ring A] [Algebra k A] {v r c : V} {σ : Bool}
  {Λ : A →ₐ[k] Matrix (Fin (d v)) (Fin (d v)) A} {P : Matrix (Fin (d r)) (Fin (d c)) A}

/-- The diagonal entries of `Λ^±_v` on the entries of a matrix. -/
theorem IsGauged.apply_self (h : IsGauged Λ (vertexFamily d v (glBlock q (d v) σ) r)
    (vertexFamily d v (glBlock q⁻¹ (d v) σ) c) P) (i : Fin (d r)) (j : Fin (d c))
    (a : Fin (d v)) : Λ (P i j) a a =
      ((if σ then legWeight q a r i * (legWeight q a c j)⁻¹ else
        legWeight q a c j * (legWeight q a r i)⁻¹ : kˣ) : k) • P i j := by
  rw [h.apply]
  have key : ∀ u w, (vertexFamily d v (glBlock q (d v) σ) r i u *
      vertexFamily d v (glBlock q⁻¹ (d v) σ) c w j) a a =
      vertexFamily d v (glBlock q (d v) σ) r i u a a *
        vertexFamily d v (glBlock q⁻¹ (d v) σ) c w j a a := fun u w => by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_single a (fun b _ hb => ?_) (by simp)
    rcases lt_or_gt_of_ne ((side_injective σ).ne hb) with hs | hs
    · rw [blockTriangular_vertexFamily v r σ σ (.inl rfl) q (.inl rfl) i u hs, zero_mul]
    · rw [blockTriangular_vertexFamily v c σ σ (.inl rfl) q⁻¹ (.inr rfl) w j hs, mul_zero]
  simp only [key, vertexFamily_glBlock_apply_self]
  rw [Finset.sum_eq_single i (fun u _ hu => Finset.sum_eq_zero fun w _ => by simp [hu]) (by simp),
    Finset.sum_eq_single j (fun w _ hw => by simp [hw.symm]) (by simp), if_pos rfl, if_pos rfl]
  congr 1
  have hq : legWeight q⁻¹ a c j = (legWeight q a c j)⁻¹ := by
    unfold legWeight
    split_ifs <;> simp
  cases σ
  · simp only [hq, Bool.false_eq_true, if_false, inv_inv, Units.val_mul]
    exact mul_comm _ _
  · simp [hq]

end FurtherTheory.QuiverAzumaya
