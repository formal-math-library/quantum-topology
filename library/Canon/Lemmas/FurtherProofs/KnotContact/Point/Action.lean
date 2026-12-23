/-
The loops round the strands of a braid act on the cords to and from a point.
-/
import Canon.Lemmas.Braid.StrandConjugator
import Canon.Lemmas.FurtherProofs.KnotContact.Point.Frame

/-!
# The loops round the strands

Covectors `v` and vectors `u` with the product `1 - m` give invertible operators `x ↦ x - (x u) v`
and `y ↦ y - u (v y)` of the modules, adjoint to each other.  For a frame these are the actions of
the loops round the strands, and words move the frame by the conjugators along the strands.

## Main result

* `KnotContact.Cord.IsPairing.exists_action`.
-/

open Multiplicative MulOpposite Braid

namespace KnotContact.Cord

variable {R M N : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module Rᵐᵒᵖ N]
  {τ : Multiplicative (ℤ × ℤ) →* R} {μ : M →+ N →+ R} {n : ℕ}

private theorem inv_mul_meridian : τ (ofAdd (0, -1)) * τ (ofAdd (0, 1)) = 1 := by
  rw [← map_mul, ← ofAdd_add]
  exact map_one τ

private theorem meridian_mul_inv : τ (ofAdd (0, 1)) * τ (ofAdd (0, -1)) = 1 := by
  rw [← map_mul, ← ofAdd_add]
  exact map_one τ

/-- The loop round a strand on the cords to the knot. -/
private def leftLoop (h : IsPairing μ) {v : M} {u : N} (hvu : μ v u = 1 - τ (ofAdd (0, 1))) :
    M ≃ₗ[R] M where
  toFun x := x + (μ x u * τ (ofAdd (0, -1))) • v
  invFun x := x - μ x u • v
  map_add' x y := by
    simp only [map_add, AddMonoidHom.add_apply, add_mul, add_smul]
    abel
  map_smul' r x := by
    simp only [h.smul_left, RingHom.id_apply, smul_add, smul_smul, mul_assoc]
  left_inv x := by
    have h1 : μ (x + (μ x u * τ (ofAdd (0, -1))) • v) u = μ x u * τ (ofAdd (0, -1)) := by
      rw [map_add, AddMonoidHom.add_apply, h.smul_left, hvu, mul_sub, mul_one, mul_assoc,
        inv_mul_meridian, mul_one, add_sub_cancel]
    beta_reduce
    rw [h1, add_sub_cancel_right]
  right_inv x := by
    have h1 : μ (x - μ x u • v) u = μ x u * τ (ofAdd (0, 1)) := by
      rw [map_sub, AddMonoidHom.sub_apply, h.smul_left, hvu, mul_sub, mul_one, sub_sub_cancel]
    beta_reduce
    rw [h1, mul_assoc, meridian_mul_inv, mul_one, sub_add_cancel]

/-- The loop round a strand on the cords from the knot. -/
private def rightLoop (h : IsPairing μ) {v : M} {u : N} (hvu : μ v u = 1 - τ (ofAdd (0, 1))) :
    N ≃ₗ[Rᵐᵒᵖ] N where
  toFun y := y - op (μ v y) • u
  invFun y := y + op (τ (ofAdd (0, -1)) * μ v y) • u
  map_add' x y := by
    simp only [map_add, op_add, add_smul]
    abel
  map_smul' r y := by
    obtain ⟨r, rfl⟩ := op_surjective r
    simp only [h.smul_right, RingHom.id_apply, smul_sub, smul_smul, op_mul]
  left_inv y := by
    have h1 : μ v (y - op (μ v y) • u) = τ (ofAdd (0, 1)) * μ v y := by
      rw [map_sub, h.smul_right, hvu, sub_mul, one_mul, sub_sub_cancel]
    beta_reduce
    rw [h1, ← mul_assoc, inv_mul_meridian, one_mul, sub_add_cancel]
  right_inv y := by
    have h1 : μ v (y + op (τ (ofAdd (0, -1)) * μ v y) • u) = τ (ofAdd (0, -1)) * μ v y := by
      rw [map_add, h.smul_right, hvu, sub_mul, one_mul, ← mul_assoc, meridian_mul_inv, one_mul,
        add_sub_cancel]
    beta_reduce
    rw [h1, add_sub_cancel_right]

/-- The two actions of a loop are adjoint to each other. -/
private theorem apply_loop (h : IsPairing μ) {v : M} {u : N} (hvu : μ v u = 1 - τ (ofAdd (0, 1)))
    (x : M) (y : N) : μ (leftLoop h hvu x) (rightLoop h hvu y) = μ x y := by
  obtain ⟨x, rfl⟩ := (leftLoop h hvu).symm.surjective x
  rw [LinearEquiv.apply_symm_apply]
  show μ x (y - op (μ v y) • u) = μ (x - μ x u • v) y
  rw [map_sub, map_sub, AddMonoidHom.sub_apply, h.smul_left, h.smul_right]

/-- The loops round the strands act on the modules, and words move the frame by their
conjugators. -/
theorem IsPairing.exists_action (h : IsPairing μ) {F : (Fin n → M) × (Fin n → N)}
    (hF : ∀ i, μ (F.1 i) (F.2 i) = 1 - τ (ofAdd (0, 1))) :
    ∃ (T : FreeGroup (Fin n) →* (M ≃ₗ[R] M)) (T' : FreeGroup (Fin n) →* (N ≃ₗ[Rᵐᵒᵖ] N)),
      (∀ k x, (T (.of k)).symm x = x - μ x (F.2 k) • F.1 k) ∧
      (∀ k y, T' (.of k) y = y - op (μ (F.1 k) y) • F.2 k) ∧
      (∀ a x y, μ (T a x) (T' a y) = μ x y) ∧
      ∀ w i, (moveWord τ μ w F).1 i = T (strandConjugator w i) (F.1 (strandPerm w i)) ∧
        (moveWord τ μ w F).2 i = T' (strandConjugator w i) (F.2 (strandPerm w i)) := by
  set T : FreeGroup (Fin n) →* (M ≃ₗ[R] M) := FreeGroup.lift fun k => leftLoop h (hF k)
  set T' : FreeGroup (Fin n) →* (N ≃ₗ[Rᵐᵒᵖ] N) := FreeGroup.lift fun k => rightLoop h (hF k)
  have hTk (k : Fin n) : T (.of k) = leftLoop h (hF k) := FreeGroup.lift_apply_of
  have hTk' (k : Fin n) : T' (.of k) = rightLoop h (hF k) := FreeGroup.lift_apply_of
  have hadj (a : FreeGroup (Fin n)) : ∀ x y, μ (T a x) (T' a y) = μ x y := by
    induction a using FreeGroup.induction_on with
    | C1 => simp
    | of k =>
      intro x y
      rw [hTk, hTk', apply_loop]
    | inv_of k ih =>
      intro x y
      rw [← ih, ← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, ← map_mul, ← map_mul,
        mul_inv_cancel, map_one, map_one]
      rfl
    | mul a b ha hb =>
      intro x y
      rw [map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, ha, hb]
  refine ⟨T, T', fun k x => by rw [hTk]; rfl, fun k y => by rw [hTk']; rfl, hadj, fun w => ?_⟩
  induction w with
  | nil => simp [moveWord]
  | cons a w ih =>
    set F' := moveWord τ μ w F
    -- the loops round the strands of the moved frame
    have h1 (k : Fin n) (x : M) : T (artinWordEquiv w (.of k)) x =
        x + (μ x (F'.2 k) * τ (ofAdd (0, -1))) • F'.1 k := by
      obtain ⟨x, rfl⟩ := (T (strandConjugator w k)).surjective x
      rw [(ih k).1, (ih k).2, hadj, ← map_smul, ← map_add, artinWordEquiv_of_eq_strandConjugator,
        map_mul, map_mul, map_inv, hTk]
      exact congrArg (fun y => T (strandConjugator w k) (leftLoop h (hF _) y))
        ((T (strandConjugator w k)).symm_apply_apply x)
    have h2 (k : Fin n) (y : N) : T' (artinWordEquiv w (.of k)) y =
        y - op (μ (F'.1 k) y) • F'.2 k := by
      obtain ⟨y, rfl⟩ := (T' (strandConjugator w k)).surjective y
      rw [(ih k).1, (ih k).2, hadj, ← map_smul, ← map_sub, artinWordEquiv_of_eq_strandConjugator,
        map_mul, map_mul, map_inv, hTk']
      exact congrArg (fun y => T' (strandConjugator w k) (rightLoop h (hF _) y))
        ((T' (strandConjugator w k)).symm_apply_apply y)
    have hF' (k : Fin n) : μ (F'.1 k) (F'.2 k) = 1 - τ (ofAdd (0, 1)) := by
      rw [(ih k).1, (ih k).2, hadj, hF]
    have h3 (k : Fin n) (x : M) : (T (artinWordEquiv w (.of k))).symm x =
        x - μ x (F'.2 k) • F'.1 k := by
      rw [show T (artinWordEquiv w (.of k)) = leftLoop h (hF' k) from LinearEquiv.ext (h1 k)]
      rfl
    have h4 (k : Fin n) (y : N) : (T' (artinWordEquiv w (.of k))).symm y =
        y + op (τ (ofAdd (0, -1)) * μ (F'.1 k) y) • F'.2 k := by
      rw [show T' (artinWordEquiv w (.of k)) = rightLoop h (hF' k) from LinearEquiv.ext (h2 k)]
      rfl
    intro k
    have h5 : moveWord τ μ (a :: w) F = moveLetter τ μ a F' := rfl
    rw [h5, strandConjugator_cons, strandPerm_cons, map_mul, map_mul, LinearEquiv.mul_apply,
      LinearEquiv.mul_apply, Equiv.Perm.mul_apply, ← (ih _).1, ← (ih _).2]
    obtain ⟨i, s⟩ := a
    have hi := i.isLt
    let p : Fin n := ⟨i.val, by omega⟩
    let q : Fin n := ⟨i.val + 1, by omega⟩
    have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]
    have hswap : ∀ x : Fin n, BraidGroup.adjSwap n i x = Equiv.swap p q x := fun x => rfl
    rw [hswap]
    rcases eq_or_ne k p with rfl | hkp
    · rw [Equiv.swap_apply_left]
      cases s
      · simp [moveLetter, letterConjugator, p, q]
      · simp [moveLetter, letterConjugator, p, q, h1, h2]
    rcases eq_or_ne k q with rfl | hkq
    · rw [Equiv.swap_apply_right]
      cases s
      · simp [moveLetter, letterConjugator, p, q, h3, h4]
      · simp [moveLetter, letterConjugator, p, q]
    · have h6 : k.val ≠ i.val := fun h => hkp (Fin.ext h)
      have h7 : k.val ≠ i.val + 1 := fun h => hkq (Fin.ext h)
      rw [Equiv.swap_apply_of_ne_of_ne hkp hkq]
      cases s <;> simp [moveLetter, letterConjugator, h6, h7, Fin.ext_iff]

end KnotContact.Cord
