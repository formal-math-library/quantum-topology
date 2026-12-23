/-
The composition of two Adams operations on Jacobi diagrams.
-/
import Canon.Published2.Adams

/-!
# The composition of two Adams operations

A covering `z ↦ z ^ p` of the covering `z ↦ z ^ q` of a circle is the covering `z ↦ z ^ (p * q)`, so
`ψ^p ∘ ψ^q = ψ^(p * q)`.
-/

noncomputable section

namespace Published2.Adams

open Jacobi ChordCabling

/-- The word read on a covering with `m` sheets of a covering with `n` sheets. -/
theorem sheetWord_sheetWord {α : Type*} {m n N : ℕ} (hN : N = m * n) (T : List α) (s : α → Fin n)
    (t : α → Fin m) (u : α → Fin N) (hu : ∀ a, (u a : ℕ) = s a + n * t a) :
    sheetWord ((sheetWord (T.map fun a => (a, s a))).map fun a => (a, t a)) =
      sheetWord (T.map fun a => (a, u a)) := by
  have hrange : ∀ (m : ℕ) (f : ℕ → List α), (List.range (m * n)).flatMap f =
      (List.range m).flatMap fun i => (List.range n).flatMap fun j => f (j + n * i) := fun m f => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, ← ih, Nat.succ_mul, List.range_add,
        List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
      simp only [mul_comm n m, add_comm (m * n)]
  subst hN
  rw [sheetWord_map_mk, sheetWord_map_mk, sheetWord_map_mk, hrange]
  refine congrArg (fun f => (List.range m).flatMap f) (funext fun i => ?_)
  rw [List.filter_flatMap]
  refine List.flatMap_congr fun j hj => ?_
  rw [List.filter_filter]
  refine List.filter_congr fun a _ => ?_
  rw [hu, ← Bool.decide_and, decide_eq_decide]
  refine ⟨fun h => by rw [h.1, h.2], fun h => ?_⟩
  have hj' := List.mem_range.1 hj
  have h₁ := congrArg (· % n) h
  have h₂ := congrArg (· / n) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj', Nat.mod_eq_of_lt (s a).2,
    Nat.add_mul_div_left _ _ ((Nat.zero_le _).trans_lt hj'), Nat.div_eq_of_lt hj',
    Nat.div_eq_of_lt (s a).2, zero_add] at h₁ h₂
  exact ⟨h₂, h₁⟩

/-- A trip around a covering in the other direction. -/
theorem sheetWord_reverse {α : Type*} {m : ℕ} (T : List α) (t : α → Fin m) :
    sheetWord (T.reverse.map fun a => (a, t a)) =
      (sheetWord (T.map fun a => (a, (t a).rev))).reverse := by
  rw [sheetWord_map_mk, sheetWord_map_mk, List.reverse_flatMap, List.range_eq_range',
    List.reverse_range', List.flatMap_map]
  have : List.range' 0 m = List.range m := (List.range_eq_range').symm
  rw [this]
  refine List.flatMap_congr fun j hj => ?_
  have hj' := List.mem_range.1 hj
  rw [Function.comp_apply, ← List.filter_reverse]
  refine List.filter_congr fun a _ => ?_
  rw [decide_eq_decide, Fin.val_rev]
  omega

/-- The sheets of the covering `z ↦ z ^ p` of the covering `z ↦ z ^ q`. -/
def sheets (p q : ℤ) : Fin p.natAbs × Fin q.natAbs ≃ Fin (p * q).natAbs :=
  ((if q < 0 then Fin.revPerm else Equiv.refl _).prodCongr (Equiv.refl _)).trans
    (finProdFinEquiv.trans (finCongr (Int.natAbs_mul p q).symm))

/-- A lifting of a lifting. -/
theorem lift_lift (D : TangleDiagram Unit) (p q : ℤ) (s : D.L → Fin q.natAbs)
    (t : D.L → Fin p.natAbs) :
    lift (lift D q s) p t = lift D (p * q) fun a => sheets p q (t a, s a) := by
  refine TangleDiagram.mk_legs_congr _ (funext fun _ => ?_) ..
  set T := D.legs () with hT
  have h₁ : liftedLegs (lift D q s) p t =
      turn p (sheetWord ((turn q (sheetWord (T.map fun a => (a, s a)))).map fun a => (a, t a))) :=
    rfl
  have h₂ : liftedLegs D (p * q) (fun a => sheets p q (t a, s a)) =
      turn (p * q) (sheetWord (T.map fun a => (a, sheets p q (t a, s a)))) := rfl
  rw [h₁, h₂]
  by_cases hq : q < 0
  · have e := sheetWord_sheetWord (Int.natAbs_mul p q) T s (fun a => (t a).rev)
      (fun a => sheets p q (t a, s a)) fun a => by simp [sheets, hq]
    have hr : ∀ l : List D.L, turn q l = l.reverse := fun l => if_pos hq
    rw [hr, sheetWord_reverse, e]
    rcases lt_trichotomy p 0 with hp | rfl | hp
    · rw [turn, if_pos hp, List.reverse_reverse, turn, if_neg (mul_pos_of_neg_of_neg hp hq).not_gt]
    · simp only [turn, sheetWord, zero_mul, Int.natAbs_zero, List.range_zero]
      rfl
    · rw [turn, if_neg hp.not_gt, turn, if_pos (mul_neg_of_pos_of_neg hp hq)]
  · have e := sheetWord_sheetWord (Int.natAbs_mul p q) T s t
      (fun a => sheets p q (t a, s a)) fun a => by simp [sheets, hq]
    have hr : ∀ l : List D.L, turn q l = l := fun l => if_neg hq
    rw [hr, e]
    rcases (not_lt.1 hq).eq_or_lt with rfl | hq
    · simp only [turn, sheetWord, mul_zero, Int.natAbs_zero, List.range_zero, List.flatMap_nil,
        List.reverse_nil, ite_self]
      rfl
    · simp only [turn, show p * q < 0 ↔ p < 0 from mul_neg_iff.trans (by simp [hq, hq.not_gt])]
      rfl

/-- `ψ^p ∘ ψ^q = ψ^(p * q)`. -/
theorem operation_comp (k : Type*) [CommRing k] (p q : ℤ) :
    operation k p ∘ₗ operation k q = operation k (p * q) := by
  refine TangleSpace.hom_ext fun D => ?_
  have h : ∀ (q : ℤ) (D : TangleDiagram Unit), operation k q (TangleSpace.of k _ D) =
      (q.sign : k) ^ Fintype.card D.V • ∑ s, TangleSpace.of k _ (lift D q s) := fun q D =>
    TangleSpace.lift_of _ _ _ _ _ _ D
  have h' : ∀ s : D.L → Fin q.natAbs, operation k p (TangleSpace.of k _ (lift D q s)) =
      (p.sign : k) ^ Fintype.card D.V • ∑ t : D.L → Fin p.natAbs,
        TangleSpace.of k _ (lift D (p * q) fun a => sheets p q (t a, s a)) := fun s =>
    (h p _).trans (congrArg _ (Finset.sum_congr rfl fun t _ =>
      congrArg (TangleSpace.of k _) (lift_lift D p q s t)))
  rw [LinearMap.comp_apply, h, h, map_smul, map_sum, Finset.sum_congr rfl fun s _ => h' s,
    ← Finset.smul_sum, smul_smul, ← mul_pow, Int.sign_mul, Int.cast_mul, mul_comm (q.sign : k),
    Finset.sum_comm, ← Fintype.sum_prod_type']
  exact congrArg _ (Fintype.sum_equiv ((Equiv.arrowProdEquivProdArrow _ _ _).symm.trans
    ((Equiv.refl _).arrowCongr (sheets p q))) _ _ fun s => rfl)

end Published2.Adams

end
