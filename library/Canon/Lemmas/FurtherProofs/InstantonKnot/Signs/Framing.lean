/-
The relative sign of operators with different numbers of further unknowns and equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Padded
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.Stabilised
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Intertwined

/-!
# Relative signs of operators with further unknowns and equations

Let two operators from `E` to `F` differ by a limit of operators of finite rank, and let each be
made invertible by further unknowns and equations.  The numbers of these may differ.  After adding
a sequence of unknowns, which is carried to a sequence of equations, both operators act between the
same spaces, and they have a relative sign.

## Main definitions

* `FurtherProofs.InstantonKnot.sign S S'`: the relative sign.

## Main results

* `FurtherProofs.InstantonKnot.add_eq_add`: the numbers of unknowns and equations.
* `FurtherProofs.InstantonKnot.padded_eq`: a further unknown which is zero changes nothing.
* `FurtherProofs.InstantonKnot.sign_mul_sign`: the cocycle rule.
* `FurtherProofs.InstantonKnot.sign_eq_relSign`: operators with the same numbers of unknowns and
  equations.
-/

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H] {p q p' q' p'' q'' : ℕ}

/-- **The relative sign** of two operators with further unknowns and equations. -/
noncomputable def sign (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ))
    (S' : E × (Fin p' → ℝ) →L[ℝ] F × (Fin q' → ℝ)) : ℤ :=
  relSign (padded S) (padded S')

variable {S T : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}
  {S' : E × (Fin p' → ℝ) →L[ℝ] F × (Fin q' → ℝ)}
  {S'' : E × (Fin p'' → ℝ) →L[ℝ] F × (Fin q'' → ℝ)}

theorem padded_apply (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)) (x : E × Tail) :
    padded S x = ((S (x.1, ((Tail.cons p).symm x.2).1)).1,
      Tail.cons q ((S (x.1, ((Tail.cons p).symm x.2).1)).2, ((Tail.cons p).symm x.2).2)) := rfl

theorem padded_cons (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)) (x : E) (a : Fin p → ℝ) (y : Tail) :
    padded S (x, Tail.cons p (a, y)) = ((S (x, a)).1, Tail.cons q ((S (x, a)).2, y)) := by
  rw [padded_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- The numbers of further unknowns and equations of two invertible operators. -/
theorem add_eq_add [CompleteSpace E] [CompleteSpace F] (hS : S.IsInvertible)
    (hS' : S'.IsInvertible) (h : corner S' - corner S ∈ approximable E F) : q + p' = q' + p := by
  have h1 := (FloerAnalysis.isFredholm_add_compact (isFredholm_of_prod hS).1
    (isCompactOperator_of_mem_approximable h)).2
  have h2 : corner S + (corner S' - corner S) = corner S' := add_sub_cancel _ _
  have h3 := (congrArg (fun A : E →L[ℝ] F => A.toLinearMap.index) h2).symm.trans h1
  have h4 := (index_corner hS').symm.trans (h3.trans (index_corner hS))
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun, Module.finrank_fin_fun,
    Module.finrank_fin_fun] at h4
  omega

variable [CompleteSpace E] [CompleteSpace F]

/-- The operators with a sequence of unknowns are comparable. -/
theorem padded_sub_padded_mem (hS : S.IsInvertible) (hS' : S'.IsInvertible)
    (h : corner S' - corner S ∈ approximable E F) :
    padded S' - padded S ∈ approximable (E × Tail) (F × Tail) := by
  have h1 := sub_mem (padded_sub_prodMap_mem S') (padded_sub_prodMap_mem S)
  have h2 : (corner S').prodMap (Tail.shift p' q') - (corner S).prodMap (Tail.shift p q) ∈
      approximable (E × Tail) (F × Tail) :=
    prodMap_mem_approximable h (Tail.shift_sub_mem (add_eq_add hS hS' h).symm)
  convert add_mem h1 h2 using 1
  abel

omit [CompleteSpace E] [CompleteSpace F] in
@[simp]
theorem sign_self (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)) : sign S S = 1 := relSign_self _

theorem sign_eq_one_or (hS : S.IsInvertible) (hS' : S'.IsInvertible)
    (h : corner S' - corner S ∈ approximable E F) : sign S S' = 1 ∨ sign S S' = -1 :=
  relSign_eq_one_or (isInvertible_padded hS) (isInvertible_padded hS')
    (padded_sub_padded_mem hS hS' h)

theorem sign_comm (hS : S.IsInvertible) (hS' : S'.IsInvertible)
    (h : corner S' - corner S ∈ approximable E F) : sign S S' = sign S' S :=
  relSign_comm (isInvertible_padded hS) (isInvertible_padded hS') (padded_sub_padded_mem hS hS' h)

/-- **The cocycle rule.** -/
theorem sign_mul_sign (hS : S.IsInvertible) (hS' : S'.IsInvertible) (hS'' : S''.IsInvertible)
    (h : corner S' - corner S ∈ approximable E F) (h' : corner S'' - corner S' ∈ approximable E F) :
    sign S S' * sign S' S'' = sign S S'' :=
  relSign_mul_relSign (isInvertible_padded hS) (isInvertible_padded hS') (isInvertible_padded hS'')
    (padded_sub_padded_mem hS hS' h) (padded_sub_padded_mem hS' hS'' h')

omit [CompleteSpace E] [CompleteSpace F]

theorem isInvertible_id (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (ContinuousLinearMap.id ℝ E).IsInvertible := ⟨.refl ℝ E, rfl⟩

/-- **Operators with the same numbers of unknowns and equations.** -/
theorem sign_eq_relSign (hS : S.IsInvertible) (hT : T.IsInvertible)
    (h : T - S ∈ approximable (E × (Fin p → ℝ)) (F × (Fin q → ℝ))) : sign S T = relSign S T := by
  have h0 := isInvertible_id Tail
  have h1 : .id ℝ Tail - .id ℝ Tail ∈ approximable Tail Tail := by
    rw [sub_self]
    exact zero_mem _
  have h2 : T.prodMap (.id ℝ Tail) - S.prodMap (.id ℝ Tail) ∈ approximable _ _ :=
    prodMap_mem_approximable h h1
  let A : (E × Tail) ≃L[ℝ] (E × (Fin p → ℝ)) × Tail :=
    ((ContinuousLinearEquiv.refl ℝ E).prodCongr (Tail.cons p).symm).trans
      (ContinuousLinearEquiv.prodAssoc ℝ E (Fin p → ℝ) Tail).symm
  let B : ((F × (Fin q → ℝ)) × Tail) ≃L[ℝ] F × Tail :=
    (ContinuousLinearEquiv.prodAssoc ℝ F (Fin q → ℝ) Tail).trans
      ((ContinuousLinearEquiv.refl ℝ F).prodCongr (Tail.cons q))
  have h3 (R : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)) : padded R =
      (B : _ →L[ℝ] F × Tail) ∘L R.prodMap (.id ℝ Tail) ∘L (A : E × Tail →L[ℝ] _) := rfl
  rw [sign, h3, h3, relSign_comp_left ⟨B, rfl⟩, relSign_comp_right (hS.prodMap h0)
    (hT.prodMap h0) h2 ⟨A, rfl⟩, relSign_prodMap hS hT h h0 h0 h1, relSign_self, mul_one]

/-- **A further unknown which is zero** changes nothing. -/
theorem padded_eq {S₁ : E × (Fin (p + 1) → ℝ) →L[ℝ] F × (Fin (q + 1) → ℝ)}
    (h : ∀ x a t, S₁ (x, Fin.snoc a t) = ((S (x, a)).1, Fin.snoc (S (x, a)).2 t)) :
    padded S₁ = padded S := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 : ((Tail.cons (p + 1)).symm x.2).1 = Fin.snoc ((Tail.cons p).symm x.2).1 (x.2 p) := by
    refine funext fun i => i.lastCases ?_ fun i => ?_
    · rw [Fin.snoc_last]
      rfl
    · rw [Fin.snoc_castSucc]
      rfl
  rw [padded_apply, padded_apply, h1, h]
  refine Prod.ext rfl (BoundedContinuousFunction.ext fun k => ?_)
  dsimp only
  rw [Tail.cons_apply, Tail.cons_apply]
  dsimp only
  rw [Tail.cons_symm_snd, Tail.cons_symm_snd]
  rcases lt_trichotomy k q with hk | rfl | hk
  · rw [dif_pos (by omega), dif_pos hk]
    exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ ⟨k, hk⟩
  · rw [dif_pos (by omega), dif_neg (lt_irrefl k), Nat.sub_self, zero_add]
    exact Fin.snoc_last (α := fun _ => ℝ) _ _
  · rw [dif_neg (by omega), dif_neg hk.not_gt]
    congr 1
    omega

theorem padded_comp_prodMap (A : G →L[ℝ] E) (B : F →L[ℝ] H)
    (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)) :
    padded (B.prodMap (.id ℝ _) ∘L S ∘L A.prodMap (.id ℝ _)) =
      B.prodMap (.id ℝ Tail) ∘L padded S ∘L A.prodMap (.id ℝ Tail) := rfl

/-- **Changes of the two spaces.** -/
theorem sign_comp_prodMap [CompleteSpace E] [CompleteSpace F] (hS : S.IsInvertible)
    (hS' : S'.IsInvertible) (h : corner S' - corner S ∈ approximable E F) {A : G →L[ℝ] E}
    (hA : A.IsInvertible) {B : F →L[ℝ] H} (hB : B.IsInvertible) :
    sign (B.prodMap (.id ℝ _) ∘L S ∘L A.prodMap (.id ℝ _))
      (B.prodMap (.id ℝ _) ∘L S' ∘L A.prodMap (.id ℝ _)) = sign S S' := by
  have h0 := isInvertible_id Tail
  rw [sign, padded_comp_prodMap, padded_comp_prodMap, relSign_comp_left (hB.prodMap h0),
    relSign_comp_right (isInvertible_padded hS) (isInvertible_padded hS')
      (padded_sub_padded_mem hS hS' h) (hA.prodMap h0), sign]

end FurtherProofs.InstantonKnot
