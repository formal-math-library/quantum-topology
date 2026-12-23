/-
Signs of discs when orientations of capping operators are reversed.
-/
import Canon.Lemmas.ContactCurves.ConormalDGA.CapSigns
import Canon.Lemmas.KnotContact.OrientedSigns

/-!
# Reversing orientations of capping operators

The sign of a rigid disc is multiplied by the signs with which the orientations of the capping
operators of its chords are changed, whether or not some of these chords are equal.

## Main definition

* `KnotContact.CappingOperator.reorient C u`: the operator with the other orientation if `u = -1`.

## Main results

* `KnotContact.CappingOperator.IsPositive.neg`: equations that carry the other orientation.
* `KnotContact.ConeDisc.HasSign.reorient`: the sign for the changed orientations.
-/

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

open Classical in
/-- A capping operator with its orientation multiplied by a sign. -/
def CappingOperator.reorient {c : ReebChord K} (C : CappingOperator J c) (u : ℤˣ) :
    CappingOperator J c :=
  if u = 1 then C else { C with orientation := -C.orientation }

/-- With the first one reversed, equations that carry the orientation carry the other one. -/
theorem CappingOperator.IsPositive.neg {c : ReebChord K} {C : CappingOperator J c}
    {P : Fin (c.degree + 2) → (ℂ → Vec) → ℝ} (h : C.IsPositive P) :
    ({ C with orientation := -C.orientation } : CappingOperator J c).IsPositive fun i ξ =>
      (((Function.update 1 0 (-1) : Fin (c.degree + 2) → ℤˣ) i : ℤ) : ℝ) * P i ξ := by
  obtain ⟨b, hb⟩ := C.exists_basis
  let w : Fin (c.degree + 2) → ℝˣ := Function.update 1 0 (-1)
  have hw (i) : (((Function.update 1 0 (-1) : Fin (c.degree + 2) → ℤˣ) i : ℤ) : ℝ) = w i := by
    by_cases hi : i = 0 <;> simp [w, hi]
  have hP : ∏ i, (w i : ℝ) = -1 := by simp [w, Fin.prod_univ_succ]
  simp only [hw]
  refine isPositive_of_basis (b := b.unitsSMul w) (fun i => Submodule.smul_mem _ _ (h.1 i))
    (by rw [b.orientation_neg_single, hb]) ?_
  have h1 : (Matrix.of fun i j => (w i : ℝ) * P i (b.unitsSMul w j)) =
      Matrix.of fun i j => (w i : ℝ) * (Matrix.of fun i j => (w j : ℝ) * P i (b j)) i j :=
    Matrix.ext fun i j => by
      have := (isLinearMap_discForm (h.1 i)).map_smul (w j : ℝ) (b j)
      rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, Module.Basis.unitsSMul_apply]
      exact congrArg _ this
  have h2 := Matrix.det_mul_row (fun j => (w j : ℝ)) (Matrix.of fun i j => P i (b j))
  have h3 := Matrix.det_mul_column (fun j => (w j : ℝ))
    (Matrix.of fun i j => (w j : ℝ) * P i (b j))
  simp only [Matrix.of_apply, hP] at h1 h2 h3
  rw [h1, h3, h2, neg_one_mul, neg_one_mul, neg_neg]
  exact h.2 b hb

/-- Positive equations for a changed orientation are positive when the first one is changed. -/
private theorem CappingOperator.IsPositive.of_reorient {c : ReebChord K} {C : CappingOperator J c}
    {u : ℤˣ} {P : Fin (c.degree + 2) → (ℂ → Vec) → ℝ} (h : (C.reorient u).IsPositive P) :
    C.IsPositive fun i ξ =>
      (((Function.update 1 0 u : Fin (c.degree + 2) → ℤˣ) i : ℤ) : ℝ) * P i ξ := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [reorient, if_pos rfl] at h
    simpa [Function.update_eq_self_iff.2] using h
  · rw [reorient, if_neg (by decide)] at h
    have e : ({ C with orientation := - -C.orientation } : CappingOperator J c) = C :=
      congrArg (fun o => ({ C with orientation := o } : CappingOperator J c))
        (neg_neg C.orientation)
    exact e ▸ h.neg

/-- **Other orientations** of the capping operators multiply the sign of a disc by those of its
chords. -/
theorem ConeDisc.HasSign.reorient {D : ConeDisc K J}
    {C : ∀ c : ReebChord K, CappingOperator J c} {σ : ℤˣ} (h : D.HasSign C σ)
    (hK : HasMorseChords K) (t : ReebChord K → ℤˣ) : D.HasSign (fun c => (C c).reorient (t c))
      (σ * t D.positive * ∏ j, t (D.negative j)) := by
  let τ : ∀ c : ReebChord K, Fin (c.degree + 2) → ℤˣ := fun c => Function.update 1 0 (t c)
  have hτ (c) : ∏ i, τ c i = t c := by simp [τ, Finset.prod_update_of_mem]
  have h1 (c) : ((C c).reorient (t c)).frame = (C c).frame ∧
      ((C c).reorient (t c)).potential = (C c).potential := by
    unfold CappingOperator.reorient
    split_ifs <;> exact ⟨rfl, rfl⟩
  have h2 (P : ∀ c : ReebChord K, Fin (c.degree + 2) → (ℂ → Vec) → ℝ)
      (hP : ∀ c, ((C c).reorient (t c)).IsPositive (P c)) (c) :
      (((C c).reorient (t c)).framed (hP c)).toEndOperator =
        ((C c).framed (hP c).of_reorient).toEndOperator.signRows (τ c) := by
    refine Prod.ext (h1 c).1 (Prod.ext (h1 c).2 (Sigma.ext rfl (heq_of_eq ?_)))
    funext i ξ
    have h3 : (((τ c i : ℤˣ) : ℤ) : ℝ) * ((τ c i : ℤˣ) : ℤ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    exact (one_mul (P c i ξ)).symm.trans ((congrArg (· * _) h3.symm).trans (mul_assoc _ _ _))
  choose P hP using fun c => ((C c).reorient (t c)).exists_isPositive
  refine (hasSign_iff_framed hK hP).2 ?_
  have h3 := ((hasSign_iff_framed hK fun c => (hP c).of_reorient).1 h).signRows τ (h2 P hP)
  simpa only [hτ] using h3

end KnotContact

end
