/-
Borders near one with a bounded inverse, uniformly in the Banach spaces.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.Nearby
import Canon.Lemmas.FloerTheory.RectangleSigns.Setting

/-!
# Nearby borders in varying spaces

Along the necks the spaces of the glued strip change with the length.  A border near one whose
bordered operator has an inverse with a bound frames the same operator with the relative sign one,
and how near it must be depends on that bound and the sizes of the border alone: scaled, the
comparison matrix of the two borders is near the unit matrix.

## Main results

* `FloerTheory.RectangleSigns.exists_relSign_one_of_near`: **nearby borders, one bound for all
  spaces**.
-/

open Set SingularInstanton FloerAnalysis.Orientation
open FarFloer.Signs (exists_sign_det_eq exists_pos_forall_mul_lt exists_equiv_of_near
  norm_bordered_sub_le)
open ContinuousLinearMap (IsFredholm)
open scoped Matrix

noncomputable section

namespace FloerTheory.RectangleSigns

universe uW uE

/-- **Nearby borders, one bound for all spaces.**  If the bordered operator of a border has an
inverse of norm at most `C`, a border with nearby vectors and forms and the same matrix frames the
operator too, and their relative sign is one. -/
theorem exists_relSign_one_of_near (C : ℝ) (m n : ℕ) :
    ∃ δ₀ > 0, ∀ (W : Type uW) (E : Type uE) [NormedAddCommGroup W] [NormedSpace ℝ W]
      [CompleteSpace W] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (L : W →L[ℝ] E), IsFredholm L →
      ∀ (e e' : Fin m → E) (ℓ ℓ' : Fin n → W →L[ℝ] ℝ) (M : Matrix (Fin n) (Fin m) ℝ)
        (A : (W × (Fin m → ℝ)) ≃L[ℝ] E × (Fin n → ℝ)),
      (∀ x, A x = bordered L e ℓ M x) →
      ‖(A.symm : E × (Fin n → ℝ) →L[ℝ] W × (Fin m → ℝ))‖ ≤ C →
      (∀ j, ‖e' j - e j‖ ≤ δ₀) → (∀ i, ‖ℓ' i - ℓ i‖ ≤ δ₀) →
      Border.IsFraming (⟨m, n, e, fun w i => ℓ i w, M⟩ : Border W E) L ⊤ ⊤ (boundedForms W) ∧
      Border.IsFraming (⟨m, n, e', fun w i => ℓ' i w, M⟩ : Border W E) L ⊤ ⊤ (boundedForms W) ∧
      relSign L ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E) (boundedForms W)
        (⟨m, n, e, fun w i => ℓ i w, M⟩ : Border W E) ⟨m, n, e', fun w i => ℓ' i w, M⟩ = 1 := by
  classical
  obtain ⟨δ, hδ, hdet⟩ :=
    exists_sign_det_eq (A₀ := (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ)) (by simp)
  obtain ⟨η, hη, hs⟩ := exists_pos_forall_mul_lt (K := |C| * ((m : ℝ) + 1)) (by positivity)
    (lt_min (show (0 : ℝ) < 1 / 2 by norm_num) (half_pos hδ))
  refine ⟨η, hη, fun W E _ _ _ _ _ _ L hL e e' ℓ ℓ' M A hA hAn he hℓ => ?_⟩
  have hC : 0 ≤ C := (norm_nonneg _).trans hAn
  have hsη := hs η le_rfl
  rw [abs_of_nonneg hC, lt_min_iff] at hsη
  have hAeq : (A : W × (Fin m → ℝ) →L[ℝ] E × (Fin n → ℝ)) = bordered L e ℓ M :=
    ContinuousLinearMap.ext hA
  obtain ⟨B, hB, hBn⟩ := exists_equiv_of_near A hAn (δ := ((m : ℝ) + 1) * η)
    (hAeq ▸ norm_bordered_sub_le (L' := L) M hη.le (by simpa using hη.le) he hℓ)
    (by linarith [hsη.1, mul_assoc C ((m : ℝ) + 1) η])
  have hR := banachRealisation_realises L
  have frame : ∀ (v : Fin m → E) (k : Fin n → W →L[ℝ] ℝ),
      Function.Bijective (bordered L v k M) →
      Border.IsFraming (⟨m, n, v, fun w i => k i w, M⟩ : Border W E) L ⊤ ⊤ (boundedForms W) :=
    fun v k h => ((banachRealisation W E).isFraming_iff hR hL
      (⟨m, n, v, fun w i => k i w, M⟩ : Border W E) (fun _ => trivial) (fun i => ⟨k i, rfl⟩) k
      fun _ _ => rfl).2 h
  have hf := frame e ℓ ((funext hA : ⇑A = _) ▸ A.bijective)
  have hg := frame e' ℓ' ((funext hB : ⇑B = _) ▸ B.bijective)
  refine ⟨hf, hg, ?_⟩
  rw [relSign_eq_sign_compMatrix hR.isLinearMap hf hg]
  set data : Fin m ⊕ Fin n → E × (Fin n → ℝ) :=
    Sum.elim (fun j => (e j - e' j, 0)) fun i => (0, Pi.single i 1) with hdata
  have hsol : ∀ k, Border.solve L ((⊤ : Submodule ℝ W) : Set W) e' (fun w i => ℓ' i w) M
      (data k) = B.symm (data k) := fun k =>
    Border.solve_eq (hg.2.2.2.2 _ trivial _) ⟨trivial, by
      refine Eq.trans ?_ ((hB _).symm.trans (B.apply_symm_apply _))
      rw [bordered_apply]
      rfl⟩
  set s : Fin m ⊕ Fin n → ℝ := Sum.elim (fun _ => η) fun _ => 1 with hsdef
  set N := Border.compMatrix L ((⊤ : Submodule ℝ W) : Set W) e e' (fun w i => ℓ i w)
    (fun w i => ℓ' i w) M M with hN
  have hconj : N.det = (Matrix.diagonal s * N * Matrix.diagonal fun l => (s l)⁻¹).det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, Matrix.det_diagonal, Matrix.det_diagonal,
      ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_mul]
    rintro (j | i) - <;> simp [hsdef, hη.ne']
  have hsm : 2 * C * η < δ := by nlinarith [hsη.2, mul_nonneg hC hη.le, (Nat.cast_nonneg m :
    (0 : ℝ) ≤ m)]
  have hx : ∀ k, ‖B.symm (data k)‖ ≤ 2 * C * ‖data k‖ := fun k =>
    (B.symm : E × (Fin n → ℝ) →L[ℝ] W × (Fin m → ℝ)).le_of_opNorm_le hBn _
  have hinl : ∀ j, ‖data (Sum.inl j)‖ ≤ η := fun j => by
    simpa [hdata, Prod.norm_def, norm_sub_rev (e j)] using he j
  have hinr : ∀ i, ‖data (Sum.inr i)‖ ≤ 1 := fun i => by
    simp [hdata, Prod.norm_def, Pi.norm_single]
  have hrow : ∀ l k, |Sum.elim (B.symm (data k)).2
      (fun i => ℓ i (B.symm (data k)).1 - ℓ' i (B.symm (data k)).1) l| ≤
        Sum.elim (fun _ => 1) (fun _ => η) l * (2 * C * ‖data k‖) := by
    rintro (j | i) k
    · simp only [Sum.elim_inl, one_mul, ← Real.norm_eq_abs]
      exact ((norm_le_pi_norm _ j).trans (norm_snd_le _)).trans (hx k)
    · simp only [Sum.elim_inr, ← Real.norm_eq_abs, ← sub_apply]
      exact ((ℓ i - ℓ' i).le_of_opNorm_le (by rw [norm_sub_rev]; exact hℓ i) _).trans
        (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (hx k)) hη.le)
  rw [hconj, hdet _ fun l k => ?_]
  · simp
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hNlk : N l k = (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) l k +
      Sum.elim (B.symm (data k)).2
        (fun i => ℓ i (B.symm (data k)).1 - ℓ' i (B.symm (data k)).1) l := by
    rw [← hsol k]
    cases l <;> simp [hN, Border.compMatrix, hdata]
  have h1 : s l * (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) l k * (s k)⁻¹ =
      (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) l k := by
    rcases eq_or_ne l k with rfl | hlk
    · have : s l ≠ 0 := by cases l <;> simp [hsdef, hη.ne']
      simp [this]
    · simp [Matrix.one_apply_ne hlk]
  rw [hNlk, mul_add, add_mul, h1, add_sub_cancel_left]
  refine lt_of_le_of_lt ?_ hsm
  rw [abs_mul, abs_mul, mul_right_comm]
  refine (mul_le_mul_of_nonneg_left (hrow l k) (by positivity)).trans ?_
  have hk : 0 < s k := by cases k <;> simp [hsdef, hη]
  have hl : s l * Sum.elim (fun _ => 1) (fun _ => η) l = η := by cases l <;> simp [hsdef]
  have hl0 : 0 < s l := by cases l <;> simp [hsdef, hη]
  have hd : ‖data k‖ ≤ s k := by cases k <;> simp [hsdef, hinl, hinr]
  rw [abs_of_pos hl0, abs_of_pos (inv_pos.2 hk)]
  calc s l * (s k)⁻¹ * (Sum.elim (fun _ => 1) (fun _ => η) l * (2 * C * ‖data k‖))
      = s l * Sum.elim (fun _ => 1) (fun _ => η) l * (2 * C) * (‖data k‖ / s k) := by ring
    _ = η * (2 * C) * (‖data k‖ / s k) := by rw [hl]
    _ ≤ η * (2 * C) * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one hk).2 hd) (by positivity)
    _ = 2 * C * η := by ring

end FloerTheory.RectangleSigns

end
