/-
Patchings of nearby operators and of their combinations.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Patch

/-!
# Nearby patched operators

Being patched is kept, with a larger error, by small changes of the operators of the whole and of
the pieces, and, with the same error, by convex combinations.  So operators of glued strips need
agree with those of their pieces only up to a small error, and segments between patched operators
are patched.

## Main results

* `FloerTheory.RectangleSigns.isPatched_of_norm_sub_le`: small changes.
* `FloerTheory.RectangleSigns.isPatched_combination`: convex combinations.
-/

open FarFloer.Signs (Patching)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {X X' W Y Y' E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Patching X X' W Y Y' E} {L M : W →L[ℝ] E}
  {L₁ M₁ : X →L[ℝ] Y} {L₂ M₂ : X' →L[ℝ] Y'} {c η : ℝ}

section Change

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
  [NormedSpace ℝ B] {N N' : A →L[ℝ] B} {ε : ℝ}

/-- Insertion almost commutes with nearby operators. -/
theorem norm_insert_comm_le {i : A →L[ℝ] W} {j : B →L[ℝ] E} (hc : 0 ≤ c) (hi : ‖i‖ ≤ c)
    (hj : ‖j‖ ≤ c) (hL : ‖M - L‖ ≤ ε) (hN : ‖N - N'‖ ≤ ε)
    (h : ∀ x, ‖L (i x) - j (N' x)‖ ≤ η * ‖x‖) (x : A) :
    ‖M (i x) - j (N x)‖ ≤ (η + 2 * c * ε) * ‖x‖ := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hL
  have e₁ : ‖(M - L) (i x)‖ ≤ ε * (c * ‖x‖) := ((M - L).le_of_opNorm_le hL _).trans
    (mul_le_mul_of_nonneg_left (i.le_of_opNorm_le hi x) hε)
  have e₂ : ‖j ((N - N') x)‖ ≤ c * (ε * ‖x‖) := (j.le_of_opNorm_le hj _).trans
    (mul_le_mul_of_nonneg_left ((N - N').le_of_opNorm_le hN x) hc)
  rw [show M (i x) - j (N x) = (M - L) (i x) + (L (i x) - j (N' x)) - j ((N - N') x) by
    simp only [sub_apply, map_sub]; abel]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add e₁ (h x)))
    e₂).trans_eq ?_)
  ring

/-- Restriction almost commutes with nearby operators. -/
theorem norm_restrict_comm_le {i : W →L[ℝ] A} {j : E →L[ℝ] B} (hc : 0 ≤ c) (hi : ‖i‖ ≤ c)
    (hj : ‖j‖ ≤ c) (hL : ‖M - L‖ ≤ ε) (hN : ‖N - N'‖ ≤ ε)
    (h : ∀ w, ‖j (L w) - N' (i w)‖ ≤ η * ‖w‖) (w : W) :
    ‖j (M w) - N (i w)‖ ≤ (η + 2 * c * ε) * ‖w‖ := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hL
  have e₁ : ‖j ((M - L) w)‖ ≤ c * (ε * ‖w‖) := (j.le_of_opNorm_le hj _).trans
    (mul_le_mul_of_nonneg_left ((M - L).le_of_opNorm_le hL w) hc)
  have e₂ : ‖(N - N') (i w)‖ ≤ ε * (c * ‖w‖) := ((N - N').le_of_opNorm_le hN _).trans
    (mul_le_mul_of_nonneg_left (i.le_of_opNorm_le hi w) hε)
  rw [show j (M w) - N (i w) = j ((M - L) w) + (j (L w) - N' (i w)) - (N - N') (i w) by
    simp only [sub_apply, map_sub]; abel]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add e₁ (h w)))
    e₂).trans_eq ?_)
  ring

end Change

/-- **Nearby operators are patched**, with the changes times the bound added to the error. -/
theorem isPatched_of_norm_sub_le (h : P.IsPatched L L₁ L₂ c η) (hE : ‖P.cutE‖ ≤ c)
    (hE' : ‖P.cutE'‖ ≤ c) {ε : ℝ} (h₀ : ‖M - L‖ ≤ ε) (h₁ : ‖M₁ - L₁‖ ≤ ε) (h₂ : ‖M₂ - L₂‖ ≤ ε) :
    P.IsPatched M M₁ M₂ c (η + 2 * c * ε) :=
  have hc : 0 ≤ c := zero_le_one.trans h.one_le
  ⟨h.one_le, h.cutW_le, h.resW_le, h.resE_le,
    norm_insert_comm_le hc h.cutW_le.1 hE h₀ h₁ h.ins,
    norm_insert_comm_le hc h.cutW_le.2 hE' h₀ h₂ h.ins',
    norm_restrict_comm_le hc h.resW_le.1 h.resE_le.1 h₀ h₁ h.res,
    norm_restrict_comm_le hc h.resW_le.2 h.resE_le.2 h₀ h₂ h.res'⟩

/-- A convex combination of two short differences is short. -/
theorem norm_combination_sub_le {a b a' b' : E} {r u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v = 1) (ha : ‖a - b‖ ≤ r) (hb : ‖a' - b'‖ ≤ r) :
    ‖u • a + v • a' - (u • b + v • b')‖ ≤ r := by
  rw [show u • a + v • a' - (u • b + v • b') = u • (a - b) + v • (a' - b') by module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
  calc u * ‖a - b‖ + v * ‖a' - b'‖ ≤ u * r + v * r := by gcongr
    _ = r := by rw [← add_mul, huv, one_mul]

/-- **Convex combinations of patched operators are patched.** -/
theorem isPatched_combination (h : P.IsPatched L L₁ L₂ c η) (h' : P.IsPatched M M₁ M₂ c η)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    P.IsPatched (u • L + v • M) (u • L₁ + v • M₁) (u • L₂ + v • M₂) c η :=
  ⟨h.one_le, h.cutW_le, h.resW_le, h.resE_le,
    fun x => by simpa using norm_combination_sub_le hu hv huv (h.ins x) (h'.ins x),
    fun x => by simpa using norm_combination_sub_le hu hv huv (h.ins' x) (h'.ins' x),
    fun w => by simpa using norm_combination_sub_le hu hv huv (h.res w) (h'.res w),
    fun w => by simpa using norm_combination_sub_le hu hv huv (h.res' w) (h'.res' w)⟩

end FloerTheory.RectangleSigns

end
