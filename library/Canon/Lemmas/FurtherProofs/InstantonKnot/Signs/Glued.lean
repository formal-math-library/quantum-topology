/-
The relative sign of operators that almost split into pieces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.Parametrix
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Relative

/-!
# Relative signs of glued operators

The sections over a manifold are a retract of the pairs of sections over two pieces of it: cut a
section into two parts, and glue the parts.  We call an operator `T` almost split by the operator
`S` on the pieces if cutting and glueing intertwine the two up to a small error.  Then `T` is
invertible if `S` is, and two such operators have the relative sign of the operators on the pieces,
provided that these only differ far from the places where the sections are cut.

## Main definitions

* `FurtherProofs.InstantonKnot.Pieces E F E' F'`: bounded maps that cut and glue.
* `FurtherProofs.InstantonKnot.Pieces.IsSplit`: an operator almost splits.

## Main results

* `FurtherProofs.InstantonKnot.Pieces.IsSplit.exists_equiv`: its inverse, with a bound.
* `FurtherProofs.InstantonKnot.Pieces.relSign_eq`: the relative sign.
-/

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

variable (E F E' F') in
/-- Bounded maps that cut the elements of `E` and `F` into pieces in `E'` and `F'` and glue such
pieces. -/
structure Pieces where
  /-- Cutting the elements of `E`. -/
  cut : E →L[ℝ] E'
  /-- Cutting the elements of `F`. -/
  cutF : F →L[ℝ] F'
  /-- Glueing to an element of `E`. -/
  glue : E' →L[ℝ] E
  /-- Glueing to an element of `F`. -/
  glueF : F' →L[ℝ] F
  glue_cut (u : E) : glue (cut u) = u
  glueF_cutF (w : F) : glueF (cutF w) = w

namespace Pieces

variable (P : Pieces E F E' F') {T T' : E →L[ℝ] F} {S S' : E' →L[ℝ] F'} {c ε : ℝ}

/-- All cutting and glueing maps are bounded by `c`. -/
structure IsBoundedBy (c : ℝ) : Prop where
  norm_cut (u : E) : ‖P.cut u‖ ≤ c * ‖u‖
  norm_cutF (w : F) : ‖P.cutF w‖ ≤ c * ‖w‖
  norm_glue (v : E') : ‖P.glue v‖ ≤ c * ‖v‖
  norm_glueF (w : F') : ‖P.glueF w‖ ≤ c * ‖w‖

/-- Cutting and glueing intertwine `T` and the operator `S` on the pieces, up to `ε`. -/
structure IsSplit (T : E →L[ℝ] F) (S : E' →L[ℝ] F') (ε : ℝ) : Prop where
  comm_cut (u : E) : ‖S (P.cut u) - P.cutF (T u)‖ ≤ ε * ‖u‖
  comm_glue (v : E') : ‖T (P.glue v) - P.glueF (S v)‖ ≤ ε * ‖v‖

variable {P}

/-- **An operator that almost splits is invertible** if the operator on the pieces is. -/
theorem IsSplit.exists_equiv [CompleteSpace E] [CompleteSpace F] (h : P.IsSplit T S ε)
    (hP : P.IsBoundedBy c) (hS : S.IsInvertible) (hc : 1 ≤ c)
    (hSc : ∀ w, ‖S.inverse w‖ ≤ c * ‖w‖) (hε : 0 ≤ ε) (hsmall : 2 * c ^ 2 * ε ≤ 1) :
    ∃ D : E ≃L[ℝ] F, (D : E →L[ℝ] F) = T ∧ ∀ w, ‖D.symm w‖ ≤ 2 * c ^ 3 * ‖w‖ := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have h1 : ∀ w, ‖S.inverse (P.cutF w)‖ ≤ c ^ 2 * ‖w‖ := fun w =>
    (hSc _).trans ((mul_le_mul_of_nonneg_left (hP.norm_cutF w) hc0).trans_eq (by ring))
  obtain ⟨D, hD, hb⟩ := exists_equiv_of_parametrix T (P.glue ∘L S.inverse ∘L P.cutF)
    (fun w => by
      have h2 := h.comm_glue (S.inverse (P.cutF w))
      rw [hS.self_apply_inverse, P.glueF_cutF] at h2
      refine h2.trans ((mul_le_mul_of_nonneg_left (h1 w) hε).trans ?_)
      nlinarith [norm_nonneg w])
    fun u => by
      have h2 : P.glue (S.inverse (P.cutF (T u))) - u =
          -P.glue (S.inverse (S (P.cut u) - P.cutF (T u))) := by
        rw [map_sub, map_sub, hS.inverse_apply_self, P.glue_cut]
        abel
      have h3 := (hP.norm_glue _).trans (mul_le_mul_of_nonneg_left ((hSc _).trans
        (mul_le_mul_of_nonneg_left (h.comm_cut u) hc0)) hc0)
      simp only [ContinuousLinearMap.comp_apply]
      rw [h2, norm_neg]
      refine h3.trans ?_
      nlinarith [norm_nonneg u]
  refine ⟨D, hD, fun w => (hb w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))⟩
  have h2 : ‖P.glue ∘L S.inverse ∘L P.cutF‖ ≤ c ^ 3 :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w =>
      (hP.norm_glue _).trans ((mul_le_mul_of_nonneg_left (h1 w) hc0).trans_eq (by ring))
  linarith

omit [NormedSpace ℝ E'] [NormedSpace ℝ F'] in
/-- An operator with a lower bound near an invertible one is invertible. -/
private theorem isInvertible_of_le_norm [CompleteSpace E] {A B : E →L[ℝ] F} (hA : A.IsInvertible)
    {a : ℝ} (hB : ∀ x, a * ‖x‖ ≤ ‖B x‖) (h : ‖A - B‖ < a / 2) : B.IsInvertible := by
  refine isInvertible_of_norm_sub_lt hA (c := a / 2) (fun x => ?_) (by rwa [norm_sub_rev])
  have h1 := ContinuousLinearMap.le_of_opNorm_le _ h.le x
  have h2 := norm_sub_le (A x) ((A - B) x)
  rw [sub_apply, sub_sub_cancel, ← sub_apply] at h2
  linarith [hB x]

/-- **The relative sign of operators that almost split** is that of the operators on the pieces, if
these only differ far from the places where the elements are cut. -/
theorem relSign_eq [CompleteSpace E] [CompleteSpace F] [CompleteSpace E'] (h : P.IsSplit T S ε)
    (h' : P.IsSplit T' S' ε) (hP : P.IsBoundedBy c) (hS : S.IsInvertible) (hS' : S'.IsInvertible)
    (hc : 1 ≤ c) (hSc : ∀ w, ‖S.inverse w‖ ≤ c * ‖w‖) (hSc' : ∀ w, ‖S'.inverse w‖ ≤ c * ‖w‖)
    (hT : T' - T ∈ approximable E F) (hK : S' - S ∈ approximable E' F')
    (hKc : ∀ v, ‖(S' - S) v‖ ≤ c * ‖v‖)
    (hlives : ∀ v, ‖(S' - S) (P.cut (P.glue v)) - (S' - S) v‖ ≤ ε * ‖v‖) (hε : 0 ≤ ε)
    (hsmall : 100 * c ^ 12 * ε ≤ 1) : relSign T T' = relSign S S' := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hpow : ∀ n ≤ 12, c ^ n * ε ≤ 1 / 100 := fun n hn => by
    have := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc hn) hε
    linarith
  have hone : ∀ n : ℕ, 1 ≤ c ^ n := fun n => one_le_pow₀ hc
  obtain ⟨D, hD, hDb⟩ := h.exists_equiv hP hS hc hSc hε (by linarith [hpow 2 (by norm_num)])
  obtain ⟨D', hD', -⟩ := h'.exists_equiv hP hS' hc hSc' hε (by linarith [hpow 2 (by norm_num)])
  have hTi : T.IsInvertible := ⟨D, hD⟩
  have hTi' : T'.IsInvertible := ⟨D', hD'⟩
  have hTb : ∀ w, ‖T.inverse w‖ ≤ 2 * c ^ 3 * ‖w‖ := fun w => by
    rw [← hD, ContinuousLinearMap.inverse_equiv]
    exact hDb w
  set K := S' - S with hKdef
  let A : E →L[ℝ] E' := S.inverse ∘L K ∘L P.cut
  have hA : A ∈ approximable E E' := comp_mem_approximable _ (mem_approximable_comp hK _)
  have hAb : ∀ u, ‖A u‖ ≤ c ^ 3 * ‖u‖ := fun u =>
    ((hSc _).trans (mul_le_mul_of_nonneg_left ((hKc _).trans
      (mul_le_mul_of_nonneg_left (hP.norm_cut u) hc0)) hc0)).trans_eq (by ring)
  -- the operator on the pieces
  have hB₀ : ∀ v, ‖v‖ ≤ 2 * c ^ 2 * ‖v + S.inverse (K v)‖ := fun v => by
    have h1 : v = (v + S.inverse (K v)) - S'.inverse (K (v + S.inverse (K v))) := by
      have h2 : S' (v + S.inverse (K v)) - K (v + S.inverse (K v)) = S' v := by
        simp only [hKdef, sub_apply, map_add, map_sub, hS.self_apply_inverse,
          hS.inverse_apply_self]
        abel
      have h3 := congrArg S'.inverse h2
      rw [map_sub, hS'.inverse_apply_self, hS'.inverse_apply_self] at h3
      exact h3.symm
    have h4 := (hSc' _).trans (mul_le_mul_of_nonneg_left (hKc (v + S.inverse (K v))) hc0)
    have h5 := norm_sub_le (v + S.inverse (K v)) (S'.inverse (K (v + S.inverse (K v))))
    rw [← h1] at h5
    nlinarith [norm_nonneg (v + S.inverse (K v)), hone 2]
  have hBB₀ : ∀ v, ‖A (P.glue v) - S.inverse (K v)‖ ≤ c * ε * ‖v‖ := fun v => by
    have h1 : A (P.glue v) - S.inverse (K v) = S.inverse (K (P.cut (P.glue v)) - K v) := by
      simp [A]
    rw [h1]
    exact ((hSc _).trans (mul_le_mul_of_nonneg_left (hlives v) hc0)).trans_eq (by ring)
  have hB : ∀ v, ‖v‖ ≤ 4 * c ^ 2 * ‖v + A (P.glue v)‖ := fun v => by
    have h1 : v + S.inverse (K v) = (v + A (P.glue v)) - (A (P.glue v) - S.inverse (K v)) := by
      abel
    have h2 := norm_sub_le (v + A (P.glue v)) (A (P.glue v) - S.inverse (K v))
    rw [← h1] at h2
    have h3 := hB₀ v
    have h4 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right (hBB₀ v) _))
      (by positivity : 0 ≤ 2 * c ^ 2)
    nlinarith [hpow 3 (by norm_num), norm_nonneg v]
  have hL : ∀ u, ‖u‖ ≤ 5 * c ^ 6 * ‖u + P.glue (A u)‖ := fun u => by
    have h1 := hB (A u)
    have h2 := hAb (u + P.glue (A u))
    rw [map_add] at h2
    have h3 := norm_sub_le (u + P.glue (A u)) (P.glue (A u))
    rw [add_sub_cancel_right] at h3
    have h4 := hP.norm_glue (A u)
    have h5 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * c ^ 2))
    have h6 := h4.trans (mul_le_mul_of_nonneg_left h5 hc0)
    nlinarith [hone 6, norm_nonneg (u + P.glue (A u))]
  have hRL : ∀ u, ‖T.inverse ((T' - T) u) - P.glue (A u)‖ ≤ 6 * c ^ 6 * ε * ‖u‖ := fun u => by
    have h1 : (T' - T) u - T (P.glue (A u)) =
        (T' (P.glue (P.cut u)) - P.glueF (S' (P.cut u))) -
          (T (P.glue (P.cut u)) - P.glueF (S (P.cut u))) -
            (T (P.glue (A u)) - P.glueF (S (A u))) := by
      have h2 : S (A u) = K (P.cut u) := hS.self_apply_inverse _
      rw [P.glue_cut, h2, hKdef, sub_apply, sub_apply, map_sub]
      abel
    have h2 : T.inverse ((T' - T) u) - P.glue (A u) =
        T.inverse ((T' - T) u - T (P.glue (A u))) := by
      rw [map_sub, hTi.inverse_apply_self]
    have h3 := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (h'.comm_glue (P.cut u)) (h.comm_glue (P.cut u)))) (h.comm_glue (A u)))
    rw [← h1] at h3
    rw [h2]
    refine (hTb _).trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_)
    have h4 := mul_le_mul_of_nonneg_left (hP.norm_cut u) hε
    have h5 := mul_le_mul_of_nonneg_left (hAb u) hε
    have h6 : c ≤ c ^ 3 := le_self_pow₀ hc (by norm_num)
    have h7 : ε * ‖P.cut u‖ + ε * ‖P.cut u‖ + ε * ‖A u‖ ≤ 3 * c ^ 3 * (ε * ‖u‖) := by
      nlinarith [mul_nonneg hε (norm_nonneg u)]
    exact (mul_le_mul_of_nonneg_left h7 (by positivity)).trans_eq (by ring)
  -- the comparison
  have hεa : 6 * c ^ 6 * ε < (5 * c ^ 6)⁻¹ / 2 := by
    rw [← one_div, div_div, lt_div_iff₀ (by positivity)]
    linarith [hpow 12 le_rfl, show 6 * c ^ 6 * ε * (5 * c ^ 6 * 2) = 60 * (c ^ 12 * ε) by ring]
  have hεb : c * ε < (4 * c ^ 2)⁻¹ / 2 := by
    rw [← one_div, div_div, lt_div_iff₀ (by positivity)]
    linarith [hpow 3 (by norm_num), show c * ε * (4 * c ^ 2 * 2) = 8 * (c ^ 3 * ε) by ring]
  have hL' : ∀ u, (5 * c ^ 6)⁻¹ * ‖u‖ ≤ ‖u + (P.glue ∘L A) u‖ := fun u =>
    (inv_mul_le_iff₀ (by positivity)).2 (hL u)
  have hB' : ∀ v, (4 * c ^ 2)⁻¹ * ‖v‖ ≤ ‖v + (A ∘L P.glue) v‖ := fun v =>
    (inv_mul_le_iff₀ (by positivity)).2 (hB v)
  have hRL' : ‖T.inverse ∘L (T' - T) - P.glue ∘L A‖ < (5 * c ^ 6)⁻¹ / 2 :=
    (ContinuousLinearMap.opNorm_le_bound _ (by positivity) hRL).trans_lt hεa
  have hBB₀' : ‖S.inverse ∘L K - A ∘L P.glue‖ < (4 * c ^ 2)⁻¹ / 2 := by
    rw [norm_sub_rev]
    exact (ContinuousLinearMap.opNorm_le_bound _ (by positivity) hBB₀).trans_lt hεb
  have hinvL : (.id ℝ E + P.glue ∘L A : E →L[ℝ] E).IsInvertible :=
    isInvertible_of_le_norm (isInvertible_id_add hTi hTi') hL' (by
      rwa [add_sub_add_left_eq_sub])
  have hinvB : (.id ℝ E' + A ∘L P.glue : E' →L[ℝ] E').IsInvertible :=
    isInvertible_of_le_norm (isInvertible_id_add hS hS') hB' (by
      rwa [add_sub_add_left_eq_sub])
  rw [relSign, relSign, signOneAdd_eq_of_mem_ball (comp_mem_approximable _ hA)
    (comp_mem_approximable _ hT) hL' (mem_ball_iff_norm.2 (hRL'.trans (half_lt_self
      (by positivity)))), ← signOneAdd_comp_comm hA hinvB hinvL]
  exact (signOneAdd_eq_of_mem_ball (mem_approximable_comp hA _) (comp_mem_approximable _ hK) hB'
    (mem_ball_iff_norm.2 (hBB₀'.trans (half_lt_self (by positivity))))).symm

end Pieces

end FurtherProofs.InstantonKnot
