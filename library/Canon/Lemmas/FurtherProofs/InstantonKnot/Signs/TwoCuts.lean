/-
Operators on a manifold which is cut at two places.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Exhausting

/-!
# Two cuts

A manifold is cut at two places into three pieces.  One may first cut at the later place, and then
cut the first half again, or first cut at the earlier place, and then cut the second half again.  An
operator which almost splits in the first way also splits in the second way.  So its sign relative
to an operator which only splits at the earlier place is a relative sign on the second half, even if
this half is a long manifold which is glued itself.

## Main definitions

* `FurtherProofs.InstantonKnot.Pieces.IsTwoCuts A B C D`: `A` cuts at the later place, `B` cuts
  the first half again, `C` cuts at the earlier place, `D` cuts the second half again.
* `FurtherProofs.InstantonKnot.Pieces.mixing`: glueing and cutting again on the second half.
* `FurtherProofs.InstantonKnot.IsInvertibleBy S c`: bounds for an operator and its inverse.

## Main results

* `FurtherProofs.InstantonKnot.Pieces.IsTwoCuts.isSplit`: operators split in both ways.
* `FurtherProofs.InstantonKnot.Pieces.IsTwoCuts.relSign_eq`: relative signs.
-/

namespace FurtherProofs.InstantonKnot

open PropertyP

section

variable {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {S : E →L[ℝ] F} {S' : E' →L[ℝ] F'} {c k : ℝ}

/-- The operator `S` is invertible, and `S` and its inverse are bounded by `c`. -/
structure IsInvertibleBy (S : E →L[ℝ] F) (c : ℝ) : Prop where
  isInvertible : S.IsInvertible
  norm_apply_le (x : E) : ‖S x‖ ≤ c * ‖x‖
  norm_le (x : E) : ‖x‖ ≤ c * ‖S x‖

namespace IsInvertibleBy

theorem norm_inverse_le (h : IsInvertibleBy S c) (y : F) : ‖S.inverse y‖ ≤ c * ‖y‖ := by
  simpa only [h.isInvertible.self_apply_inverse] using h.norm_le (S.inverse y)

theorem mono (h : IsInvertibleBy S c) (hc : c ≤ k) : IsInvertibleBy S k where
  isInvertible := h.isInvertible
  norm_apply_le x := (h.norm_apply_le x).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg x))
  norm_le x := (h.norm_le x).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))

theorem prodMap (h : IsInvertibleBy S c) (h' : IsInvertibleBy S' c) (hc : 0 ≤ c) :
    IsInvertibleBy (S.prodMap S') c where
  isInvertible := h.isInvertible.prodMap h'.isInvertible
  norm_apply_le x := norm_prod_le_iff.2
    ⟨(h.norm_apply_le _).trans (mul_le_mul_of_nonneg_left (norm_fst_le x) hc),
      (h'.norm_apply_le _).trans (mul_le_mul_of_nonneg_left (norm_snd_le x) hc)⟩
  norm_le x := norm_prod_le_iff.2
    ⟨(h.norm_le _).trans (mul_le_mul_of_nonneg_left (norm_fst_le (S.prodMap S' x)) hc),
      (h'.norm_le _).trans (mul_le_mul_of_nonneg_left (norm_snd_le (S.prodMap S' x)) hc)⟩

end IsInvertibleBy

/-- Each invertible operator has a bound. -/
theorem exists_isInvertibleBy (hS : S.IsInvertible) : ∃ c, IsInvertibleBy S c := by
  refine ⟨max ‖S‖ ‖S.inverse‖, hS, fun x => ?_, fun x => ?_⟩
  · exact (S.le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x))
  · have h := S.inverse.le_opNorm (S x)
    rw [hS.inverse_apply_self] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end

namespace Pieces

variable {E F E₁₂ F₁₂ E₂₃ F₂₃ E₁ F₁ E₂ F₂ E₃ F₃ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₁₂] [NormedSpace ℝ E₁₂]
  [NormedAddCommGroup F₁₂] [NormedSpace ℝ F₁₂] [NormedAddCommGroup E₂₃] [NormedSpace ℝ E₂₃]
  [NormedAddCommGroup F₂₃] [NormedSpace ℝ F₂₃] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]

/-- A manifold is cut at two places.  `A` cuts at the later place, `B` cuts the first half again,
`C` cuts at the earlier place, `D` cuts the second half again. -/
structure IsTwoCuts (A : Pieces E F (E₁₂ × E₃) (F₁₂ × F₃)) (B : Pieces E₁₂ F₁₂ (E₁ × E₂) (F₁ × F₂))
    (C : Pieces E F (E₁ × E₂₃) (F₁ × F₂₃)) (D : Pieces E₂₃ F₂₃ (E₂ × E₃) (F₂ × F₃)) : Prop where
  cut_fst (x : E) : (C.cut x).1 = (B.cut (A.cut x).1).1
  cut_snd (x : E) : D.cut (C.cut x).2 = ((B.cut (A.cut x).1).2, (A.cut x).2)
  cut_glue (x₁ : E₁) (x : E₂₃) :
    A.cut (C.glue (x₁, x)) = (B.glue (x₁, (D.cut x).1), (D.cut x).2)
  cut_glue' (x : E₁₂) (x₃ : E₃) :
    C.cut (A.glue (x, x₃)) = ((B.cut x).1, D.glue ((B.cut x).2, x₃))
  cutF_fst (y : F) : (C.cutF y).1 = (B.cutF (A.cutF y).1).1
  cutF_snd (y : F) : D.cutF (C.cutF y).2 = ((B.cutF (A.cutF y).1).2, (A.cutF y).2)
  cutF_glueF (y₁ : F₁) (y : F₂₃) :
    A.cutF (C.glueF (y₁, y)) = (B.glueF (y₁, (D.cutF y).1), (D.cutF y).2)
  cutF_glueF' (y : F₁₂) (y₃ : F₃) :
    C.cutF (A.glueF (y, y₃)) = ((B.cutF y).1, D.glueF ((B.cutF y).2, y₃))
  glueF_glueF (y₁ : F₁) (y₂ : F₂) (y₃ : F₃) :
    A.glueF (B.glueF (y₁, y₂), y₃) = C.glueF (y₁, D.glueF (y₂, y₃))

/-- The halves in the other order. -/
noncomputable def swap (P : Pieces E F (E₁ × E₂) (F₁ × F₂)) : Pieces E F (E₂ × E₁) (F₂ × F₁) where
  cut := (ContinuousLinearEquiv.prodComm ℝ E₁ E₂ : E₁ × E₂ →L[ℝ] E₂ × E₁) ∘L P.cut
  cutF := (ContinuousLinearEquiv.prodComm ℝ F₁ F₂ : F₁ × F₂ →L[ℝ] F₂ × F₁) ∘L P.cutF
  glue := P.glue ∘L (ContinuousLinearEquiv.prodComm ℝ E₂ E₁ : E₂ × E₁ →L[ℝ] E₁ × E₂)
  glueF := P.glueF ∘L (ContinuousLinearEquiv.prodComm ℝ F₂ F₁ : F₂ × F₁ →L[ℝ] F₁ × F₂)
  glue_cut u := P.glue_cut u
  glueF_cutF w := P.glueF_cutF w

variable {A : Pieces E F (E₁₂ × E₃) (F₁₂ × F₃)} {B : Pieces E₁₂ F₁₂ (E₁ × E₂) (F₁ × F₂)}
  {C : Pieces E F (E₁ × E₂₃) (F₁ × F₂₃)} {D : Pieces E₂₃ F₂₃ (E₂ × E₃) (F₂ × F₃)} {c ε : ℝ}
  {G : E →L[ℝ] F} {G₁₂ : E₁₂ →L[ℝ] F₁₂} {W : E₂₃ →L[ℝ] F₂₃} {S₁ : E₁ →L[ℝ] F₁} {S₂ : E₂ →L[ℝ] F₂}
  {S₃ : E₃ →L[ℝ] F₃}

/-- The two cuts from the other side. -/
theorem IsTwoCuts.swap (h : IsTwoCuts A B C D) : IsTwoCuts C.swap D.swap A.swap B.swap where
  cut_fst x := (congrArg Prod.snd (h.cut_snd x)).symm
  cut_snd x := Prod.ext (congrArg Prod.fst (h.cut_snd x)).symm (h.cut_fst x).symm
  cut_glue x₃ x := congrArg Prod.swap (h.cut_glue' x x₃)
  cut_glue' x x₁ := congrArg Prod.swap (h.cut_glue x₁ x)
  cutF_fst y := (congrArg Prod.snd (h.cutF_snd y)).symm
  cutF_snd y := Prod.ext (congrArg Prod.fst (h.cutF_snd y)).symm (h.cutF_fst y).symm
  cutF_glueF y₃ y := congrArg Prod.swap (h.cutF_glueF' y y₃)
  cutF_glueF' y y₁ := congrArg Prod.swap (h.cutF_glueF y₁ y)
  glueF_glueF y₃ y₂ y₁ := (h.glueF_glueF y₁ y₂ y₃).symm

/-- An element is small if its pieces are. -/
private theorem norm_le_of_norm_cutF_le {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {P : Pieces E F E' F'} (hP : P.IsBoundedBy c)
    (hc : 1 ≤ c) {y : F} {k : ℝ} (hy : ‖P.cutF y‖ ≤ k) : ‖y‖ ≤ c * k := by
  rw [← P.glueF_cutF y]
  exact (hP.norm_glueF _).trans (mul_le_mul_of_nonneg_left hy (zero_le_one.trans hc))

/-- **An operator which splits at both places** splits in both ways. -/
theorem IsTwoCuts.isSplit (h : IsTwoCuts A B C D) (hA : A.IsBoundedBy c) (hB : B.IsBoundedBy c)
    (hC : C.IsBoundedBy c) (hD : D.IsBoundedBy c) (hc : 1 ≤ c) (hε : 0 ≤ ε)
    (hG : A.IsSplit G (G₁₂.prodMap S₃) ε) (hG₁₂ : B.IsSplit G₁₂ (S₁.prodMap S₂) ε)
    (hW : D.IsSplit W (S₂.prodMap S₃) ε) : C.IsSplit G (S₁.prodMap W) (3 * c ^ 2 * ε) := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hle {k l : ℝ} (hkl : k ≤ c * l) : ε * k ≤ c * (ε * l) :=
    (mul_le_mul_of_nonneg_left hkl hε).trans_eq (mul_left_comm _ _ _)
  refine ⟨fun u => ?_, fun v => ?_⟩
  · have he0 := mul_nonneg hε (norm_nonneg u)
    have he := le_mul_of_one_le_left he0 hc
    have hce := mul_le_mul_of_nonneg_left he hc0
    have h1 : ‖(G₁₂ (A.cut u).1, S₃ (A.cut u).2) - A.cutF (G u)‖ ≤ ε * ‖u‖ := hG.comm_cut u
    have h2 : ‖(S₁ (B.cut (A.cut u).1).1, S₂ (B.cut (A.cut u).1).2) - B.cutF (G₁₂ (A.cut u).1)‖ ≤
        c * (ε * ‖u‖) := (hG₁₂.comm_cut _).trans (hle ((norm_fst_le _).trans (hA.norm_cut u)))
    have h3 : ‖B.cutF (G₁₂ (A.cut u).1) - B.cutF (A.cutF (G u)).1‖ ≤ c * (ε * ‖u‖) := by
      rw [← map_sub]
      exact (hB.norm_cutF _).trans (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans h1) hc0)
    have h4 := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h2 h3)
    have h5 : ‖(S₂ (D.cut (C.cut u).2).1, S₃ (D.cut (C.cut u).2).2) - D.cutF (W (C.cut u).2)‖ ≤
        c * (ε * ‖u‖) := (hW.comm_cut _).trans (hle ((norm_snd_le _).trans (hC.norm_cut u)))
    have h6 : ‖(S₂ (B.cut (A.cut u).1).2, S₃ (A.cut u).2) - D.cutF (C.cutF (G u)).2‖ ≤
        c * (ε * ‖u‖) + c * (ε * ‖u‖) := by
      rw [h.cutF_snd]
      exact norm_prod_le_iff.2 ⟨(norm_snd_le _).trans h4,
        ((norm_snd_le _).trans h1).trans (by linarith)⟩
    rw [h.cut_snd, norm_sub_rev] at h5
    have h7 := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h5 h6)
    rw [← map_sub] at h7
    refine norm_prod_le_iff.2 ⟨?_, (norm_le_of_norm_cutF_le hD hc h7).trans (le_of_eq (by ring))⟩
    change ‖S₁ (C.cut u).1 - (C.cutF (G u)).1‖ ≤ _
    rw [h.cut_fst, h.cutF_fst]
    exact ((norm_fst_le _).trans h4).trans (by linarith)
  · have he0 := mul_nonneg hε (norm_nonneg v)
    have he := le_mul_of_one_le_left he0 hc
    have h1 := (hG.comm_cut _).trans (hle (hC.norm_glue v))
    have h2 : ‖(v.1, (D.cut v.2).1)‖ ≤ c * ‖v‖ := norm_prod_le_iff.2
      ⟨(norm_fst_le v).trans (le_mul_of_one_le_left (norm_nonneg v) hc), (norm_fst_le _).trans
        ((hD.norm_cut _).trans (mul_le_mul_of_nonneg_left (norm_snd_le v) hc0))⟩
    have h3 : ‖G₁₂ (B.glue (v.1, (D.cut v.2).1)) - B.glueF (S₁ v.1, S₂ (D.cut v.2).1)‖ ≤
        c * (ε * ‖v‖) := (hG₁₂.comm_glue _).trans (hle h2)
    have h4 : ‖(S₂ (D.cut v.2).1, S₃ (D.cut v.2).2) - D.cutF (W v.2)‖ ≤ ε * ‖v‖ :=
      (hW.comm_cut _).trans (mul_le_mul_of_nonneg_left (norm_snd_le v) hε)
    have h5 : ‖B.glueF (S₁ v.1, S₂ (D.cut v.2).1) - B.glueF (S₁ v.1, (D.cutF (W v.2)).1)‖ ≤
        c * (ε * ‖v‖) := by
      rw [← map_sub, Prod.mk_sub_mk, sub_self]
      refine (hB.norm_glueF _).trans (mul_le_mul_of_nonneg_left
        (norm_prod_le_iff.2 ⟨norm_zero.trans_le he0, (norm_fst_le _).trans h4⟩) hc0)
    have h6 := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h3 h5)
    have h7 : ‖((G₁₂.prodMap S₃) (A.cut (C.glue v))) - A.cutF (C.glueF (S₁ v.1, W v.2))‖ ≤
        c * (ε * ‖v‖) + c * (ε * ‖v‖) := by
      rw [show C.glue v = C.glue (v.1, v.2) from rfl, h.cut_glue, h.cutF_glueF]
      exact norm_prod_le_iff.2 ⟨h6, ((norm_snd_le _).trans h4).trans (by linarith)⟩
    rw [norm_sub_rev] at h1
    have h8 := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h7)
    rw [← map_sub] at h8
    exact (norm_le_of_norm_cutF_le hA hc h8).trans (le_of_eq (by ring))

/-- What is left of `v` on the second half if `v` is glued and cut again. -/
noncomputable def mixing (P : Pieces E F (E₁ × E₂) (F₁ × F₂)) : E₁ × E₂ →L[ℝ] E₂ :=
  .snd ℝ E₁ E₂ ∘L P.cut ∘L P.glue - .snd ℝ E₁ E₂

theorem IsTwoCuts.cut_mixing (h : IsTwoCuts A B C D) (v : E₁ × E₂₃) :
    D.cut (C.mixing v) = (B.mixing (v.1, (D.cut v.2).1), 0) := by
  change D.cut ((C.cut (C.glue (v.1, v.2))).2 - v.2) =
    ((B.cut (B.glue (v.1, (D.cut v.2).1))).2 - (D.cut v.2).1, 0)
  rw [map_sub, h.cut_snd, h.cut_glue]
  exact Prod.ext rfl (sub_self _)

variable {V L : E₂₃ →L[ℝ] F₂₃} {L₂ : E₂ →L[ℝ] F₂} {L₃ : E₃ →L[ℝ] F₃}

/-- Two operators on the second half agree near the earlier cut, if both of them look like `L`
there. -/
private theorem IsTwoCuts.norm_sub_mixing_le (h : IsTwoCuts A B C D) (hC : C.IsBoundedBy c)
    (hD : D.IsBoundedBy c) (hc : 1 ≤ c) (hε : 0 ≤ ε) (hW : D.IsSplit W (S₂.prodMap S₃) ε)
    (hL : D.IsSplit L (L₂.prodMap L₃) ε) (hV : ∀ v, ‖V (C.mixing v) - L (C.mixing v)‖ ≤ ε * ‖v‖)
    (hS₂ : ∀ v, ‖S₂ (B.mixing v) - L₂ (B.mixing v)‖ ≤ ε * ‖v‖) (v : E₁ × E₂₃) :
    ‖(W - V) (C.mixing v)‖ ≤ 6 * c ^ 3 * ε * ‖v‖ := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have he0 := mul_nonneg hε (norm_nonneg v)
  have h1 : ‖C.mixing v‖ ≤ 2 * c ^ 2 * ‖v‖ := by
    have h2 := (norm_snd_le _).trans ((hC.norm_cut _).trans
      (mul_le_mul_of_nonneg_left (hC.norm_glue v) hc0))
    have h3 := (norm_sub_le _ _).trans (add_le_add h2 (norm_snd_le v))
    exact h3.trans (by nlinarith [norm_nonneg v, one_le_pow₀ hc (n := 2)])
  have h2 : ‖(v.1, (D.cut v.2).1)‖ ≤ c * ‖v‖ := norm_prod_le_iff.2
    ⟨(norm_fst_le v).trans (le_mul_of_one_le_left (norm_nonneg v) hc), (norm_fst_le _).trans
      ((hD.norm_cut _).trans (mul_le_mul_of_nonneg_left (norm_snd_le v) hc0))⟩
  have h3 := (hW.comm_cut _).trans (mul_le_mul_of_nonneg_left h1 hε)
  have h4 := (hL.comm_cut _).trans (mul_le_mul_of_nonneg_left h1 hε)
  have h5 : ‖(S₂.prodMap S₃) (D.cut (C.mixing v)) - (L₂.prodMap L₃) (D.cut (C.mixing v))‖ ≤
      ε * (c * ‖v‖) := by
    rw [h.cut_mixing]
    refine norm_prod_le_iff.2 ⟨(hS₂ _).trans (mul_le_mul_of_nonneg_left h2 hε), ?_⟩
    change ‖S₃ 0 - L₃ 0‖ ≤ _
    rw [map_zero, map_zero, sub_self, norm_zero]
    positivity
  rw [norm_sub_rev] at h3
  have h6 := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h3
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h5 h4)))
  rw [← map_sub] at h6
  have h7 := norm_le_of_norm_cutF_le hD hc h6
  have h8 := hV v
  rw [norm_sub_rev] at h8
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h7 h8).trans ?_)
  have h9 : 1 ≤ c ^ 2 := one_le_pow₀ hc
  have h10 := le_mul_of_one_le_left (mul_nonneg (mul_nonneg hc0 hc0) he0) hc
  nlinarith [mul_nonneg hc0 he0]

theorem IsSplit.mono {P : Pieces E F E₁ F₁} {k : ℝ} (h : P.IsSplit G S₁ ε) (hε : ε ≤ k) :
    P.IsSplit G S₁ k where
  comm_cut u := (h.comm_cut u).trans (mul_le_mul_of_nonneg_right hε (norm_nonneg u))
  comm_glue v := (h.comm_glue v).trans (mul_le_mul_of_nonneg_right hε (norm_nonneg v))

/-- An operator which almost splits is bounded and has a bounded inverse if the operator on the
pieces is. -/
theorem IsSplit.isInvertibleBy [CompleteSpace E] [CompleteSpace F] {P : Pieces E F E₁ F₁}
    (h : P.IsSplit G S₁ ε) (hP : P.IsBoundedBy c) (hS : IsInvertibleBy S₁ c) (hc : 1 ≤ c)
    (hε : 0 ≤ ε) (hsmall : 2 * c ^ 2 * ε ≤ 1) : IsInvertibleBy G (2 * c ^ 3) := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  obtain ⟨e, rfl, he⟩ := h.exists_equiv hP hS.isInvertible hc hS.norm_inverse_le hε hsmall
  refine ⟨⟨e, rfl⟩, fun x => ?_, fun y => ?_⟩
  · have h1 : ‖P.cutF (e x)‖ ≤ ε * ‖x‖ + c * (c * ‖x‖) := by
      have h2 := h.comm_cut x
      rw [norm_sub_rev] at h2
      have h3 := norm_le_norm_add_norm_sub' (P.cutF (e x)) (S₁ (P.cut x))
      rw [add_comm] at h3
      exact h3.trans (add_le_add h2 ((hS.norm_apply_le _).trans
        (mul_le_mul_of_nonneg_left (hP.norm_cut x) hc0)))
    refine (norm_le_of_norm_cutF_le hP hc h1).trans ?_
    have h2 : ε ≤ c ^ 2 := by nlinarith [one_le_pow₀ hc (n := 2)]
    nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg hc0 (norm_nonneg x))]
  · simpa using he (e y)

/-- **The sign of an operator which splits at both places**, relative to one which only splits at
the earlier place: it is the relative sign on the second half. -/
theorem IsTwoCuts.relSign_eq [CompleteSpace E] [CompleteSpace F] [CompleteSpace E₁]
    [CompleteSpace E₂₃] [CompleteSpace F₂₃] (h : IsTwoCuts A B C D) (hA : A.IsBoundedBy c)
    (hB : B.IsBoundedBy c) (hC : C.IsBoundedBy c) (hD : D.IsBoundedBy c) (hc : 1 ≤ c) (hε : 0 ≤ ε)
    (hsmall : 10 ^ 9 * c ^ 39 * ε ≤ 1) (hG : A.IsSplit G (G₁₂.prodMap S₃) ε)
    (hG₁₂ : B.IsSplit G₁₂ (S₁.prodMap S₂) ε) (hW : D.IsSplit W (S₂.prodMap S₃) ε)
    {G' : E →L[ℝ] F} (hG' : C.IsSplit G' (S₁.prodMap V) ε) (hL : D.IsSplit L (L₂.prodMap L₃) ε)
    (hV : ∀ v, ‖V (C.mixing v) - L (C.mixing v)‖ ≤ ε * ‖v‖)
    (hS₂ : ∀ v, ‖S₂ (B.mixing v) - L₂ (B.mixing v)‖ ≤ ε * ‖v‖) (h₁ : IsInvertibleBy S₁ c)
    (h₂ : IsInvertibleBy S₂ c) (h₃ : IsInvertibleBy S₃ c) (hVi : IsInvertibleBy V c)
    (hGG' : G - G' ∈ approximable E F) (hVW : W - V ∈ approximable E₂₃ F₂₃) :
    relSign G' G = relSign V W := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hc3 : c ≤ c ^ 3 := le_self_pow₀ hc (by norm_num)
  have hpow : c ^ 2 ≤ c ^ 39 := pow_le_pow_right₀ hc (by norm_num)
  have hWi := hW.isInvertibleBy hD (h₂.prodMap h₃ hc0) hc hε
    (by nlinarith [mul_le_mul_of_nonneg_right hpow hε])
  have h4 := h.isSplit hA hB hC hD hc hε hG hG₁₂ hW
  have h5 : S₁ - S₁ ∈ approximable E₁ F₁ := by
    rw [sub_self]
    exact zero_mem _
  have h6 : ∀ v, (S₁.prodMap W - S₁.prodMap V) v = (0, (W - V) v.2) := fun v =>
    Prod.ext (sub_self _) rfl
  have hε6 : ε ≤ 6 * c ^ 3 * ε := le_mul_of_one_le_left hε (by linarith)
  have h7 := (h₁.prodMap hVi hc0).mono (show c ≤ 3 * c ^ 3 by linarith)
  have h8 := ((h₁.mono (show c ≤ 2 * c ^ 3 by linarith)).prodMap hWi (by positivity)).mono
    (show 2 * c ^ 3 ≤ 3 * c ^ 3 by linarith)
  rw [← one_mul (relSign V W), ← relSign_self S₁, ← relSign_prodMap h₁.isInvertible
    h₁.isInvertible h5 hVi.isInvertible hWi.isInvertible hVW]
  refine Pieces.relSign_eq (c := 3 * c ^ 3) (ε := 6 * c ^ 3 * ε) (hG'.mono hε6) (h4.mono ?_)
    (hC.mono (by linarith)) h7.isInvertible h8.isInvertible (by linarith) h7.norm_inverse_le
    h8.norm_inverse_le hGG' (prodMap_mem_approximable h5 hVW) (fun v => ?_) (fun v => ?_)
    (by positivity) (by linarith)
  · nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (show 2 ≤ 3 by norm_num)) hε]
  · rw [h6]
    refine norm_prod_le_iff.2 ⟨norm_zero.trans_le (by positivity), (norm_sub_le _ _).trans
      ((add_le_add (hWi.norm_apply_le _) (hVi.norm_apply_le _)).trans ?_)⟩
    nlinarith [norm_snd_le v, norm_nonneg v.2]
  · rw [h6, h6, Prod.mk_sub_mk, sub_self, ← map_sub]
    exact norm_prod_le_iff.2 ⟨norm_zero.trans_le (by positivity),
      h.norm_sub_mixing_le hC hD hc hε hW hL hV hS₂ v⟩

end Pieces

end FurtherProofs.InstantonKnot
