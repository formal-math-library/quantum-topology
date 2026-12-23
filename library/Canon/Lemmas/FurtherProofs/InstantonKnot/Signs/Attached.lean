/-
Operators over one half of a manifold which is cut act on the sections over the manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UniformSign

/-!
# Attached operators

A manifold is cut into two halves.  An operator over the second half acts on the sections over the
manifold: cut off the second half of a section, apply the operator, and glue the result with zero.
If the operator is small near the place of the cut, the attached operator splits.  If the manifold
is cut again at a later place, an operator over the second half which splits there is attached to an
operator which splits.

## Main definitions

* `FurtherProofs.InstantonKnot.Pieces.attach P U`: the operator `U` over the second half, attached
  to the manifold.
* `FurtherProofs.InstantonKnot.Pieces.tail P`: the second half of a section, glued with zero.

## Main results

* `FurtherProofs.InstantonKnot.Pieces.IsBoundedBy.isSplit_attach`: attached operators split.
* `FurtherProofs.InstantonKnot.Pieces.IsTwoCuts.isSplit_attach`: they split at a later place.
-/

open Filter Topology

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F E' F' E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

namespace Pieces

section

variable {P : Pieces E F E' F'} {T T' : E →L[ℝ] F} {S S' : E' →L[ℝ] F'} {ε ε' : ℝ}

theorem IsSplit.add (h : P.IsSplit T S ε) (h' : P.IsSplit T' S' ε') :
    P.IsSplit (T + T') (S + S') (ε + ε') where
  comm_cut u := by
    rw [add_apply, add_apply, map_add, add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.comm_cut u) (h'.comm_cut u))
  comm_glue v := by
    rw [add_apply, add_apply, map_add, add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.comm_glue v) (h'.comm_glue v))

theorem IsSplit.neg (h : P.IsSplit T S ε) : P.IsSplit (-T) (-S) ε where
  comm_cut u := by
    rw [neg_apply, neg_apply, map_neg, neg_sub_neg, norm_sub_rev]
    exact h.comm_cut u
  comm_glue v := by
    rw [neg_apply, neg_apply, map_neg, neg_sub_neg, norm_sub_rev]
    exact h.comm_glue v

end

variable (P : Pieces E F (E₁ × E₂) (F₁ × F₂)) (U : E₂ →L[ℝ] F₂)

/-- The second half of an element, glued with zero. -/
noncomputable def tail : E →L[ℝ] E := P.glue ∘L .inr ℝ E₁ E₂ ∘L .snd ℝ E₁ E₂ ∘L P.cut

theorem tail_apply (x : E) : P.tail x = P.glue (0, (P.cut x).2) := rfl

/-- The operator `U` acts on the second half of an element. -/
noncomputable def attach : E →L[ℝ] F := P.glueF ∘L .inr ℝ F₁ F₂ ∘L U ∘L .snd ℝ E₁ E₂ ∘L P.cut

theorem attach_apply (x : E) : P.attach U x = P.glueF (0, U (P.cut x).2) := rfl

variable {P U} {c ε : ℝ}

/-- **Attached operators split** if they are small near the place of the cut. -/
theorem IsBoundedBy.isSplit_attach (hP : P.IsBoundedBy c) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (h : ∀ v, ‖U (P.mixing v)‖ ≤ ε * ‖v‖)
    (h' : ∀ v, ‖P.cutF (P.glueF (0, U v)) - (0, U v)‖ ≤ ε * ‖v‖) :
    P.IsSplit (P.attach U) ((0 : E₁ →L[ℝ] F₁).prodMap U) (c * ε) where
  comm_cut u := by
    rw [norm_sub_rev]
    exact (h' (P.cut u).2).trans ((mul_le_mul_of_nonneg_left ((norm_snd_le _).trans
      (hP.norm_cut u)) hε).trans_eq (by ring))
  comm_glue v := by
    have h1 : P.attach U (P.glue v) - P.glueF ((0 : E₁ →L[ℝ] F₁).prodMap U v) =
        P.glueF (0, U (P.mixing v)) := by
      rw [attach_apply, ← map_sub]
      change P.glueF ((0, U (P.cut (P.glue v)).2) - (0, U v.2)) = _
      rw [Prod.mk_sub_mk, sub_self, ← map_sub]
      rfl
    rw [h1, mul_assoc]
    exact (hP.norm_glueF _).trans (mul_le_mul_of_nonneg_left (norm_prod_le_iff.2
      ⟨norm_zero.trans_le (by positivity), h v⟩) hc)

end Pieces

variable {E₁₂ F₁₂ E₂₃ F₂₃ E₃ F₃ : Type*} [NormedAddCommGroup E₁₂] [NormedSpace ℝ E₁₂]
  [NormedAddCommGroup F₁₂] [NormedSpace ℝ F₁₂] [NormedAddCommGroup E₂₃] [NormedSpace ℝ E₂₃]
  [NormedAddCommGroup F₂₃] [NormedSpace ℝ F₂₃] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] {c ε : ℝ}

namespace Pieces.IsTwoCuts

section Same

variable {A : Pieces E F (E₁₂ × E₃) (F₁₂ × F₃)} {B : Pieces E₁₂ F₁₂ (E₁ × E₂) (F₁ × F₂)}
  {C : Pieces E F (E₁ × E₂₃) (F₁ × F₂₃)} {D : Pieces E₂₃ F₂₃ (E₂ × E₃) (F₂ × F₃)}
  {U : E₂₃ →L[ℝ] F₂₃} {U₂ : E₂ →L[ℝ] F₂} {U₃ : E₃ →L[ℝ] F₃}

/-- **An attached operator splits at a later place** if it does so over the second half. -/
theorem isSplit_attach (h : IsTwoCuts A B C D) (hB : B.IsBoundedBy c) (hC : C.IsBoundedBy c)
    (hc : 1 ≤ c) (hε : 0 ≤ ε) (hU : D.IsSplit U (U₂.prodMap U₃) ε) :
    A.IsSplit (C.attach U) ((B.attach U₂).prodMap U₃) (c ^ 2 * ε) where
  comm_cut u := by
    have h1 := (hU.comm_cut (C.cut u).2).trans (mul_le_mul_of_nonneg_left
      ((norm_snd_le _).trans (hC.norm_cut u)) hε)
    rw [h.cut_snd] at h1
    have h2 : ((B.attach U₂).prodMap U₃) (A.cut u) - A.cutF (C.attach U u) =
        (B.glueF (0, U₂ (B.cut (A.cut u).1).2 - (D.cutF (U (C.cut u).2)).1),
          U₃ (A.cut u).2 - (D.cutF (U (C.cut u).2)).2) := by
      rw [attach_apply, h.cutF_glueF]
      refine Prod.ext ?_ rfl
      change B.attach U₂ (A.cut u).1 - B.glueF (0, (D.cutF (U (C.cut u).2)).1) = _
      rw [attach_apply, ← map_sub, Prod.mk_sub_mk, sub_self]
    have h3 : ‖((0 : F₁), U₂ (B.cut (A.cut u).1).2 - (D.cutF (U (C.cut u).2)).1)‖ ≤
        ε * (c * ‖u‖) :=
      norm_prod_le_iff.2 ⟨norm_zero.trans_le (by positivity), (norm_fst_le _).trans h1⟩
    rw [h2]
    refine norm_prod_le_iff.2 ⟨(hB.norm_glueF _).trans ((mul_le_mul_of_nonneg_left h3
      (by positivity)).trans_eq (by ring)), ((norm_snd_le _).trans h1).trans ?_⟩
    have h4 := le_mul_of_one_le_left (by positivity : 0 ≤ ε * (c * ‖u‖)) hc
    linarith
  comm_glue v := by
    have h1 := hU.comm_glue ((B.cut v.1).2, v.2)
    have h2 : C.attach U (A.glue v) - A.glueF (((B.attach U₂).prodMap U₃) v) =
        C.glueF (0, U (D.glue ((B.cut v.1).2, v.2)) -
          D.glueF ((U₂.prodMap U₃) ((B.cut v.1).2, v.2))) := by
      rw [attach_apply, show A.glue v = A.glue (v.1, v.2) from rfl, h.cut_glue']
      change C.glueF (0, U (D.glue ((B.cut v.1).2, v.2))) -
        A.glueF (B.glueF (0, U₂ (B.cut v.1).2), U₃ v.2) = _
      rw [h.glueF_glueF, ← map_sub, Prod.mk_sub_mk, sub_self]
      rfl
    have h3 : ‖((B.cut v.1).2, v.2)‖ ≤ c * ‖v‖ := norm_prod_le_iff.2
      ⟨(norm_snd_le _).trans ((hB.norm_cut _).trans (mul_le_mul_of_nonneg_left (norm_fst_le v)
        (by positivity))), (norm_snd_le v).trans (le_mul_of_one_le_left (norm_nonneg v) hc)⟩
    rw [h2]
    exact (hC.norm_glueF _).trans ((mul_le_mul_of_nonneg_left (norm_prod_le_iff.2
      ⟨norm_zero.trans_le (by positivity), h1.trans (mul_le_mul_of_nonneg_left h3 hε)⟩)
        (by positivity)).trans_eq (by ring))

/-- Only the part of an attached operator before a later place is left if the part of the element
after this place is taken away. -/
theorem attach_sub_tail (h : IsTwoCuts A B C D) (U : E₂₃ →L[ℝ] F₂₃) (x : E) :
    C.attach U (x - A.tail x) = C.glueF (0, U ((C.cut x).2 - D.tail (C.cut x).2)) := by
  rw [attach_apply, map_sub, tail_apply, h.cut_glue', map_zero, tail_apply, h.cut_snd]
  rfl

end Same

section Different

variable {A : Pieces E F (E₁₂ × E₃) (F₁₂ × F₃)} {B : Pieces E₁₂ F₁₂ (E₂ × E₁) (F₂ × F₁)}
  {C : Pieces E F (E₂₃ × E₁) (F₂₃ × F₁)} {D : Pieces E₂₃ F₂₃ (E₂ × E₃) (F₂ × F₃)}

/-- An operator which is attached to one end splits at another end. -/
theorem isSplit_attach_swap (h : IsTwoCuts A B.swap C.swap D) (U : E₁ →L[ℝ] F₁) :
    A.IsSplit (C.attach U) ((B.attach U).prodMap 0) 0 where
  comm_cut u := by
    have h1 := h.cutF_glueF (U (C.cut u).2) 0
    rw [map_zero] at h1
    have h2 : (C.cut u).2 = (B.cut (A.cut u).1).2 := h.cut_fst u
    have h3 : ((B.attach U).prodMap 0) (A.cut u) = A.cutF (C.attach U u) := by
      refine Eq.trans ?_ h1.symm
      rw [h2]
      rfl
    rw [h3, sub_self, norm_zero, zero_mul]
  comm_glue v := by
    have h1 := h.glueF_glueF (U (B.cut v.1).2) 0 0
    rw [Prod.mk_zero_zero, map_zero] at h1
    have h2 : (C.cut (A.glue v)).2 = (B.cut v.1).2 := congrArg Prod.fst (h.cut_glue' v.1 v.2)
    have h3 : C.attach U (A.glue v) = A.glueF (((B.attach U).prodMap 0) v) := by
      rw [attach_apply, h2]
      exact h1.symm
    rw [h3, sub_self, norm_zero, zero_mul]

/-- An operator which is attached to one end vanishes on the sections over another end. -/
theorem attach_tail (h : IsTwoCuts A B.swap C.swap D) (U : E₁ →L[ℝ] F₁) (x : E) :
    C.attach U (A.tail x) = 0 := by
  have h1 : (C.cut (A.tail x)).2 = (B.cut 0).2 := congrArg Prod.fst (h.cut_glue' 0 (A.cut x).2)
  rw [attach_apply, h1, map_zero, Prod.snd_zero, map_zero, Prod.mk_zero_zero, map_zero]

/-- An operator which is attached to one end does not see a cut of another end. -/
theorem attach_mixing_swap (h : IsTwoCuts A B.swap C.swap D) (U : E₁ →L[ℝ] F₁) (v : E₃ × E₁₂) :
    B.attach U (A.swap.mixing v) = 0 := by
  have h1 : (C.cut (A.glue (v.2, v.1))).2 = (B.cut (A.cut (A.glue (v.2, v.1))).1).2 := h.cut_fst _
  have h2 : (C.cut (A.glue (v.2, v.1))).2 = (B.cut v.2).2 := congrArg Prod.fst (h.cut_glue' v.2 v.1)
  have h3 : (B.cut (A.swap.mixing v)).2 = 0 := by
    change (B.cut ((A.cut (A.glue (v.2, v.1))).1 - v.2)).2 = 0
    rw [map_sub, Prod.snd_sub, ← h1, h2, sub_self]
  rw [attach_apply, h3, map_zero, Prod.mk_zero_zero, map_zero]

end Different

end Pieces.IsTwoCuts

end FurtherProofs.InstantonKnot
