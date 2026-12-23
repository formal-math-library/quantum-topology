/-
Operators on a manifold which is cut into the same pieces in two ways.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BorderedCuts

/-!
# Cutting in another order

A manifold is cut into two halves, and the first half is cut again.  The last two of the three
pieces may fit together, too.  So the same pieces arise if the manifold is first cut at the other
place.  An operator which is glued in the first way is also glued in the second way.  Two such
operators with the same first piece have the relative sign of the operators on the rest.

In contrast to `Pieces.IsTwoCuts` both cuts may also pass through a common place.

## Main definition

* `FurtherProofs.InstantonKnot.Pieces.IsRecut A B C D`: the pieces are the same.

## Main results

* `FurtherProofs.InstantonKnot.Pieces.IsRecut.isSplit`: operators split in both ways.
* `FurtherProofs.InstantonKnot.Pieces.IsRecut.sign_glued`: relative signs.
-/

namespace FurtherProofs.InstantonKnot.Pieces

open PropertyP

variable {E F E₁₂ F₁₂ E₂₃ F₂₃ E₁ F₁ E₂ F₂ E₃ F₃ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₁₂] [NormedSpace ℝ E₁₂]
  [NormedAddCommGroup F₁₂] [NormedSpace ℝ F₁₂] [NormedAddCommGroup E₂₃] [NormedSpace ℝ E₂₃]
  [NormedAddCommGroup F₂₃] [NormedSpace ℝ F₂₃] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]

/-- To cut by `A` and then the first half by `B` gives the same three pieces as to cut by `C` and
then the second half by `D`. -/
structure IsRecut (A : Pieces E F (E₁₂ × E₃) (F₁₂ × F₃)) (B : Pieces E₁₂ F₁₂ (E₁ × E₂) (F₁ × F₂))
    (C : Pieces E F (E₁ × E₂₃) (F₁ × F₂₃)) (D : Pieces E₂₃ F₂₃ (E₂ × E₃) (F₂ × F₃)) : Prop where
  cut_fst (x : E) : (C.cut x).1 = (B.cut (A.cut x).1).1
  cut_snd (x : E) : D.cut (C.cut x).2 = ((B.cut (A.cut x).1).2, (A.cut x).2)
  glue_eq (x : E₁ × E₂₃) : C.glue x = A.glue (B.glue (x.1, (D.cut x.2).1), (D.cut x.2).2)
  cutF_fst (y : F) : (C.cutF y).1 = (B.cutF (A.cutF y).1).1
  cutF_snd (y : F) : D.cutF (C.cutF y).2 = ((B.cutF (A.cutF y).1).2, (A.cutF y).2)
  glueF_glueF (y₁ : F₁) (y₂ : F₂) (y₃ : F₃) :
    A.glueF (B.glueF (y₁, y₂), y₃) = C.glueF (y₁, D.glueF (y₂, y₃))

variable {A : Pieces E F (E₁₂ × E₃) (F₁₂ × F₃)} {B : Pieces E₁₂ F₁₂ (E₁ × E₂) (F₁ × F₂)}
  {C : Pieces E F (E₁ × E₂₃) (F₁ × F₂₃)} {D : Pieces E₂₃ F₂₃ (E₂ × E₃) (F₂ × F₃)} {c ε : ℝ}

theorem IsRecut.cut_mixing (h : IsRecut A B C D) (x : E₁ × E₂₃) : D.cut (C.mixing x) =
    ((B.cut (A.cut (C.glue x)).1).2, (A.cut (C.glue x)).2) - D.cut x.2 := by
  rw [← h.cut_snd, ← map_sub]
  rfl

theorem IsTwoCuts.isRecut (h : IsTwoCuts A B C D) : IsRecut A B C D where
  __ := h
  glue_eq x := by rw [← h.cut_glue, A.glue_cut]

omit [NormedSpace ℝ E] [NormedSpace ℝ E₁₂] [NormedSpace ℝ E₂₃] [NormedSpace ℝ E₁] [NormedSpace ℝ E₂]
  [NormedSpace ℝ E₃] in
private theorem norm_cut_le {f : E → E₁₂ × E₃} {g : E₁₂ → E₁ × E₂} {k : E₂ × E₃ → E₂₃}
    (hf : ∀ x, ‖f x‖ ≤ c * ‖x‖) (hg : ∀ x, ‖g x‖ ≤ c * ‖x‖) (hk : ∀ x, ‖k x‖ ≤ c * ‖x‖)
    (hc : 1 ≤ c) (x : E) : ‖((g (f x).1).1, k ((g (f x).1).2, (f x).2))‖ ≤ c ^ 3 * ‖x‖ := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have h1 := (hg _).trans (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (hf x)) hc0)
  have h2 : ‖((g (f x).1).2, (f x).2)‖ ≤ c * (c * ‖x‖) := norm_prod_le_iff.2
    ⟨(norm_snd_le _).trans h1, ((norm_snd_le _).trans (hf x)).trans
      (le_mul_of_one_le_left (by positivity) hc)⟩
  rw [show c ^ 3 * ‖x‖ = c * (c * (c * ‖x‖)) by ring]
  exact norm_prod_le_iff.2 ⟨((norm_fst_le _).trans h1).trans
    (le_mul_of_one_le_left (by positivity) hc), (hk _).trans (mul_le_mul_of_nonneg_left h2 hc0)⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ E₁₂] [NormedSpace ℝ E₂₃] [NormedSpace ℝ E₁] [NormedSpace ℝ E₂]
  [NormedSpace ℝ E₃] in
private theorem norm_glue_le {f : E₁₂ × E₃ → E} {g : E₁ × E₂ → E₁₂} {k : E₂₃ → E₂ × E₃}
    (hf : ∀ x, ‖f x‖ ≤ c * ‖x‖) (hg : ∀ x, ‖g x‖ ≤ c * ‖x‖) (hk : ∀ x, ‖k x‖ ≤ c * ‖x‖)
    (hc : 1 ≤ c) (x : E₁ × E₂₃) : ‖f (g (x.1, (k x.2).1), (k x.2).2)‖ ≤ c ^ 3 * ‖x‖ := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have h1 := (hk _).trans (mul_le_mul_of_nonneg_left (norm_snd_le x) hc0)
  have h2 : ‖(x.1, (k x.2).1)‖ ≤ c * ‖x‖ := norm_prod_le_iff.2
    ⟨(norm_fst_le x).trans (le_mul_of_one_le_left (norm_nonneg _) hc), (norm_fst_le _).trans h1⟩
  rw [show c ^ 3 * ‖x‖ = c * (c * (c * ‖x‖)) by ring]
  exact (hf _).trans (mul_le_mul_of_nonneg_left (norm_prod_le_iff.2
    ⟨(hg _).trans (mul_le_mul_of_nonneg_left h2 hc0), ((norm_snd_le _).trans h1).trans
      (le_mul_of_one_le_left (by positivity) hc)⟩) hc0)

/-- **The other order exists** if the last two pieces fit together. -/
theorem exists_isRecut
    (h : ∀ x, D.cut (D.glue ((B.cut (A.cut x).1).2, (A.cut x).2)) =
      ((B.cut (A.cut x).1).2, (A.cut x).2))
    (hF : ∀ y, D.cutF (D.glueF ((B.cutF (A.cutF y).1).2, (A.cutF y).2)) =
      ((B.cutF (A.cutF y).1).2, (A.cutF y).2))
    (hG : ∀ y₁ y, A.glueF (B.glueF (y₁, (D.cutF (D.glueF y)).1), (D.cutF (D.glueF y)).2) =
      A.glueF (B.glueF (y₁, y.1), y.2)) (hA : A.IsBoundedBy c) (hB : B.IsBoundedBy c)
    (hD : D.IsBoundedBy c) (hc : 1 ≤ c) : ∃ C, IsRecut A B C D ∧ C.IsBoundedBy (c ^ 3) := by
  refine ⟨⟨
    ((ContinuousLinearMap.fst ℝ E₁ E₂ ∘L B.cut ∘L .fst ℝ E₁₂ E₃).prod (D.glue ∘L
      ((ContinuousLinearMap.snd ℝ E₁ E₂ ∘L B.cut ∘L .fst ℝ E₁₂ E₃).prod (.snd ℝ E₁₂ E₃)))) ∘L A.cut,
    ((ContinuousLinearMap.fst ℝ F₁ F₂ ∘L B.cutF ∘L .fst ℝ F₁₂ F₃).prod (D.glueF ∘L
      ((ContinuousLinearMap.snd ℝ F₁ F₂ ∘L B.cutF ∘L .fst ℝ F₁₂ F₃).prod (.snd ℝ F₁₂ F₃)))) ∘L
        A.cutF,
    A.glue ∘L (B.glue ∘L (ContinuousLinearMap.id ℝ E₁).prodMap (.fst ℝ E₂ E₃ ∘L D.cut)).prod
      (.snd ℝ E₂ E₃ ∘L D.cut ∘L .snd ℝ E₁ E₂₃),
    A.glueF ∘L (B.glueF ∘L (ContinuousLinearMap.id ℝ F₁).prodMap (.fst ℝ F₂ F₃ ∘L D.cutF)).prod
      (.snd ℝ F₂ F₃ ∘L D.cutF ∘L .snd ℝ F₁ F₂₃), fun x => ?_, fun y => ?_⟩,
    ⟨fun _ => rfl, h, fun _ => rfl, fun _ => rfl, hF, fun y₁ y₂ y₃ => (hG y₁ (y₂, y₃)).symm⟩, ?_⟩
  · change A.glue (B.glue ((B.cut (A.cut x).1).1, (D.cut (D.glue ((B.cut (A.cut x).1).2,
      (A.cut x).2))).1), (D.cut (D.glue ((B.cut (A.cut x).1).2, (A.cut x).2))).2) = x
    rw [h, Prod.mk.eta, B.glue_cut, Prod.mk.eta, A.glue_cut]
  · change A.glueF (B.glueF ((B.cutF (A.cutF y).1).1, (D.cutF (D.glueF ((B.cutF (A.cutF y).1).2,
      (A.cutF y).2))).1), (D.cutF (D.glueF ((B.cutF (A.cutF y).1).2, (A.cutF y).2))).2) = y
    rw [hF, Prod.mk.eta, B.glueF_cutF, Prod.mk.eta, A.glueF_cutF]
  · exact ⟨norm_cut_le hA.norm_cut hB.norm_cut hD.norm_glue hc,
      norm_cut_le hA.norm_cutF hB.norm_cutF hD.norm_glueF hc,
      norm_glue_le hA.norm_glue hB.norm_glue hD.norm_cut hc,
      norm_glue_le hA.norm_glueF hB.norm_glueF hD.norm_cutF hc⟩

section

variable {G G' : E →L[ℝ] F} {G₁₂ : E₁₂ →L[ℝ] F₁₂} {W W' : E₂₃ →L[ℝ] F₂₃} {S₁ : E₁ →L[ℝ] F₁}
  {S₂ : E₂ →L[ℝ] F₂} {S₃ : E₃ →L[ℝ] F₃}

/-- **An operator which splits in one way** also splits in the other way. -/
theorem IsRecut.isSplit (h : IsRecut A B C D) (hA : A.IsBoundedBy c) (hB : B.IsBoundedBy c)
    (hC : C.IsBoundedBy c) (hD : D.IsBoundedBy c) (hc : 1 ≤ c) (hε : 0 ≤ ε)
    (hG : A.IsSplit G (G₁₂.prodMap S₃) ε) (hG₁₂ : B.IsSplit G₁₂ (S₁.prodMap S₂) ε)
    (hW : D.IsSplit W (S₂.prodMap S₃) ε) : C.IsSplit G (S₁.prodMap W) (3 * c ^ 2 * ε) := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hle {k l : ℝ} (hkl : k ≤ c * l) : ε * k ≤ c * (ε * l) :=
    (mul_le_mul_of_nonneg_left hkl hε).trans_eq (mul_left_comm _ _ _)
  have hDF {y y' : F₂₃} {k : ℝ} (hy : ‖D.cutF y - D.cutF y'‖ ≤ k) : ‖y - y'‖ ≤ c * k := by
    rw [← D.glueF_cutF (y - y'), map_sub]
    exact (hD.norm_glueF _).trans (mul_le_mul_of_nonneg_left hy hc0)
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
    have h7 := hDF ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h5 h6))
    refine norm_prod_le_iff.2 ⟨?_, h7.trans (le_of_eq (by ring))⟩
    change ‖S₁ (C.cut u).1 - (C.cutF (G u)).1‖ ≤ _
    rw [h.cut_fst, h.cutF_fst]
    exact ((norm_fst_le _).trans h4).trans (by linarith)
  · obtain ⟨v₁, v₂⟩ := v
    have he0 := mul_nonneg hε (norm_nonneg (v₁, v₂))
    have h1 : ‖D.cut v₂‖ ≤ c * ‖(v₁, v₂)‖ :=
      (hD.norm_cut v₂).trans (mul_le_mul_of_nonneg_left (norm_snd_le (v₁, v₂)) hc0)
    have h2 : ‖(v₁, (D.cut v₂).1)‖ ≤ c * ‖(v₁, v₂)‖ := norm_prod_le_iff.2
      ⟨(norm_fst_le (v₁, v₂)).trans (le_mul_of_one_le_left (norm_nonneg _) hc),
        (norm_fst_le _).trans h1⟩
    have h3 : ‖(B.glue (v₁, (D.cut v₂).1), (D.cut v₂).2)‖ ≤ c * (c * ‖(v₁, v₂)‖) :=
      norm_prod_le_iff.2 ⟨(hB.norm_glue _).trans (mul_le_mul_of_nonneg_left h2 hc0),
        ((norm_snd_le _).trans h1).trans (le_mul_of_one_le_left (by positivity) hc)⟩
    have h4 := (hG.comm_glue (B.glue (v₁, (D.cut v₂).1), (D.cut v₂).2)).trans (hle h3)
    have h5 : ‖A.glueF (G₁₂ (B.glue (v₁, (D.cut v₂).1)), S₃ (D.cut v₂).2) -
        A.glueF (B.glueF (S₁ v₁, S₂ (D.cut v₂).1), S₃ (D.cut v₂).2)‖ ≤
          c * (c * (ε * ‖(v₁, v₂)‖)) := by
      rw [← map_sub, Prod.mk_sub_mk, sub_self]
      exact (hA.norm_glueF _).trans (mul_le_mul_of_nonneg_left (norm_prod_le_iff.2
        ⟨(hG₁₂.comm_glue (v₁, (D.cut v₂).1)).trans (hle h2), norm_zero.trans_le (by positivity)⟩)
          hc0)
    have h6 : ‖C.glueF (S₁ v₁, D.glueF (S₂ (D.cut v₂).1, S₃ (D.cut v₂).2)) -
        C.glueF (S₁ v₁, W v₂)‖ ≤ c * (c * (ε * ‖(v₁, v₂)‖)) := by
      rw [← map_sub, Prod.mk_sub_mk, sub_self]
      refine (hC.norm_glueF _).trans (mul_le_mul_of_nonneg_left (norm_prod_le_iff.2
        ⟨norm_zero.trans_le (by positivity), ?_⟩) hc0)
      have h7 : ‖(S₂ (D.cut v₂).1, S₃ (D.cut v₂).2) - D.cutF (W v₂)‖ ≤ ε * ‖(v₁, v₂)‖ :=
        (hW.comm_cut v₂).trans (mul_le_mul_of_nonneg_left (norm_snd_le (v₁, v₂)) hε)
      have h8 := (hD.norm_glueF _).trans (mul_le_mul_of_nonneg_left h7 hc0)
      rwa [map_sub, D.glueF_cutF] at h8
    rw [h.glueF_glueF] at h5
    rw [h.glue_eq]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h4
      ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h5 h6))).trans_eq (by ring))

/-- **Two operators with the same first piece** have the relative sign of the operators on the rest,
if these agree near the cut. -/
private theorem relSign_eq_snd [CompleteSpace E] [CompleteSpace F] [CompleteSpace E₁]
    [CompleteSpace E₂₃] (hC : C.IsBoundedBy c) (hc : 1 ≤ c) (hε : 0 ≤ ε)
    (hsmall : 10 ^ 6 * c ^ 12 * ε ≤ 1) (hG : C.IsSplit G (S₁.prodMap W) ε)
    (hG' : C.IsSplit G' (S₁.prodMap W') ε) (h₁ : IsInvertibleBy S₁ c) (hW : IsInvertibleBy W c)
    (hW' : IsInvertibleBy W' c) (hmix : ∀ v, ‖(W' - W) (C.mixing v)‖ ≤ ε * ‖v‖)
    (hGG' : G' - G ∈ approximable E F) (hWW' : W' - W ∈ approximable E₂₃ F₂₃) :
    relSign G G' = relSign W W' := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have h5 : S₁ - S₁ ∈ approximable E₁ F₁ := by
    rw [sub_self]
    exact zero_mem _
  have h6 : ∀ v, (S₁.prodMap W' - S₁.prodMap W) v = (0, (W' - W) v.2) := fun v =>
    Prod.ext (sub_self _) rfl
  have h7 := (h₁.prodMap hW hc0).mono (show c ≤ 2 * c by linarith)
  have h8 := (h₁.prodMap hW' hc0).mono (show c ≤ 2 * c by linarith)
  rw [← one_mul (relSign W W'), ← relSign_self S₁, ← relSign_prodMap h₁.isInvertible
    h₁.isInvertible h5 hW.isInvertible hW'.isInvertible hWW']
  refine Pieces.relSign_eq (c := 2 * c) hG hG' (hC.mono (by linarith)) h7.isInvertible
    h8.isInvertible (by linarith) h7.norm_inverse_le h8.norm_inverse_le hGG'
    (prodMap_mem_approximable h5 hWW') (fun v => ?_) (fun v => ?_) hε ?_
  · rw [h6]
    refine norm_prod_le_iff.2 ⟨norm_zero.trans_le (by positivity), (norm_sub_le _ _).trans
      ((add_le_add (hW'.norm_apply_le _) (hW.norm_apply_le _)).trans ?_)⟩
    nlinarith [norm_snd_le v, norm_nonneg v.2]
  · rw [h6, h6, Prod.mk_sub_mk, sub_self, ← map_sub]
    exact norm_prod_le_iff.2 ⟨norm_zero.trans_le (by positivity), hmix v⟩
  · rw [mul_pow]
    nlinarith [pow_nonneg hc0 12]

end

/-- Further numbers are dealt out to the three pieces in two ways. -/
private theorem IsRecut.dealt {U U₁₂ U₂₃ U₁ U₂ U₃ W W₁₂ W₂₃ W₁ W₂ W₃ : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup U₁₂] [NormedSpace ℝ U₁₂]
    [NormedAddCommGroup U₂₃] [NormedSpace ℝ U₂₃] [NormedAddCommGroup U₁] [NormedSpace ℝ U₁]
    [NormedAddCommGroup U₂] [NormedSpace ℝ U₂] [NormedAddCommGroup U₃] [NormedSpace ℝ U₃]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W₁₂] [NormedSpace ℝ W₁₂]
    [NormedAddCommGroup W₂₃] [NormedSpace ℝ W₂₃] [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedAddCommGroup W₃] [NormedSpace ℝ W₃]
    {a : (U₁₂ × U₃) ≃L[ℝ] U} {b : (U₁ × U₂) ≃L[ℝ] U₁₂} {c : (U₁ × U₂₃) ≃L[ℝ] U}
    {d : (U₂ × U₃) ≃L[ℝ] U₂₃} {a' : (W₁₂ × W₃) ≃L[ℝ] W} {b' : (W₁ × W₂) ≃L[ℝ] W₁₂}
    {c' : (W₁ × W₂₃) ≃L[ℝ] W} {d' : (W₂ × W₃) ≃L[ℝ] W₂₃} (h : IsRecut A B C D)
    (hu : ∀ x₁ x₂ x₃, a (b (x₁, x₂), x₃) = c (x₁, d (x₂, x₃)))
    (hw : ∀ x₁ x₂ x₃, a' (b' (x₁, x₂), x₃) = c' (x₁, d' (x₂, x₃))) :
    IsRecut (A.dealt a a') (B.dealt b b') (C.dealt c c') (D.dealt d d') := by
  have hu' (y : U) : c.symm y = ((b.symm (a.symm y).1).1, d ((b.symm (a.symm y).1).2,
      (a.symm y).2)) := by
    rw [c.symm_apply_eq, ← hu, Prod.mk.eta, b.apply_symm_apply, Prod.mk.eta, a.apply_symm_apply]
  have hw' (y : W) : c'.symm y = ((b'.symm (a'.symm y).1).1, d' ((b'.symm (a'.symm y).1).2,
      (a'.symm y).2)) := by
    rw [c'.symm_apply_eq, ← hw, Prod.mk.eta, b'.apply_symm_apply, Prod.mk.eta,
      a'.apply_symm_apply]
  have hu'' (y : U) : d.symm (c.symm y).2 = ((b.symm (a.symm y).1).2, (a.symm y).2) := by
    rw [hu', d.symm_apply_apply]
  have hw'' (y : W) : d'.symm (c'.symm y).2 = ((b'.symm (a'.symm y).1).2, (a'.symm y).2) := by
    rw [hw', d'.symm_apply_apply]
  exact {
    cut_fst x := Prod.ext (h.cut_fst x.1) (congrArg Prod.fst (hu' x.2))
    cut_snd x := Prod.ext
      (Prod.ext (congrArg Prod.fst (h.cut_snd x.1) :) (congrArg Prod.fst (hu'' x.2) :))
      (Prod.ext (congrArg Prod.snd (h.cut_snd x.1) :) (congrArg Prod.snd (hu'' x.2) :))
    glue_eq x := Prod.ext (h.glue_eq (x.1.1, x.2.1)) (by
      change c (x.1.2, x.2.2) = a (b (x.1.2, (d.symm x.2.2).1), (d.symm x.2.2).2)
      rw [hu, Prod.mk.eta, d.apply_symm_apply])
    cutF_fst y := Prod.ext (h.cutF_fst y.1) (congrArg Prod.fst (hw' y.2) :)
    cutF_snd y := Prod.ext
      (Prod.ext (congrArg Prod.fst (h.cutF_snd y.1) :) (congrArg Prod.fst (hw'' y.2) :))
      (Prod.ext (congrArg Prod.snd (h.cutF_snd y.1) :) (congrArg Prod.snd (hw'' y.2) :))
    glueF_glueF y₁ y₂ y₃ := Prod.ext (h.glueF_glueF y₁.1 y₂.1 y₃.1) (hw y₁.2 y₂.2 y₃.2) }

variable {p₁ q₁ p₂ q₂ p₃ q₃ : ℕ} {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
  {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)} {S₃ : E₃ × (Fin p₃ → ℝ) →L[ℝ] F₃ × (Fin q₃ → ℝ)}
  {T₁₂ : E₁₂ →L[ℝ] F₁₂} {T : E →L[ℝ] F} {T₂₃ : E₂₃ →L[ℝ] F₂₃}

/-- The operators `S₁`, `S₂` and `S₃` on the pieces, with further unknowns and equations, are glued
up to `ε`: the first two to `T₁₂`, the last two to `T₂₃`, and all of them to `T`. -/
structure AreGlued (A : Pieces E F (E₁₂ × E₃) (F₁₂ × F₃)) (B : Pieces E₁₂ F₁₂ (E₁ × E₂) (F₁ × F₂))
    (D : Pieces E₂₃ F₂₃ (E₂ × E₃) (F₂ × F₃)) (S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ))
    (S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ))
    (S₃ : E₃ × (Fin p₃ → ℝ) →L[ℝ] F₃ × (Fin q₃ → ℝ)) (T₁₂ : E₁₂ →L[ℝ] F₁₂) (T : E →L[ℝ] F)
    (T₂₃ : E₂₃ →L[ℝ] F₂₃) (ε : ℝ) : Prop where
  first : B.IsSplit T₁₂ ((corner S₁).prodMap (corner S₂)) ε
  all : A.IsSplit T (T₁₂.prodMap (corner S₃)) ε
  last : D.IsSplit T₂₃ ((corner S₂).prodMap (corner S₃)) ε
  isFar_first : B.IsFar (together S₁ S₂) ε
  isFar : A.IsFar (together (B.glued T₁₂ (together S₁ S₂)) S₃) ε
  isFar_last : D.IsFar (together S₂ S₃) ε

private theorem deal_together (x : (E₁ × E₂) × (Fin (p₁ + p₂) → ℝ)) :
    deal F₁ F₂ (append q₁ q₂) (together S₁ S₂ x) =
      S₁.prodMap S₂ (deal E₁ E₂ (append p₁ p₂) x) := by
  obtain ⟨x, z⟩ := x
  obtain ⟨⟨a, b⟩, rfl⟩ := (append p₁ p₂).surjective z
  rw [together_apply, deal_apply, deal_apply]
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  rfl

private theorem deal_padded_together (x : (E₁ × E₂) × Tail) :
    deal F₁ F₂ (Tail.cons q₁) (padded (E := E₁ × E₂) (F := F₁ × F₂) (p := p₁ + p₂) (q := q₁ + q₂)
      (together S₁ S₂) x) = S₁.prodMap (padded S₂) (deal E₁ E₂ (Tail.cons p₁) x) := by
  rw [padded_together]
  exact (deal F₁ F₂ (Tail.cons q₁)).apply_symm_apply _

/-- The glued operator also splits into the first piece and the rest. -/
private theorem AreGlued.isSplit (hS : AreGlued A B D S₁ S₂ S₃ T₁₂ T T₂₃ ε) (h : IsRecut A B C D)
    (hA : A.IsBoundedBy c) (hB : B.IsBoundedBy c) (hC : C.IsBoundedBy c) (hD : D.IsBoundedBy c)
    (hc : 1 ≤ c) (hε : 0 ≤ ε) : (C.dealt (Tail.cons p₁) (Tail.cons q₁)).IsSplit
      (padded (A.glued T (together (B.glued T₁₂ (together S₁ S₂)) S₃)))
        (S₁.prodMap (padded (D.glued T₂₃ (together S₂ S₃)))) (6 * c ^ 2 * ε) := by
  have h1 := h.dealt (a := Tail.cons (p₁ + p₂)) (b := append p₁ p₂) (c := Tail.cons p₁)
    (d := Tail.cons p₂) (a' := Tail.cons (q₁ + q₂)) (b' := append q₁ q₂) (c' := Tail.cons q₁)
    (d' := Tail.cons q₂) Tail.cons_append Tail.cons_append
  have h2 := h1.isSplit (c := c) (ε := ε + ε) (G₁₂ := B.glued T₁₂ (together S₁ S₂)) (S₁ := S₁)
    (S₂ := S₂) (S₃ := padded S₃) (W := padded (D.glued T₂₃ (together S₂ S₃)))
    (G := padded (A.glued T (together (B.glued T₁₂ (together S₁ S₂)) S₃)))
    (hA.dealt hc (Tail.norm_cons _) (Tail.norm_cons _))
    (hB.dealt hc (norm_append _ _) (norm_append _ _))
    (hC.dealt hc (Tail.norm_cons _) (Tail.norm_cons _))
    (hD.dealt hc (Tail.norm_cons _) (Tail.norm_cons _)) hc (by positivity) ?_ ?_ ?_
  · convert h2 using 1
    ring
  · rw [padded_glued]
    exact IsSplit.dealt (by rw [corner_padded, corner_together, corner_glued]; exact hS.all)
      (hS.isFar.padded hε) deal_padded_together hε hε (Tail.norm_cons _) (Tail.norm_cons _)
  · exact IsSplit.dealt (by rw [corner_together]; exact hS.first) hS.isFar_first deal_together hε hε
      (norm_append _ _) (norm_append _ _)
  · rw [padded_glued]
    exact IsSplit.dealt (by rw [corner_padded, corner_together]; exact hS.last)
      (hS.isFar_last.padded hε) deal_padded_together hε hε (Tail.norm_cons _) (Tail.norm_cons _)

private theorem snd_together (v : E₁ × E₂) :
    (together S₁ S₂ (v, 0)).2 = append q₁ q₂ ((S₁ (v.1, 0)).2, (S₂ (v.2, 0)).2) := by
  have h := together_apply (S₁ := S₁) (S₂ := S₂) v 0 0
  rw [Prod.mk_zero_zero, map_zero] at h
  rw [h]

private theorem norm_sub_le_of_together {v w : E₁ × E₂} {k : ℝ}
    (h : ‖(together S₁ S₂ (v, 0)).2 - (together S₁ S₂ (w, 0)).2‖ ≤ k) :
    ‖(S₁ (v.1, 0)).2 - (S₁ (w.1, 0)).2‖ ≤ k ∧ ‖(S₂ (v.2, 0)).2 - (S₂ (w.2, 0)).2‖ ≤ k := by
  rw [snd_together, snd_together, ← map_sub, norm_append] at h
  exact ⟨(norm_fst_le _).trans h, (norm_snd_le _).trans h⟩

private theorem snd_sub (a b : E₁) : (S₁ (a - b, 0)).2 = (S₁ (a, 0)).2 - (S₁ (b, 0)).2 := by
  rw [← Prod.snd_sub, ← map_sub, Prod.mk_sub_mk, sub_zero]

/-- The further equations of the operator on the rest do not see the place of the cut. -/
private theorem AreGlued.norm_snd_mixing_le (hS : AreGlued A B D S₁ S₂ S₃ T₁₂ T T₂₃ ε)
    (h : IsRecut A B C D) (hB : B.IsBoundedBy c) (hD : D.IsBoundedBy c) (hc : 1 ≤ c) (hε : 0 ≤ ε)
    (v : E₁ × E₂₃) :
    ‖(D.glued T₂₃ (together S₂ S₃) (C.mixing v, 0)).2‖ ≤ 2 * c ^ 2 * ε * ‖v‖ := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  set d := D.cut v.2 with hd
  set x := (B.glue (v.1, d.1), d.2) with hx
  set y := A.cut (A.glue x) with hy
  have h1 : ‖d‖ ≤ c * ‖v‖ :=
    (hD.norm_cut v.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le v) hc0)
  have h2 : ‖(v.1, d.1)‖ ≤ c * ‖v‖ := norm_prod_le_iff.2
    ⟨(norm_fst_le v).trans (le_mul_of_one_le_left (norm_nonneg _) hc), (norm_fst_le _).trans h1⟩
  have h3 : ‖x‖ ≤ c * (c * ‖v‖) := norm_prod_le_iff.2
    ⟨(hB.norm_glue _).trans (mul_le_mul_of_nonneg_left h2 hc0),
      ((norm_snd_le _).trans h1).trans (le_mul_of_one_le_left (by positivity) hc)⟩
  have h4 := norm_sub_le_of_together (hS.isFar.norm_cut_le x)
  have h5 := (norm_sub_le_of_together h4.1).2
  have h6 := (norm_sub_le_of_together (hS.isFar_first.norm_cut_le (v.1, d.1))).2
  have h7 : D.cut (C.mixing v) = ((B.cut y.1).2 - d.1, y.2 - d.2) := by
    rw [h.cut_mixing, h.glue_eq]
    rfl
  change ‖(together S₂ S₃ (D.cut (C.mixing v), 0)).2‖ ≤ _
  rw [snd_together, norm_append, h7, snd_sub, snd_sub]
  have h9 := mul_le_mul_of_nonneg_left h3 hε
  have h10 := mul_le_mul_of_nonneg_left h2 hε
  have h11 : ε * (c * ‖v‖) ≤ ε * (c * (c * ‖v‖)) := mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (by positivity) hc) hε
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h5 h6).trans (by linarith))
  · have h12 : 0 ≤ ε * (c * (c * ‖v‖)) := by positivity
    exact h4.2.trans (by linarith)

private theorem AreGlued.isInvertible [CompleteSpace E] [CompleteSpace F] [CompleteSpace E₁₂]
    [CompleteSpace F₁₂] (hS : AreGlued A B D S₁ S₂ S₃ T₁₂ T T₂₃ ε) (hA : A.IsBoundedBy c)
    (hB : B.IsBoundedBy c) (hc : 1 ≤ c) (hε : 0 ≤ ε) (hsmall : 16 * c ^ 6 * ε ≤ 1)
    (h₁ : IsInvertibleBy S₁ c) (h₂ : IsInvertibleBy S₂ c) (h₃ : IsInvertibleBy S₃ c) :
    (A.glued T (together (B.glued T₁₂ (together S₁ S₂)) S₃)).IsInvertible := by
  have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (show 2 ≤ 6 by norm_num)) hε
  have h5 : c ≤ 2 * c ^ 3 := by nlinarith [pow_le_pow_right₀ hc (show 1 ≤ 3 by norm_num)]
  have h6 := hS.first.isInvertibleBy_together hS.isFar_first hB h₁ h₂ hc hε
    (by nlinarith [mul_nonneg (pow_nonneg (zero_le_one.trans hc) 6) hε])
  exact (IsSplit.isInvertibleBy_together (by rw [corner_glued]; exact hS.all) hS.isFar
    (hA.mono h5) h6 (h₃.mono h5) (hc.trans h5) hε
    ((le_of_eq (by ring)).trans hsmall)).isInvertible

variable {p₂' q₂' p₃' q₃' : ℕ} {S₂' : E₂ × (Fin p₂' → ℝ) →L[ℝ] F₂ × (Fin q₂' → ℝ)}
  {S₃' : E₃ × (Fin p₃' → ℝ) →L[ℝ] F₃ × (Fin q₃' → ℝ)} {T₁₂' : E₁₂ →L[ℝ] F₁₂} {T' : E →L[ℝ] F}
  {T₂₃' : E₂₃ →L[ℝ] F₂₃}

/-- Operators on the rest agree near the cut, with their further equations. -/
private theorem norm_padded_sub_mixing_le {p q p' q' : ℕ} {k : ℝ}
    {X : E₂₃ × (Fin p → ℝ) →L[ℝ] F₂₃ × (Fin q → ℝ)}
    {X' : E₂₃ × (Fin p' → ℝ) →L[ℝ] F₂₃ × (Fin q' → ℝ)} (hk : 0 ≤ k)
    (hX : ∀ v, ‖(X (C.mixing v, 0)).2‖ ≤ k * ‖v‖) (hX' : ∀ v, ‖(X' (C.mixing v, 0)).2‖ ≤ k * ‖v‖)
    (h : ∀ v, ‖corner X' (C.mixing v) - corner X (C.mixing v)‖ ≤ k * ‖v‖)
    (v : (E₁ × (Fin p₁ → ℝ)) × E₂₃ × Tail) :
    ‖(padded X' - padded X) ((C.dealt (Tail.cons p₁) (Tail.cons q₁)).mixing v)‖ ≤
      2 * k * ‖v‖ := by
  have h1 : (C.dealt (Tail.cons p₁) (Tail.cons q₁)).mixing v = (C.mixing (v.1.1, v.2.1), 0) := by
    refine Prod.ext rfl ?_
    change ((Tail.cons p₁).symm (Tail.cons p₁ (v.1.2, v.2.2))).2 - v.2.2 = 0
    rw [ContinuousLinearEquiv.symm_apply_apply, sub_self]
  have h2 : ‖(v.1.1, v.2.1)‖ ≤ ‖v‖ := norm_prod_le_iff.2
    ⟨(norm_fst_le v.1).trans (norm_fst_le v), (norm_fst_le v.2).trans (norm_snd_le v)⟩
  have h3 := mul_le_mul_of_nonneg_left h2 hk
  have h4 := mul_nonneg hk (norm_nonneg v)
  have h5 {n : ℕ} (x : Fin n → ℝ) : ‖Tail.cons n (x, 0)‖ = ‖x‖ := by
    rw [Tail.norm_cons, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
  rw [h1, sub_apply, padded_apply, padded_apply]
  dsimp only
  rw [map_zero, map_zero]
  refine norm_prod_le_iff.2 ⟨((h _).trans h3).trans (by linarith), (norm_sub_le _ _).trans ?_⟩
  change ‖Tail.cons q' ((X' (C.mixing (v.1.1, v.2.1), 0)).2, 0)‖ +
    ‖Tail.cons q ((X (C.mixing (v.1.1, v.2.1), 0)).2, 0)‖ ≤ _
  rw [h5, h5]
  exact (add_le_add ((hX' _).trans h3) ((hX _).trans h3)).trans_eq (by ring)

/-- Operators on the rest agree near the cut if their pieces do. -/
private theorem norm_sub_mixing_le {U U' : E₂ × E₃ →L[ℝ] F₂ × F₃} (hC : C.IsBoundedBy c)
    (hD : D.IsBoundedBy c) (hc : 1 ≤ c) (hε : 0 ≤ ε) (hU : D.IsSplit T₂₃ U ε)
    (hU' : D.IsSplit T₂₃' U' ε) (v : E₁ × E₂₃)
    (h : ‖U' (D.cut (C.mixing v)) - U (D.cut (C.mixing v))‖ ≤ ε * ‖v‖) :
    ‖T₂₃' (C.mixing v) - T₂₃ (C.mixing v)‖ ≤ 5 * c ^ 3 * ε * ‖v‖ := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have h1 : ‖C.mixing v‖ ≤ 2 * c ^ 2 * ‖v‖ := by
    have h2 := (norm_snd_le _).trans ((hC.norm_cut _).trans
      (mul_le_mul_of_nonneg_left (hC.norm_glue v) hc0))
    have h3 := (norm_sub_le _ _).trans (add_le_add h2 (norm_snd_le v))
    exact h3.trans (by nlinarith [norm_nonneg v, one_le_pow₀ hc (n := 2)])
  have h2 := (hU.comm_cut _).trans (mul_le_mul_of_nonneg_left h1 hε)
  have h3 := (hU'.comm_cut _).trans (mul_le_mul_of_nonneg_left h1 hε)
  rw [norm_sub_rev] at h3
  have h4 := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h3
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h h2)))
  rw [← map_sub] at h4
  rw [← D.glueF_cutF (T₂₃' (C.mixing v) - T₂₃ (C.mixing v))]
  refine ((hD.norm_glueF _).trans (mul_le_mul_of_nonneg_left h4 hc0)).trans ?_
  have h5 := mul_le_mul_of_nonneg_left (one_le_pow₀ hc (n := 2))
    (mul_nonneg hc0 (mul_nonneg hε (norm_nonneg v)))
  linarith

/-- **The relative sign of two operators which are glued from three pieces**, if their first pieces
are the same and the others agree near the cut: it is the relative sign on the rest. -/
theorem IsRecut.sign_glued [CompleteSpace E] [CompleteSpace F] [CompleteSpace E₁₂]
    [CompleteSpace F₁₂] [CompleteSpace E₁] [CompleteSpace E₂₃] [CompleteSpace F₂₃]
    (h : IsRecut A B C D) (hA : A.IsBoundedBy c) (hB : B.IsBoundedBy c) (hC : C.IsBoundedBy c)
    (hD : D.IsBoundedBy c) (hc : 1 ≤ c) (hε : 0 ≤ ε) (hsmall : 10 ^ 11 * c ^ 39 * ε ≤ 1)
    (hS : AreGlued A B D S₁ S₂ S₃ T₁₂ T T₂₃ ε) (hS' : AreGlued A B D S₁ S₂' S₃' T₁₂' T' T₂₃' ε)
    (h₁ : IsInvertibleBy S₁ c) (h₂ : IsInvertibleBy S₂ c) (h₃ : IsInvertibleBy S₃ c)
    (h₂' : IsInvertibleBy S₂' c) (h₃' : IsInvertibleBy S₃' c)
    (hmix : ∀ v, ‖((corner S₂').prodMap (corner S₃')) (D.cut (C.mixing v)) -
      ((corner S₂).prodMap (corner S₃)) (D.cut (C.mixing v))‖ ≤ ε * ‖v‖)
    (hT : T' - T ∈ approximable E F) (hT₂₃ : T₂₃' - T₂₃ ∈ approximable E₂₃ F₂₃) :
    sign (A.glued T (together (B.glued T₁₂ (together S₁ S₂)) S₃))
      (A.glued T' (together (B.glued T₁₂' (together S₁ S₂')) S₃')) =
        sign (D.glued T₂₃ (together S₂ S₃)) (D.glued T₂₃' (together S₂' S₃')) := by
  have h12 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (show 6 ≤ 39 by norm_num)) hε
  have h13 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (show 2 ≤ 39 by norm_num)) hε
  have h14 := mul_nonneg (pow_nonneg (zero_le_one.trans hc) 39) hε
  have h15 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (show 2 ≤ 3 by norm_num)) hε
  have h16 : c ≤ 2 * c ^ 3 := by nlinarith [pow_le_pow_right₀ hc (show 1 ≤ 3 by norm_num)]
  have h17 := mul_nonneg (pow_nonneg (zero_le_one.trans hc) 3) hε
  have hG := hS.isInvertible hA hB hc hε (by linarith) h₁ h₂ h₃
  have hG' := hS'.isInvertible hA hB hc hε (by linarith) h₁ h₂' h₃'
  have hW := hS.last.isInvertibleBy_together hS.isFar_last hD h₂ h₃ hc hε (by linarith)
  have hW' := hS'.last.isInvertibleBy_together hS'.isFar_last hD h₂' h₃' hc hε (by linarith)
  refine relSign_eq_snd (C := C.dealt (Tail.cons p₁) (Tail.cons q₁)) (c := 2 * c ^ 3)
    (ε := 10 * c ^ 3 * ε) ((hC.dealt hc (Tail.norm_cons _) (Tail.norm_cons _)).mono h16)
    (hc.trans h16) (by positivity) ?_ ((hS.isSplit h hA hB hC hD hc hε).mono (by linarith))
    ((hS'.isSplit h hA hB hC hD hc hε).mono (by linarith)) (h₁.mono h16)
    (hW.padded (hc.trans h16)) (hW'.padded (hc.trans h16)) (fun v => ?_)
    (padded_sub_padded_mem hG hG' (by rwa [corner_glued, corner_glued]))
    (padded_sub_padded_mem hW.isInvertible hW'.isInvertible (by rwa [corner_glued, corner_glued]))
  · exact (show _ = 40960000000 * (c ^ 39 * ε) by ring).trans_le (by linarith)
  · refine (norm_padded_sub_mixing_le (k := 5 * c ^ 3 * ε) (by positivity)
      (fun v => (hS.norm_snd_mixing_le h hB hD hc hε v).trans ?_)
      (fun v => (hS'.norm_snd_mixing_le h hB hD hc hε v).trans ?_) (fun v => ?_) v).trans_eq
        (by ring)
    · exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)
    · exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)
    · rw [corner_glued, corner_glued]
      exact norm_sub_mixing_le hC hD hc hε hS.last hS'.last v (hmix v)

end FurtherProofs.InstantonKnot.Pieces
