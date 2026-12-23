/-
Problems with finitely many conditions for operators which are close after isomorphisms.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Sign
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Border

/-!
# Problems with conditions for nearby operators

Let isomorphisms of the sources and of the targets carry an operator to another one up to a small
error.  If the first operator is an isomorphism together with finitely many conditions, then so is
the second one, the solutions are close, and the signs are the same.

## Main results

* `FurtherProofs.PropertyP.exists_equiv_border`: the inverse and the solutions.
* `FurtherProofs.PropertyP.complexSign_border_eq`: the signs.
-/

noncomputable section

namespace FurtherProofs.PropertyP

variable {X Y X' Y' V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y']
  [NormedSpace ℝ Y'] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] (T : X ≃L[ℝ] X') (S : Y ≃L[ℝ] Y') {D : X →L[ℝ] Y} {D' : X' →L[ℝ] Y'}

/-- Operators with the same conditions differ as the operators do. -/
private theorem norm_border_comp_sub_le (l : X →L[ℝ] V) (m : W →L[ℝ] V) {η : ℝ}
    (h : ‖D' ∘L T.toContinuousLinearMap - S.toContinuousLinearMap ∘L D‖ ≤ η) :
    ‖border D' (l ∘L T.symm.toContinuousLinearMap) m ∘L
      (T.prodCongr (.refl ℝ W)).toContinuousLinearMap -
        (S.prodCongr (.refl ℝ V)).toContinuousLinearMap ∘L border D l m‖ ≤ η := by
  have hη := (norm_nonneg _).trans h
  refine ContinuousLinearMap.opNorm_le_bound _ hη fun y => ?_
  have h1 : (border D' (l ∘L T.symm.toContinuousLinearMap) m ∘L
      (T.prodCongr (.refl ℝ W)).toContinuousLinearMap -
        (S.prodCongr (.refl ℝ V)).toContinuousLinearMap ∘L border D l m) y =
      ((D' ∘L T.toContinuousLinearMap - S.toContinuousLinearMap ∘L D) y.1, 0) := by
    refine Prod.ext rfl ?_
    show l (T.symm (T y.1)) + m y.2 - (l y.1 + m y.2) = 0
    rw [T.symm_apply_apply, sub_self]
  rw [h1, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
  exact (ContinuousLinearMap.le_of_opNorm_le _ h _).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le y) hη)

variable [CompleteSpace X] [CompleteSpace W] {l : X →L[ℝ] V} {m : W →L[ℝ] V}
  (Q : (X × W) ≃L[ℝ] Y × V) (hQ : Q.toContinuousLinearMap = border D l m) {c η : ℝ} (hc : 0 < c)
  (hT : ∀ x, ‖T x‖ ≤ 512 * ‖x‖) (hS : ∀ y, ‖S.symm y‖ ≤ 64 * ‖y‖)
  (hQc : ∀ w, ‖Q.symm w‖ ≤ c * ‖w‖)
  (h : ‖D' ∘L T.toContinuousLinearMap - S.toContinuousLinearMap ∘L D‖ ≤ η)
  (hη : 128 * c * η ≤ 1)

include hQ hc hT hS hQc h hη

/-- **Problems with conditions** for operators which are close after isomorphisms are isomorphisms
together, and their solutions are close. -/
theorem exists_equiv_border {c' δ : ℝ} (hc' : 2 ^ 16 * c ≤ c') (hδ : 2 ^ 16 * c ^ 2 * η ≤ δ) :
    (∀ x, (64 * c)⁻¹ * ‖x‖ ≤ ‖S.prodCongr (.refl ℝ V) (Q x)‖) ∧ ∃ Q' : (X' × W) ≃L[ℝ] Y' × V,
      border D' (l ∘L T.symm.toContinuousLinearMap) m = Q'.toContinuousLinearMap ∧
      (∀ w, ‖Q'.symm w‖ ≤ c' * ‖w‖) ∧ ∀ y, ‖Q'.symm (0, y) -
        (T (Q.symm (0, y)).1, (Q.symm (0, y)).2)‖ ≤ δ * ‖y‖ := by
  have h1 := norm_border_comp_sub_le T S l m h
  rw [← hQ] at h1
  set T₁ := T.prodCongr (.refl ℝ W)
  set S₁ := S.prodCongr (.refl ℝ V)
  have hT₁ : ∀ y, ‖T₁ y‖ ≤ 512 * ‖y‖ := fun y => by
    have h4 := norm_nonneg y
    exact max_le ((hT y.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le y) (by norm_num)))
      ((norm_snd_le y).trans (by linarith))
  have hS₁ : ∀ y, ‖S₁.symm y‖ ≤ 64 * ‖y‖ := fun y => by
    have h4 := norm_nonneg y
    exact max_le ((hS y.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le y) (by norm_num)))
      ((norm_snd_le y).trans (by linarith))
  have h2 : η ≤ (2 * (64 * c))⁻¹ := by
    rw [← one_div, le_div_iff₀' (by positivity)]
    linarith
  obtain ⟨h3, Q', hQ', hQ'c⟩ := exists_equiv_of_norm_comp_sub_le T₁ S₁ Q (a := 512) (b := 64)
    (by norm_num) (by norm_num) hc hT₁ hS₁ hQc (h1.trans h2)
  refine ⟨h3, Q', hQ', fun w => (hQ'c w).trans (mul_le_mul_of_nonneg_right (by linarith)
    (norm_nonneg w)), fun y => ?_⟩
  set u := Q.symm (0, y)
  have h6 : (Q'.toContinuousLinearMap ∘L T₁.toContinuousLinearMap -
      S₁.toContinuousLinearMap ∘L Q.toContinuousLinearMap) u = Q' (T₁ u) - (0, y) := by
    show Q' (T₁ u) - S₁ (Q u) = _
    rw [Q.apply_symm_apply]
    exact congrArg (Q' (T₁ u) - ·) (Prod.ext (map_zero S) rfl)
  have h7 : Q'.symm (0, y) - T₁ u = -Q'.symm (Q' (T₁ u) - (0, y)) := by
    rw [map_sub, Q'.symm_apply_apply, neg_sub]
  rw [hQ'] at h1
  have h8 := ContinuousLinearMap.le_of_opNorm_le _ h1 u
  have h9 : ‖u‖ ≤ c * ‖y‖ := (hQc _).trans_eq (by
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg y)])
  have hη0 := (norm_nonneg _).trans h
  rw [h6] at h8
  show ‖Q'.symm (0, y) - T₁ u‖ ≤ _
  rw [h7, norm_neg]
  calc _ ≤ 2 * (512 * (64 * c)) * (η * (c * ‖y‖)) := (hQ'c _).trans
        (mul_le_mul_of_nonneg_left (h8.trans (mul_le_mul_of_nonneg_left h9 hη0)) (by positivity))
    _ = 2 ^ 16 * c ^ 2 * η * ‖y‖ := by ring
    _ ≤ δ * ‖y‖ := mul_le_mul_of_nonneg_right hδ (norm_nonneg y)

variable {J : X →L[ℝ] X} {J' : Y →L[ℝ] Y} {J₁ : X' →L[ℝ] X'} {J₁' : Y' →L[ℝ] Y'}
  {K : W →L[ℝ] W} {K' : V →L[ℝ] V} [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  [CompleteSpace X']

/-- **They have the same sign.** -/
theorem complexSign_border_eq (hJ : J ∘L J = -.id ℝ X) (hJ' : J' ∘L J' = -.id ℝ Y)
    (hJ₁ : J₁ ∘L J₁ = -.id ℝ X') (hJ₁' : J₁' ∘L J₁' = -.id ℝ Y') (hK : K ∘L K = -.id ℝ W)
    (hK' : K' ∘L K' = -.id ℝ V) (hTJ : IsComplexIso J J₁ T.toContinuousLinearMap)
    (hSJ : IsComplexIso J' J₁' S.toContinuousLinearMap) (hD : IsAlmostComplex J J' D)
    (hD' : IsAlmostComplex J₁ J₁' D') : complexSign (J₁.prodMap K) (J₁'.prodMap K')
      (border D' (l ∘L T.symm.toContinuousLinearMap) m) =
        complexSign (J.prodMap K) (J'.prodMap K') (border D l m) := by
  obtain ⟨h1, Q', hQ', -, -⟩ := exists_equiv_border T S Q hQ hc hT hS hQc h hη le_rfl le_rfl
  have h2 := norm_border_comp_sub_le T S l m h
  refine complexSign_eq_of_norm_comp_sub_lt (prodMap_comp_self hJ hK) (prodMap_comp_self hJ' hK')
    (prodMap_comp_self hJ₁ hK) (prodMap_comp_self hJ₁' hK') (hTJ.prodMap (isComplexIso_id _))
    (hSJ.prodMap (isComplexIso_id _)) ⟨Q, hQ⟩ (hD.border _ _ _ _) ⟨Q', hQ'.symm⟩
    (hD'.border _ _ _ _) (c := (64 * c)⁻¹) (fun x => ?_) (lt_of_le_of_lt h2 ?_)
  · rw [← hQ]
    exact h1 x
  · have hη0 := (norm_nonneg _).trans h
    rw [← one_div, lt_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hc.le hη0]

end FurtherProofs.PropertyP
