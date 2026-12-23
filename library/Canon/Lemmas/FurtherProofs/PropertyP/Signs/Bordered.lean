/-
The sign of a bordered operator.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Complex

/-!
# Signs of bordered operators

An operator from `ℝ × E` to `F × ℝ` whose part from `E` to `F` is almost complex linear has a sign
if it is invertible: adding a further real line to the source and to the target makes complex
spaces of them.

## Main definitions and results

* `FurtherProofs.PropertyP.borderSign J J' T`: the sign.
* `FurtherProofs.PropertyP.borderSign_neg`: it changes with the last row.
* `FurtherProofs.PropertyP.eventually_borderSign_eq`: it is locally constant.
* `FurtherProofs.PropertyP.borderSign_comp`: complex linear isomorphisms do not change it.
* `FurtherProofs.PropertyP.borderSign_fst`: if the last row is the coordinate of the line, it is
  the sign of the part from `E` to `F`.
-/

open Filter Topology Set

namespace FurtherProofs.PropertyP

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {J : E →L[ℝ] E} {J' : F →L[ℝ] F}

/-- The complex structure on `(ℝ × E) × ℝ` for which the first line is the real axis. -/
noncomputable def borderComplex (J : E →L[ℝ] E) : (ℝ × E) × ℝ →L[ℝ] (ℝ × E) × ℝ :=
  ((-ContinuousLinearMap.snd ℝ (ℝ × E) ℝ).prod (J ∘L .snd ℝ ℝ E ∘L .fst ℝ (ℝ × E) ℝ)).prod
    (.fst ℝ ℝ E ∘L .fst ℝ (ℝ × E) ℝ)

@[simp]
theorem borderComplex_apply (J : E →L[ℝ] E) (x : (ℝ × E) × ℝ) :
    borderComplex J x = ((-x.2, J x.1.2), x.1.1) := rfl

/-- The complex structure on `(F × ℝ) × ℝ` for which the first line is the real axis. -/
noncomputable def borderComplex' (J' : F →L[ℝ] F) : (F × ℝ) × ℝ →L[ℝ] (F × ℝ) × ℝ :=
  ((J' ∘L .fst ℝ F ℝ ∘L .fst ℝ (F × ℝ) ℝ).prod (-ContinuousLinearMap.snd ℝ (F × ℝ) ℝ)).prod
    (.snd ℝ F ℝ ∘L .fst ℝ (F × ℝ) ℝ)

@[simp]
theorem borderComplex'_apply (J' : F →L[ℝ] F) (y : (F × ℝ) × ℝ) :
    borderComplex' J' y = ((J' y.1.1, -y.2), y.1.2) := rfl

/-- The sign of an invertible operator from `ℝ × E` to `F × ℝ` whose part from `E` to `F` is almost
complex linear. -/
noncomputable def borderSign (J : E →L[ℝ] E) (J' : F →L[ℝ] F) (T : ℝ × E →L[ℝ] F × ℝ) : ℤ :=
  complexSign (borderComplex J) (borderComplex' J') (T.prodMap (.id ℝ ℝ))

/-- The part from `E` to `F` of an operator from `ℝ × E` to `F × ℝ`. -/
noncomputable def corner (T : ℝ × E →L[ℝ] F × ℝ) : E →L[ℝ] F := .fst ℝ F ℝ ∘L T ∘L .inr ℝ ℝ E

@[simp]
theorem corner_apply (T : ℝ × E →L[ℝ] F × ℝ) (x : E) : corner T x = (T (0, x)).1 := rfl

theorem borderComplex_comp_self (hJ : J ∘L J = -.id ℝ E) :
    borderComplex J ∘L borderComplex J = -.id ℝ ((ℝ × E) × ℝ) := by
  have hJJ : ∀ x, J (J x) = -x := DFunLike.congr_fun hJ
  ext x <;> simp [hJJ]

theorem borderComplex'_comp_self (hJ' : J' ∘L J' = -.id ℝ F) :
    borderComplex' J' ∘L borderComplex' J' = -.id ℝ ((F × ℝ) × ℝ) := by
  have hJJ : ∀ x, J' (J' x) = -x := DFunLike.congr_fun hJ'
  ext x <;> simp [hJJ]

/-- The operator with a further line is almost complex linear if the corner is. -/
theorem isAlmostComplex_prodMap_id {T : ℝ × E →L[ℝ] F × ℝ} (h : IsAlmostComplex J J' (corner T)) :
    IsAlmostComplex (borderComplex J) (borderComplex' J') (T.prodMap (.id ℝ ℝ)) := by
  refine mem_approximable_prod (mem_approximable_prod (mem_approximable_coprod
    (mem_approximable_coprod ?_ ?_) ?_) ?_) ?_
  · exact mem_approximable_of_finiteDimensional _ (.inl inferInstance)
  · have h1 : corner T ∘L J - J' ∘L corner T ∈ approximable E F := h
    convert h1 using 1
    ext x
    simp
  · exact mem_approximable_of_finiteDimensional _ (.inl inferInstance)
  · exact mem_approximable_of_finiteDimensional _ (.inr inferInstance)
  · exact mem_approximable_of_finiteDimensional _ (.inr inferInstance)

section

variable [CompleteSpace E] (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F)
  {T : ℝ × E →L[ℝ] F × ℝ}
include hJ hJ'

theorem borderSign_eq_one_or (hT : T.IsInvertible) (h : IsAlmostComplex J J' (corner T)) :
    borderSign J J' T = 1 ∨ borderSign J J' T = -1 :=
  complexSign_eq_one_or (borderComplex_comp_self hJ) (borderComplex'_comp_self hJ')
    (hT.prodMap ⟨.refl ℝ ℝ, rfl⟩) (isAlmostComplex_prodMap_id h)

/-- The sign is locally constant. -/
theorem eventually_borderSign_eq (hT : T.IsInvertible) (h : IsAlmostComplex J J' (corner T)) :
    ∀ᶠ S in 𝓝 T, IsAlmostComplex J J' (corner S) → borderSign J J' S = borderSign J J' T := by
  have h1 : Continuous fun S : ℝ × E →L[ℝ] F × ℝ => S.prodMap (.id ℝ ℝ) :=
    continuous_id.prod_mapL ℝ continuous_const
  filter_upwards [(h1.tendsto T).eventually (eventually_complexSign_eq (borderComplex_comp_self hJ)
    (borderComplex'_comp_self hJ') (hT.prodMap ⟨.refl ℝ ℝ, rfl⟩) (isAlmostComplex_prodMap_id h))]
    with S hS hS' using hS (isAlmostComplex_prodMap_id hS')

/-- The sign changes with the last row. -/
theorem borderSign_neg {Q : ℝ × E →L[ℝ] F} {l : ℝ × E →L[ℝ] ℝ} (hT : (Q.prod l).IsInvertible)
    (h : IsAlmostComplex J J' (corner (Q.prod l))) :
    borderSign J J' (Q.prod (-l)) = -borderSign J J' (Q.prod l) := by
  set S : (ℝ × E) × ℝ →L[ℝ] (F × ℝ) × ℝ := (Q.prod l).prodMap (.id ℝ ℝ)
  set φ : (F × ℝ) × ℝ →L[ℝ] ℝ := .snd ℝ F ℝ ∘L .fst ℝ (F × ℝ) ℝ
  set R : (F × ℝ) × ℝ →L[ℝ] (F × ℝ) × ℝ := .id ℝ _ + φ.smulRight ((0, -2), 0) with hR
  have hRx : ∀ y, R y = ((y.1.1, -y.1.2), y.2) := fun y => by
    ext <;> simp [hR, φ]
    ring
  have hRR : R ∘L R = .id ℝ _ := by
    ext <;> simp [hRx]
  have hRinv : R.IsInvertible := .of_inverse hRR hRR
  have hS : S.IsInvertible := hT.prodMap ⟨.refl ℝ ℝ, rfl⟩
  have hRS : (Q.prod (-l)).prodMap (.id ℝ ℝ) = R ∘L S := by
    ext <;> simp [hRx, S]
  have h1 : R - .id ℝ _ ∈ approximable ((F × ℝ) × ℝ) ((F × ℝ) × ℝ) := by
    rw [hR, add_sub_cancel_left]
    exact finiteRank_le_approximable (smulRight_mem_finiteRank φ _)
  have hid : (.id ℝ ((F × ℝ) × ℝ) : (F × ℝ) × ℝ →L[ℝ] _).IsInvertible := ⟨.refl ℝ _, rfl⟩
  have h2 : relSign S (R ∘L S) = -1 := by
    have := relSign_comp_right hid hRinv h1 hS
    rw [ContinuousLinearMap.id_comp] at this
    rw [this, hR, relSign_add_smulRight hid hRinv]
    simp [φ]
  have h3 : R ∘L S - S ∈ approximable _ _ := mem_approximable_comp h1 S
  rw [borderSign, borderSign, hRS, ← complexSign_mul_relSign (borderComplex_comp_self hJ)
    (borderComplex'_comp_self hJ') hS (hRinv.comp hS) (isAlmostComplex_prodMap_id h) h3, h2,
    mul_neg_one]

/-- If the last row is the coordinate of the line, the sign is the one of the corner. -/
theorem borderSign_fst {Q : ℝ × E →L[ℝ] F} (hT : (Q.prod (.fst ℝ ℝ E)).IsInvertible)
    (h : IsAlmostComplex J J' (Q ∘L .inr ℝ ℝ E)) :
    borderSign J J' (Q.prod (.fst ℝ ℝ E)) = complexSign J J' (Q ∘L .inr ℝ ℝ E) := by
  set D := Q ∘L .inr ℝ ℝ E
  set T := Q.prod (.fst ℝ ℝ E)
  have hD : D.IsInvertible := by
    have h1 : ∀ y, Q (T.inverse (y, 0)) = y ∧ (T.inverse (y, 0)).1 = 0 := fun y =>
      Prod.mk.inj (hT.self_apply_inverse (y, 0))
    refine .of_inverse (g := .snd ℝ ℝ E ∘L T.inverse ∘L .inl ℝ F ℝ) ?_ ?_
    · ext y
      have h2 : (0, (T.inverse (y, 0)).2) = T.inverse (y, 0) := Prod.ext (h1 y).2.symm rfl
      simp [D, h2, (h1 y).1]
    · ext x
      have h2 : (D x, 0) = T (0, x) := rfl
      simp [h2, hT]
  obtain ⟨P, hP, hPD⟩ := h.exists_isComplexIso hJ hJ' hD
  set σ : ℝ × F →L[ℝ] F × ℝ := ↑(ContinuousLinearEquiv.prodComm ℝ ℝ F)
  have hσ : σ.IsInvertible := ⟨_, rfl⟩
  have hid : (.id ℝ ℝ : ℝ →L[ℝ] ℝ).IsInvertible := ⟨.refl ℝ ℝ, rfl⟩
  set A := σ ∘L (.prodMap (.id ℝ ℝ) P)
  set B := σ ∘L (.prodMap (.id ℝ ℝ) D)
  have hA : A.IsInvertible := hσ.comp (hid.prodMap hP.isInvertible)
  have hB : B.IsInvertible := hσ.comp (hid.prodMap hD)
  have hAC : IsComplexIso (borderComplex J) (borderComplex' J') (A.prodMap (.id ℝ ℝ)) := by
    have h1 : ∀ x, P (J x) = J' (P x) := DFunLike.congr_fun hP.comm
    exact ⟨hA.prodMap hid, by ext <;> simp [A, σ, h1]⟩
  have hAB : B - A ∈ approximable (ℝ × E) (F × ℝ) := by
    have h1 : B - A = σ ∘L .prodMap 0 (D - P) := by
      ext <;> simp [A, B, σ]
    rw [h1]
    exact comp_mem_approximable _ (prodMap_mem_approximable (zero_mem _) hPD)
  have hBT : T = B + (ContinuousLinearMap.fst ℝ ℝ E).smulRight (Q (1, 0), 0) := by
    ext <;> simp [B, T, D, σ, Prod.mk_zero_zero]
  have hBT' : T - B ∈ approximable (ℝ × E) (F × ℝ) := by
    rw [hBT, add_sub_cancel_left]
    exact finiteRank_le_approximable (smulRight_mem_finiteRank _ _)
  have h1 : relSign A B = relSign P D := by
    rw [relSign_comp_left hσ, relSign_prodMap hid hid (by simp) hP.isInvertible hD hPD,
      relSign_self, one_mul]
  have h2 : relSign B T = 1 := by
    have h3 : B.inverse (Q (1, 0), 0) = (0, D.inverse (Q (1, 0))) := by
      rw [hB.inverse_apply_eq]
      simp [B, σ, hD]
    rw [hBT, relSign_add_smulRight hB (hBT ▸ hT), h3]
    simp
  have h4 : T - A ∈ approximable (ℝ × E) (F × ℝ) := by simpa using add_mem hBT' hAB
  rw [borderSign, complexSign_eq_relSign (borderComplex_comp_self hJ) hAC (hT.prodMap hid) (by
    have h5 : T.prodMap (.id ℝ ℝ) - A.prodMap (.id ℝ ℝ) = (T - A).prodMap (0 : ℝ →L[ℝ] ℝ) := by
      ext <;> simp
    rw [h5]
    exact prodMap_mem_approximable h4 (zero_mem _)), relSign_prodMap hA hT h4 hid hid (by simp),
    relSign_self, mul_one, ← relSign_mul_relSign hA hB hT hAB hBT', h1, h2, mul_one,
    complexSign_eq_relSign hJ hP hD hPD]

/-- Complex linear isomorphisms of `F` and of `E` do not change the sign. -/
theorem borderSign_comp {E₂ F₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {J₂ : E₂ →L[ℝ] E₂} {J₂' : F₂ →L[ℝ] F₂}
    {B : F →L[ℝ] F₂} (hB : IsComplexIso J' J₂' B) {C : E₂ →L[ℝ] E} (hC : IsComplexIso J₂ J C)
    (hT : T.IsInvertible) (h : IsAlmostComplex J J' (corner T)) :
    borderSign J₂ J₂' (B.prodMap (.id ℝ ℝ) ∘L T ∘L .prodMap (.id ℝ ℝ) C) = borderSign J J' T := by
  have hid : (.id ℝ ℝ : ℝ →L[ℝ] ℝ).IsInvertible := ⟨.refl ℝ ℝ, rfl⟩
  have h1 : ∀ x, B (J' x) = J₂' (B x) := DFunLike.congr_fun hB.comm
  have h2 : ∀ x, C (J₂ x) = J (C x) := DFunLike.congr_fun hC.comm
  have hB' : IsComplexIso (borderComplex' J') (borderComplex' J₂')
      ((B.prodMap (.id ℝ ℝ)).prodMap (.id ℝ ℝ)) :=
    ⟨(hB.isInvertible.prodMap hid).prodMap hid, by ext <;> simp [h1]⟩
  have hC' : IsComplexIso (borderComplex J₂) (borderComplex J)
      ((ContinuousLinearMap.prodMap (.id ℝ ℝ) C).prodMap (.id ℝ ℝ)) :=
    ⟨(hid.prodMap hC.isInvertible).prodMap hid, by ext <;> simp [h2]⟩
  rw [borderSign, borderSign, ← complexSign_comp (borderComplex_comp_self hJ)
    (borderComplex'_comp_self hJ') hB' hC' (hT.prodMap hid) (isAlmostComplex_prodMap_id h)]
  rfl

end

end FurtherProofs.PropertyP
