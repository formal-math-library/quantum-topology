/-
The signs of pairs of sums of operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexTogether
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.PairStructure

/-!
# Pairs of sums

Two operators which are complex linear side by side have a sign.  If one more operator `R` is added
to both, the four factors may be put in another order: then they are the two operators side by side,
followed by `R` beside itself.  So the summand `R` changes all signs in the same way.

## Main result

* `FurtherProofs.InstantonKnot.exists_pairSign_together`: a common second summand.
-/

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

private theorem mul_self_eq_one {a b c : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) : a * b * c * (a * b * c) = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> rfl

section Exchange

variable (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] (p m n : ℕ)

/-- The inner two of four factors change places, and so do the last two blocks of numbers. -/
private def exchange : (((E₁ × E₂) × E₁ × E₂) × (Fin (p + (m + n)) → ℝ)) ≃L[ℝ]
    ((E₁ × E₁) × E₂ × E₂) × (Fin (p + (n + m)) → ℝ) :=
  (ContinuousLinearEquiv.prodProdProdComm ℝ E₁ E₂ E₁ E₂).prodCongr <|
    (append p (m + n)).symm.trans <| ((ContinuousLinearEquiv.refl ℝ _).prodCongr <|
      (append m n).symm.trans <| (ContinuousLinearEquiv.prodComm ℝ _ _).trans (append n m)).trans
        (append p (n + m))

variable {E₁ E₂ p m n}

private theorem padded_exchange (x : (E₁ × E₂) × E₁ × E₂) (a : Fin p → ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (y : Tail) : padded (E := (E₁ × E₂) × E₁ × E₂) (F := (E₁ × E₁) × E₂ × E₂)
      (exchange E₁ E₂ p m n).toContinuousLinearMap
        (x, Tail.cons p (a, Tail.cons m (b, Tail.cons n (c, y)))) =
      (((x.1.1, x.2.1), x.1.2, x.2.2), Tail.cons p (a, Tail.cons n (c, Tail.cons m (b, y)))) := by
  have h : exchange E₁ E₂ p m n (x, append p (m + n) (a, append m n (b, c))) =
      (((x.1.1, x.2.1), x.1.2, x.2.2), append p (n + m) (a, append n m (c, b))) := by
    simp [exchange]
  rw [← Tail.cons_append b, ← Tail.cons_append a, padded_cons]
  simp [h, Tail.cons_append]

end Exchange

variable {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] {A₁ s₁ : E₁ →L[ℝ] E₁} {A₁' s₁' : F₁ →L[ℝ] F₁} {A₂ s₂ : E₂ →L[ℝ] E₂}
  {A₂' s₂' : F₂ →L[ℝ] F₂} {p q r m : ℕ}

private theorem isComplexIso_comm (A₁ s₁ : E₁ →L[ℝ] E₁) (A₂ s₂ : E₂ →L[ℝ] E₂) :
    IsComplexIso (pairStructure (A₁.prodMap A₂) (s₁.prodMap s₂))
      ((pairStructure A₁ s₁).prodMap (pairStructure A₂ s₂))
        (ContinuousLinearEquiv.prodProdProdComm ℝ E₁ E₂ E₁ E₂).toContinuousLinearMap :=
  ⟨⟨_, rfl⟩, rfl⟩

private theorem pairStructure_prodMap_comp_self
    (h₁ : pairStructure A₁ s₁ ∘L pairStructure A₁ s₁ = -.id ℝ (E₁ × E₁))
    (h₂ : pairStructure A₂ s₂ ∘L pairStructure A₂ s₂ = -.id ℝ (E₂ × E₂)) :
    pairStructure (A₁.prodMap A₂) (s₁.prodMap s₂) ∘L pairStructure (A₁.prodMap A₂) (s₁.prodMap s₂) =
      -.id ℝ ((E₁ × E₂) × E₁ × E₂) :=
  ContinuousLinearMap.ext fun x =>
    congrArg (ContinuousLinearEquiv.prodProdProdComm ℝ E₁ E₂ E₁ E₂).symm
      (DFunLike.congr_fun (prodMap_comp_self h₁ h₂)
        (ContinuousLinearEquiv.prodProdProdComm ℝ E₁ E₂ E₁ E₂ x))

/-- Four operators in another order. -/
private theorem padded_exchange_comp {p' q' : ℕ} (S : E₁ × (Fin p → ℝ) →L[ℝ] F₁ × (Fin q → ℝ))
    (R : E₂ × (Fin r → ℝ) →L[ℝ] F₂ × (Fin m → ℝ))
    (S' : E₁ × (Fin p' → ℝ) →L[ℝ] F₁ × (Fin q' → ℝ)) :
    padded (E := (F₁ × F₂) × F₁ × F₂) (F := (F₁ × F₁) × F₂ × F₂)
        (exchange F₁ F₂ q m q').toContinuousLinearMap ∘L
      padded (E := (E₁ × E₂) × E₁ × E₂) (F := (F₁ × F₂) × F₁ × F₂)
        (together (E₁ := E₁ × E₂) (F₁ := F₁ × F₂) (E₂ := E₁ × E₂) (F₂ := F₁ × F₂)
          (together S R) (together S' R)) =
    padded (E := (E₁ × E₁) × E₂ × E₂) (F := (F₁ × F₁) × F₂ × F₂)
        (together (E₁ := E₁ × E₁) (F₁ := F₁ × F₁) (E₂ := E₂ × E₂) (F₂ := F₂ × F₂)
          (together S S') (together R R)) ∘L
      padded (E := (E₁ × E₂) × E₁ × E₂) (F := (E₁ × E₁) × E₂ × E₂)
        (exchange E₁ E₂ p r p').toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun ⟨x, z⟩ => ?_
  obtain ⟨⟨a, z⟩, rfl⟩ := (Tail.cons p).surjective z
  obtain ⟨⟨b, z⟩, rfl⟩ := (Tail.cons r).surjective z
  obtain ⟨⟨c, z⟩, rfl⟩ := (Tail.cons p').surjective z
  obtain ⟨⟨d, y⟩, rfl⟩ := (Tail.cons r).surjective z
  have h1 := padded_together_apply (E₁ := E₁ × E₂) (F₁ := F₁ × F₂) (E₂ := E₁ × E₂) (F₂ := F₁ × F₂)
    (S := together S R) (S' := together S' R) x (append p r (a, b)) (append p' r (c, d)) y
  have h2 := padded_together_apply (E₁ := E₁ × E₁) (F₁ := F₁ × F₁) (E₂ := E₂ × E₂) (F₂ := F₂ × F₂)
    (S := together S S') (S' := together R R) ((x.1.1, x.2.1), x.1.2, x.2.2) (append p p' (a, c))
      (append r r (b, d)) y
  simp only [Tail.cons_append, together_apply] at h1 h2
  rw [ContinuousLinearMap.comp_apply, h1, ContinuousLinearMap.comp_apply, padded_exchange,
    padded_exchange, h2]

variable [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂]

/-- **Pairs of sums.**  A common second summand changes all signs in the same way. -/
theorem exists_pairSign_together
    (h₁ : pairStructure A₁ s₁ ∘L pairStructure A₁ s₁ = -.id ℝ (E₁ × E₁))
    (h₁' : pairStructure A₁' s₁' ∘L pairStructure A₁' s₁' = -.id ℝ (F₁ × F₁))
    (h₂ : pairStructure A₂ s₂ ∘L pairStructure A₂ s₂ = -.id ℝ (E₂ × E₂))
    (h₂' : pairStructure A₂' s₂' ∘L pairStructure A₂' s₂' = -.id ℝ (F₂ × F₂))
    {S : E₁ × (Fin p → ℝ) →L[ℝ] F₁ × (Fin q → ℝ)} {R : E₂ × (Fin r → ℝ) →L[ℝ] F₂ × (Fin m → ℝ)}
    (hS : S.IsInvertible) (hR : R.IsInvertible)
    (hRR : IsAlmostComplex (pairStructure A₂ s₂) (pairStructure A₂' s₂')
      ((corner R).prodMap (corner R))) (p' q' : ℕ) :
    ∃ c : ℤ, c * c = 1 ∧ ∀ S' : E₁ × (Fin p' → ℝ) →L[ℝ] F₁ × (Fin q' → ℝ), S'.IsInvertible →
      IsAlmostComplex (pairStructure A₁ s₁) (pairStructure A₁' s₁')
        ((corner S).prodMap (corner S')) →
      pairSign (E₁ := E₁ × E₂) (F₁ := F₁ × F₂) (E₂ := E₁ × E₂) (F₂ := F₁ × F₂)
        (pairStructure (A₁.prodMap A₂) (s₁.prodMap s₂))
        (pairStructure (A₁'.prodMap A₂') (s₁'.prodMap s₂')) (together S R) (together S' R) =
          c * pairSign (pairStructure A₁ s₁) (pairStructure A₁' s₁') S S' := by
  have hJ := prodMap_comp_self h₁ h₂
  have hJ' := prodMap_comp_self h₁' h₂'
  have hK := pairStructure_prodMap_comp_self h₁ h₂
  have hK' := pairStructure_prodMap_comp_self h₁' h₂'
  have hJI' := prodMap_comp_self hJ' Tail.I_comp_I
  have hKI := prodMap_comp_self hK Tail.I_comp_I
  have hKI' := prodMap_comp_self hK' Tail.I_comp_I
  -- the signs of the two exchanges
  have ix := isInvertible_padded (E := (E₁ × E₂) × E₁ × E₂) (F := (E₁ × E₁) × E₂ × E₂)
    (S := (exchange E₁ E₂ p r p').toContinuousLinearMap) ⟨_, rfl⟩
  have ix' := isInvertible_padded (E := (F₁ × F₂) × F₁ × F₂) (F := (F₁ × F₁) × F₂ × F₂)
    (S := (exchange F₁ F₂ q m q').toContinuousLinearMap) ⟨_, rfl⟩
  have cx := isAlmostComplex_padded (E := (E₁ × E₂) × E₁ × E₂) (F := (E₁ × E₁) × E₂ × E₂) hK hJ
    (S := (exchange E₁ E₂ p r p').toContinuousLinearMap) ⟨_, rfl⟩
      (isComplexIso_comm A₁ s₁ A₂ s₂).isAlmostComplex
  have cx' := isAlmostComplex_padded (E := (F₁ × F₂) × F₁ × F₂) (F := (F₁ × F₁) × F₂ × F₂) hK' hJ'
    (S := (exchange F₁ F₂ q m q').toContinuousLinearMap) ⟨_, rfl⟩
      (isComplexIso_comm A₁' s₁' A₂' s₂').isAlmostComplex
  have hs := complexSign_eq_one_or hKI (prodMap_comp_self hJ Tail.I_comp_I) ix cx
  have hs' := complexSign_eq_one_or hKI' hJI' ix' cx'
  refine ⟨_, mul_self_eq_one hs hs' (pairSign_eq_one_or h₂ h₂' hR hR hRR), fun S' hS' h => ?_⟩
  -- the four operators in both orders
  have i₁ := isInvertible_together hS hS'
  have i₂ := isInvertible_together hR hR
  have i := isInvertible_together (E₁ := E₁ × E₁) (F₁ := F₁ × F₁) (E₂ := E₂ × E₂) (F₂ := F₂ × F₂)
    i₁ i₂
  have i' := isInvertible_together (E₁ := E₁ × E₂) (F₁ := F₁ × F₂) (E₂ := E₁ × E₂) (F₂ := F₁ × F₂)
    (isInvertible_together hS hR) (isInvertible_together hS' hR)
  have c₁ := (congrArg (IsAlmostComplex (pairStructure A₁ s₁) (pairStructure A₁' s₁'))
    (corner_together (S₁ := S) (S₂ := S'))).mpr h
  have c₂ := (congrArg (IsAlmostComplex (pairStructure A₂ s₂) (pairStructure A₂' s₂'))
    (corner_together (S₁ := R) (S₂ := R))).mpr hRR
  have c := isAlmostComplex_padded (E := (E₁ × E₁) × E₂ × E₂) (F := (F₁ × F₁) × F₂ × F₂) hJ hJ' i
    (by rw [corner_together]; exact c₁.prodMap c₂)
  have c' := isAlmostComplex_padded (E := (E₁ × E₂) × E₁ × E₂) (F := (F₁ × F₂) × F₁ × F₂) hK hK' i'
    (by
      have h' := ((h.prodMap hRR).comp_right (isComplexIso_comm A₁ s₁ A₂ s₂).comm).comp_left
        (isComplexIso_comm A₁' s₁' A₂' s₂').inverse.comm
      rw [ContinuousLinearMap.inverse_equiv] at h'
      rw [corner_together, corner_together, corner_together]
      exact h')
  have e := complexSign_comp_eq_mul hKI hKI' hJI' (isInvertible_padded (E := (E₁ × E₂) × E₁ × E₂)
    (F := (F₁ × F₂) × F₁ × F₂) i') c' ix' cx'
  rw [padded_exchange_comp, complexSign_comp_eq_mul hKI (prodMap_comp_self hJ Tail.I_comp_I) hJI' ix
    cx (isInvertible_padded (E := (E₁ × E₁) × E₂ × E₂) (F := (F₁ × F₁) × F₂ × F₂) i) c,
    complexSign_padded_together (E₁ := E₁ × E₁) (F₁ := F₁ × F₁) (E₂ := E₂ × E₂) (F₂ := F₂ × F₂) h₁
      h₁' h₂ h₂' i₁ i₂ c₁ c₂] at e
  unfold pairSign
  rcases hs' with h | h <;> rw [h] at e ⊢
  · linear_combination -e
  · linear_combination e

end FurtherProofs.InstantonKnot
