/-
Operators which are complex linear in pairs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexOrientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Together
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Turn
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexPairs.Core

/-!
# Operators which are complex linear in pairs

An operator over a manifold with ends may be complex linear on the ends only.  Two such operators,
side by side, are complex linear everywhere, up to limits of operators of finite rank: off the ends
the complex structure exchanges the two summands.  So the family of these operators has an
orientation, although their limits at the ends differ.

Symmetries which respect the complex structures change it by a common sign.  So squares of such
symmetries preserve it.

## Main definitions

* `FurtherProofs.InstantonKnot.pairSign J J' S₁ S₂`: the complex sign of two operators side by
  side.
* `FurtherProofs.InstantonKnot.pairOrientation`: the orientation.

## Main results

* `FurtherProofs.InstantonKnot.exists_pairSign_eq_mul`: another first operator.
* `FurtherProofs.InstantonKnot.pairSign_carried_carried`: squares of symmetries.
-/

noncomputable section

namespace FurtherProofs.PropertyP

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {J : E →L[ℝ] E} {J' : F →L[ℝ] F} {J'' : G →L[ℝ] G} {S : E →L[ℝ] F}
  {T : F →L[ℝ] G}

omit [CompleteSpace E] [CompleteSpace F] in
/-- The first one of two maps may be taken away if it is invertible. -/
theorem IsAlmostComplex.of_comp (h : IsAlmostComplex J J' S) (hS : S.IsInvertible)
    (h' : IsAlmostComplex J J'' (T ∘L S)) : IsAlmostComplex J' J'' T := by
  have h1 := mem_approximable_comp (sub_mem h' (comp_mem_approximable T h)) S.inverse
  rw [IsAlmostComplex]
  convert h1 using 1
  ext x
  simp [hS.self_apply_inverse]

end FurtherProofs.PropertyP

namespace FurtherProofs.InstantonKnot

open PropertyP

section Pair

variable {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] {J : E₁ × E₂ →L[ℝ] E₁ × E₂} {J' : F₁ × F₂ →L[ℝ] F₁ × F₂} {p q p' q' : ℕ}
  {S T : E₁ × (Fin p → ℝ) →L[ℝ] F₁ × (Fin q → ℝ)}
  {S' : E₂ × (Fin p' → ℝ) →L[ℝ] F₂ × (Fin q' → ℝ)}

variable (J J' S S') in
/-- The complex sign of two operators side by side. -/
def pairSign : ℤ :=
  complexSign (J.prodMap Tail.I) (J'.prodMap Tail.I)
    (padded (E := E₁ × E₂) (F := F₁ × F₂) (together S S'))

private theorem padded_together_comp (hS : S.IsInvertible) :
    padded (E := E₁ × E₂) (F := F₁ × F₂) (together T S') =
      padded (E := F₁ × F₂) (F := F₁ × F₂) (together (T ∘L S.inverse)
        (ContinuousLinearMap.id ℝ (F₂ × (Fin 0 → ℝ)))) ∘L
          padded (E := E₁ × E₂) (F := F₁ × F₂) (together S S') := by
  refine ContinuousLinearMap.ext fun ⟨x, y⟩ => ?_
  obtain ⟨⟨a, y⟩, rfl⟩ := (Tail.cons p).surjective y
  obtain ⟨⟨b, y⟩, rfl⟩ := (Tail.cons p').surjective y
  have h0 (c : Fin 0 → ℝ) (z : Tail) : Tail.cons 0 (c, z) = z := by
    ext k
    rw [Tail.cons_apply, dif_neg (Nat.not_lt_zero k)]
    rfl
  have h1 := padded_together_apply (S := T ∘L S.inverse)
    (S' := ContinuousLinearMap.id ℝ (F₂ × (Fin 0 → ℝ))) ((S (x.1, a)).1, (S' (x.2, b)).1)
    (S (x.1, a)).2 0 (Tail.cons q' ((S' (x.2, b)).2, y))
  rw [h0] at h1
  rw [ContinuousLinearMap.comp_apply, padded_together_apply, padded_together_apply, h1, h0]
  simp [hS.inverse_apply_self]

variable [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂]

private theorem isAlmostComplex_padded_together (hJ : J ∘L J = -.id ℝ (E₁ × E₂))
    (hJ' : J' ∘L J' = -.id ℝ (F₁ × F₂)) (hS : S.IsInvertible) (hS' : S'.IsInvertible)
    (h : IsAlmostComplex J J' ((corner S).prodMap (corner S'))) :
    IsAlmostComplex (J.prodMap Tail.I) (J'.prodMap Tail.I)
      (padded (E := E₁ × E₂) (F := F₁ × F₂) (together S S')) :=
  isAlmostComplex_padded (E := E₁ × E₂) (F := F₁ × F₂) hJ hJ' (isInvertible_together hS hS')
    ((congrArg (IsAlmostComplex J J') corner_together).mpr h)

theorem pairSign_eq_one_or (hJ : J ∘L J = -.id ℝ (E₁ × E₂)) (hJ' : J' ∘L J' = -.id ℝ (F₁ × F₂))
    (hS : S.IsInvertible) (hS' : S'.IsInvertible)
    (h : IsAlmostComplex J J' ((corner S).prodMap (corner S'))) :
    pairSign J J' S S' = 1 ∨ pairSign J J' S S' = -1 :=
  complexSign_eq_one_or (prodMap_comp_self hJ Tail.I_comp_I) (prodMap_comp_self hJ' Tail.I_comp_I)
    (isInvertible_padded (E := E₁ × E₂) (F := F₁ × F₂) (isInvertible_together hS hS'))
    (isAlmostComplex_padded_together hJ hJ' hS hS' h)

/-- **Another first operator** changes all signs in the same way. -/
theorem exists_pairSign_eq_mul (hJ : J ∘L J = -.id ℝ (E₁ × E₂))
    (hJ' : J' ∘L J' = -.id ℝ (F₁ × F₂)) (hS : S.IsInvertible) (hT : T.IsInvertible) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ {p' q' : ℕ} {S' : E₂ × (Fin p' → ℝ) →L[ℝ] F₂ × (Fin q' → ℝ)},
      S'.IsInvertible → IsAlmostComplex J J' ((corner S).prodMap (corner S')) →
        IsAlmostComplex J J' ((corner T).prodMap (corner S')) →
          pairSign J J' T S' = c * pairSign J J' S S' := by
  have hI := prodMap_comp_self hJ Tail.I_comp_I
  have hI' := prodMap_comp_self hJ' Tail.I_comp_I
  set W := padded (E := F₁ × F₂) (F := F₁ × F₂) (together (T ∘L S.inverse)
    (ContinuousLinearMap.id ℝ (F₂ × (Fin 0 → ℝ))))
  have hW : W.IsInvertible := isInvertible_padded (E := F₁ × F₂) (F := F₁ × F₂)
    (isInvertible_together (hT.comp hS.inverse) ⟨.refl ℝ _, rfl⟩)
  by_cases h : IsAlmostComplex (J'.prodMap Tail.I) (J'.prodMap Tail.I) W
  · refine ⟨_, complexSign_eq_one_or hI' hI' hW h, fun {p' q' S'} hS' h1 _ => ?_⟩
    rw [pairSign, padded_together_comp hS, complexSign_comp_eq_mul hI hI' hI'
      (isInvertible_padded (E := E₁ × E₂) (F := F₁ × F₂) (isInvertible_together hS hS'))
      (isAlmostComplex_padded_together hJ hJ' hS hS' h1) hW h, pairSign]
  · refine ⟨1, .inl rfl, fun {p' q' S'} hS' h1 h2 => (h ?_).elim⟩
    have h3 := isAlmostComplex_padded_together hJ hJ' hT hS' h2
    rw [padded_together_comp hS] at h3
    exact (isAlmostComplex_padded_together hJ hJ' hS hS' h1).of_comp
      (isInvertible_padded (E := E₁ × E₂) (F := F₁ × F₂) (isInvertible_together hS hS')) h3

omit [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂] in
/-- The direct sum depends continuously on the second operator. -/
private theorem continuous_together :
    Continuous fun R : E₂ × (Fin p' → ℝ) →L[ℝ] F₂ × (Fin q' → ℝ) => together S R := by
  unfold together beside
  exact continuous_const.clm_comp ((continuous_const.clm_comp
    ((continuous_const.prod_mapL ℝ continuous_id).clm_comp continuous_const)).clm_comp
      continuous_const)

/-- **The orientation** of a family of operators which are complex linear beside a given one. -/
def pairOrientation {Z : Type*} [TopologicalSpace Z] {D : Z → E₂ →L[ℝ] F₂}
    (hJ : J ∘L J = -.id ℝ (E₁ × E₂)) (hJ' : J' ∘L J' = -.id ℝ (F₁ × F₂)) (hS : S.IsInvertible)
    (h : ∀ z, IsAlmostComplex J J' ((corner S).prodMap (D z))) : Orientation D where
  sign _ _ _ R := pairSign J J' S R
  sign_eq_one_or hc hR := pairSign_eq_one_or hJ hJ' hS hR (hc ▸ h _)
  sign_eq_mul_relSign {z p' q' p'' q'' R R'} hc hc' hR hR' := by
    have h1 := (complexOrientation hJ hJ' h).sign_eq_mul_relSign (z := z)
      (corner_together.trans (congrArg _ hc)) (corner_together.trans (congrArg _ hc'))
      (isInvertible_together hS hR) (isInvertible_together hS hR')
    refine h1.trans (congrArg (pairSign J J' S R * ·) ?_)
    refine sign_together_left hS hR hR' ?_
    rw [hc, hc', sub_self]
    exact zero_mem _
  eventually_sign_eq {z p' q' R} hc hR := by
    have h1 := (complexOrientation hJ hJ' h).eventually_sign_eq (z := z)
      (corner_together.trans (congrArg _ hc)) (isInvertible_together hS hR)
    have h2 : Continuous fun x : Z × (E₂ × (Fin p' → ℝ) →L[ℝ] F₂ × (Fin q' → ℝ)) =>
        (x.1, together S x.2) :=
      continuous_fst.prodMk (continuous_together.comp continuous_snd)
    filter_upwards [h2.continuousAt.eventually h1] with x hx hx'
    exact hx (corner_together.trans (congrArg _ hx'))

end Pair

section Symmetry

variable {E₁ F₁ E₂ F₂ G₁ H₁ G₂ H₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
  [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [CompleteSpace E₁] [CompleteSpace F₁]
  [CompleteSpace E₂] [CompleteSpace F₂] {J : E₁ × E₂ →L[ℝ] E₁ × E₂} {J' : F₁ × F₂ →L[ℝ] F₁ × F₂}
  {K : G₁ × G₂ →L[ℝ] G₁ × G₂} {K' : H₁ × H₂ →L[ℝ] H₁ × H₂} {p q p' q' : ℕ}
  {S : E₁ × (Fin p → ℝ) →L[ℝ] F₁ × (Fin q → ℝ)} {S' : E₂ × (Fin p' → ℝ) →L[ℝ] F₂ × (Fin q' → ℝ)}
  {a₁ : E₁ ≃L[ℝ] G₁} {b₁ : F₁ ≃L[ℝ] H₁} {a₂ : E₂ ≃L[ℝ] G₂} {b₂ : F₂ ≃L[ℝ] H₂}

/-- **Isomorphisms which respect the complex structures** keep the sign. -/
theorem pairSign_carried (hJ : J ∘L J = -.id ℝ (E₁ × E₂)) (hJ' : J' ∘L J' = -.id ℝ (F₁ × F₂))
    (hS : S.IsInvertible) (hS' : S'.IsInvertible)
    (h : IsAlmostComplex J J' ((corner S).prodMap (corner S')))
    (ha : ∀ x, K (a₁ x.1, a₂ x.2) = (a₁ (J x).1, a₂ (J x).2))
    (hb : ∀ y, K' (b₁ y.1, b₂ y.2) = (b₁ (J' y).1, b₂ (J' y).2)) :
    pairSign K K' (carried a₁ b₁ S) (carried a₂ b₂ S') = pairSign J J' S S' := by
  let A : (G₁ × G₂) ≃L[ℝ] E₁ × E₂ := a₁.symm.prodCongr a₂.symm
  let B : (F₁ × F₂) ≃L[ℝ] H₁ × H₂ := b₁.prodCongr b₂
  have h1 : padded (E := G₁ × G₂) (F := H₁ × H₂) (together (carried a₁ b₁ S) (carried a₂ b₂ S')) =
      (B : F₁ × F₂ →L[ℝ] H₁ × H₂).prodMap (.id ℝ Tail) ∘L
        padded (E := E₁ × E₂) (F := F₁ × F₂) (together S S') ∘L
          (A : G₁ × G₂ →L[ℝ] E₁ × E₂).prodMap (.id ℝ Tail) := by
    refine ContinuousLinearMap.ext fun ⟨x, y⟩ => ?_
    obtain ⟨⟨c, y⟩, rfl⟩ := (Tail.cons p).surjective y
    obtain ⟨⟨d, y⟩, rfl⟩ := (Tail.cons p').surjective y
    rw [padded_together_apply]
    exact congrArg ((B : F₁ × F₂ →L[ℝ] H₁ × H₂).prodMap (.id ℝ Tail))
      (padded_together_apply (S := S) (S' := S') (A x) c d y).symm
  have hA : IsComplexIso K J (A : G₁ × G₂ →L[ℝ] E₁ × E₂) := by
    refine ⟨⟨A, rfl⟩, ContinuousLinearMap.ext fun x => A.symm.injective ?_⟩
    refine (A.symm_apply_apply (K x)).trans (Eq.trans ?_ (ha (A x)))
    exact congrArg K (A.symm_apply_apply x).symm
  have hB : IsComplexIso J' K' (B : F₁ × F₂ →L[ℝ] H₁ × H₂) :=
    ⟨⟨B, rfl⟩, ContinuousLinearMap.ext fun y => (hb y).symm⟩
  rw [pairSign, h1, complexSign_comp (prodMap_comp_self hJ Tail.I_comp_I)
    (prodMap_comp_self hJ' Tail.I_comp_I) (hB.prodMap (isComplexIso_id Tail.I))
    (hA.prodMap (isComplexIso_id Tail.I)) (isInvertible_padded (E := E₁ × E₂) (F := F₁ × F₂)
      (isInvertible_together hS hS')) (isAlmostComplex_padded_together hJ hJ' hS hS' h), pairSign]

end Symmetry

section Square

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {J : E × E →L[ℝ] E × E}
  {J' : F × F →L[ℝ] F × F} {p q : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} {a : E ≃L[ℝ] E}
  {b : F ≃L[ℝ] F}

/-- **Squares of symmetries** which respect the complex structures keep the sign. -/
theorem pairSign_carried_carried (hJ : J ∘L J = -.id ℝ (E × E)) (hJ' : J' ∘L J' = -.id ℝ (F × F))
    (hS : S.IsInvertible) (ha : ∀ x, J (a x.1, a x.2) = (a (J x).1, a (J x).2))
    (hb : ∀ y, J' (b y.1, b y.2) = (b (J' y).1, b (J' y).2))
    (h : IsAlmostComplex J J' ((corner S).prodMap (corner S)))
    (h₁ : IsAlmostComplex J J' ((corner S).prodMap (corner (carried a b S))))
    (h₂ : IsAlmostComplex J J' ((corner S).prodMap (corner (carried a b (carried a b S))))) :
    pairSign J J' S (carried a b (carried a b S)) = pairSign J J' S S := by
  have hS₁ := isInvertible_carried (a := a) (b := b) hS
  have hS₂ := isInvertible_carried (a := a) (b := b) hS₁
  have hc {p' q' : ℕ} {S' : E × (Fin p' → ℝ) →L[ℝ] F × (Fin q' → ℝ)}
      (h' : IsAlmostComplex J J' ((corner S).prodMap (corner S'))) :
      IsAlmostComplex J J' ((corner (carried a b S)).prodMap (corner (carried a b S'))) := by
    let A : (E × E) ≃L[ℝ] E × E := a.symm.prodCongr a.symm
    let B : (F × F) ≃L[ℝ] F × F := b.prodCongr b
    have hA : (A : E × E →L[ℝ] E × E) ∘L J = J ∘L A := ContinuousLinearMap.ext fun x =>
      A.symm.injective <| by
        refine (A.symm_apply_apply (J x)).trans (Eq.trans ?_ (ha (A x)))
        exact congrArg J (A.symm_apply_apply x).symm
    have hB : (B : F × F →L[ℝ] F × F) ∘L J' = J' ∘L B :=
      ContinuousLinearMap.ext fun y => (hb y).symm
    have h6 := (h'.comp_right hA).comp_left hB
    rw [corner_carried, corner_carried]
    exact h6
  obtain ⟨c, hc1, h3⟩ := exists_pairSign_eq_mul hJ hJ' hS hS₁
  have h4 := h3 hS₁ h₁ (hc h)
  have h5 := h3 hS₂ h₂ (hc h₁)
  rw [pairSign_carried hJ hJ' hS hS h ha hb] at h4
  rw [pairSign_carried hJ hJ' hS hS₁ h₁ ha hb] at h5
  rw [h4, h5]
  rcases hc1 with rfl | rfl <;> simp

end Square

end FurtherProofs.InstantonKnot
