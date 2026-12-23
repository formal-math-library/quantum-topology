/-
The complex sign of operators side by side.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexPairs

/-!
# Complex signs of operators side by side

Operators with further unknowns and equations may be complex linear up to limits of operators of
finite rank.  The complex sign of two such operators side by side is the product of their signs; it
does not matter that the further unknowns of the first one are put before those of the second one,
since their number only changes by even numbers.

## Main result

* `FurtherProofs.InstantonKnot.complexSign_padded_together`: the product of the signs.
-/

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

theorem pairI_comp_pairI {n : ℕ} (hn : Even n) : pairI n ∘L pairI n = -.id ℝ (Fin n → ℝ) := by
  refine ContinuousLinearMap.ext fun a => ?_
  have h := DFunLike.congr_fun Tail.I_comp_I (Tail.cons n (a, 0))
  change Tail.I (Tail.I _) = -Tail.cons n (a, 0) at h
  rw [Tail.I_cons hn, Tail.I_cons hn, ← map_neg] at h
  exact congrArg Prod.fst ((Tail.cons n).injective h)

variable {E F E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] {J₁ : E₁ →L[ℝ] E₁} {J₁' : F₁ →L[ℝ] F₁} {J₂ : E₂ →L[ℝ] E₂}
  {J₂' : F₂ →L[ℝ] F₂} {p q p₁ q₁ p₂ q₂ : ℕ} {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
  {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}

/-- One more unknown, which is zero. -/
private theorem exists_padded_eq (hS : S.IsInvertible) :
    ∃ S' : E × (Fin (p + 1) → ℝ) →L[ℝ] F × (Fin (q + 1) → ℝ), S'.IsInvertible ∧
      padded S' = padded S ∧ corner S' = corner S := by
  let A : (E × (Fin (p + 1) → ℝ)) ≃L[ℝ] (E × (Fin p → ℝ)) × (Fin 1 → ℝ) :=
    ((ContinuousLinearEquiv.refl ℝ E).prodCongr (append p 1).symm).trans
      (ContinuousLinearEquiv.prodAssoc ℝ E (Fin p → ℝ) (Fin 1 → ℝ)).symm
  let B : ((F × (Fin q → ℝ)) × (Fin 1 → ℝ)) ≃L[ℝ] F × (Fin (q + 1) → ℝ) :=
    (ContinuousLinearEquiv.prodAssoc ℝ F (Fin q → ℝ) (Fin 1 → ℝ)).trans
      ((ContinuousLinearEquiv.refl ℝ F).prodCongr (append q 1))
  set S' : E × (Fin (p + 1) → ℝ) →L[ℝ] F × (Fin (q + 1) → ℝ) :=
    (B : _ →L[ℝ] _) ∘L S.prodMap (.id ℝ (Fin 1 → ℝ)) ∘L (A : _ →L[ℝ] _)
  have h1 (x : E) (a : Fin p → ℝ) (b : Fin 1 → ℝ) :
      S' (x, append p 1 (a, b)) = ((S (x, a)).1, append q 1 ((S (x, a)).2, b)) := by
    change B (S.prodMap (.id ℝ (Fin 1 → ℝ)) ((x, ((append p 1).symm (append p 1 (a, b))).1),
      ((append p 1).symm (append p 1 (a, b))).2)) = _
    rw [(append p 1).symm_apply_apply]
    rfl
  refine ⟨S', .comp ⟨B, rfl⟩ ((hS.prodMap (isInvertible_id _)).comp ⟨A, rfl⟩), ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun ⟨x, z⟩ => ?_
    obtain ⟨⟨a, z⟩, rfl⟩ := (Tail.cons p).surjective z
    obtain ⟨⟨b, y⟩, rfl⟩ := (Tail.cons 1).surjective z
    rw [padded_cons, ← Tail.cons_append, ← Tail.cons_append, padded_cons, h1]
  · refine ContinuousLinearMap.ext fun x => ?_
    have h2 := h1 x 0 0
    rw [show append p 1 (0, 0) = 0 from map_zero (append p 1)] at h2
    exact congrArg Prod.fst h2

/-- The second factor together with the sequence after its first `n` numbers. -/
private def regroup (n : ℕ) (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ((X × Y) × Tail) ≃L[ℝ] (X × (Fin n → ℝ)) × Y × Tail :=
  ((ContinuousLinearEquiv.refl ℝ (X × Y)).prodCongr (Tail.cons n).symm).trans
    (ContinuousLinearEquiv.prodProdProdComm ℝ X Y (Fin n → ℝ) Tail)

private theorem regroup_cons (n : ℕ) {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (x : X × Y) (a : Fin n → ℝ) (t : Tail) :
    regroup n X Y (x, Tail.cons n (a, t)) = ((x.1, a), x.2, t) := by
  change ((x.1, ((Tail.cons n).symm (Tail.cons n (a, t))).1), x.2,
    ((Tail.cons n).symm (Tail.cons n (a, t))).2) = _
  rw [(Tail.cons n).symm_apply_apply]

private theorem isComplexIso_regroup {n : ℕ} (hn : Even n) (J₁ : E₁ →L[ℝ] E₁) (J₂ : E₂ →L[ℝ] E₂) :
    IsComplexIso ((J₁.prodMap J₂).prodMap Tail.I) ((J₁.prodMap (pairI n)).prodMap
      (J₂.prodMap Tail.I)) (regroup n E₁ E₂ : _ →L[ℝ] _) := by
  refine ⟨⟨_, rfl⟩, ContinuousLinearMap.ext fun ⟨x, z⟩ => ?_⟩
  obtain ⟨⟨a, t⟩, rfl⟩ := (Tail.cons n).surjective z
  change regroup n E₁ E₂ ((J₁ x.1, J₂ x.2), Tail.I (Tail.cons n (a, t))) =
    (J₁.prodMap (pairI n)).prodMap (J₂.prodMap Tail.I) (regroup n E₁ E₂ (x, Tail.cons n (a, t)))
  rw [Tail.I_cons hn, regroup_cons, regroup_cons]
  rfl

/-- The last two factors change places. -/
private def exchangeLast (X Y Z : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] :
    ((X × Y) × Z) ≃L[ℝ] (X × Z) × Y :=
  (ContinuousLinearEquiv.prodAssoc ℝ X Y Z).trans
    (((ContinuousLinearEquiv.refl ℝ X).prodCongr (ContinuousLinearEquiv.prodComm ℝ Y Z)).trans
      (ContinuousLinearEquiv.prodAssoc ℝ X Z Y).symm)

private theorem isComplexIso_exchangeLast (J₁ : E₁ →L[ℝ] E₁) (J₂ : E₂ →L[ℝ] E₂) :
    IsComplexIso ((J₁.prodMap J₂).prodMap Tail.I) ((J₁.prodMap Tail.I).prodMap J₂)
      (exchangeLast E₁ E₂ Tail : _ →L[ℝ] _) := ⟨⟨_, rfl⟩, rfl⟩

variable [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂]

private theorem complexSign_together_of_even (hJ₁ : J₁ ∘L J₁ = -.id ℝ E₁)
    (hJ₁' : J₁' ∘L J₁' = -.id ℝ F₁) (hJ₂ : J₂ ∘L J₂ = -.id ℝ E₂) (hJ₂' : J₂' ∘L J₂' = -.id ℝ F₂)
    (h₁ : S₁.IsInvertible) (h₂ : S₂.IsInvertible) (hc₁ : IsAlmostComplex J₁ J₁' (corner S₁))
    (hc₂ : IsAlmostComplex J₂ J₂' (corner S₂)) (hp : Even p₁) :
    complexSign ((J₁.prodMap J₂).prodMap Tail.I) ((J₁'.prodMap J₂').prodMap Tail.I)
      (padded (E := E₁ × E₂) (F := F₁ × F₂) (together S₁ S₂)) =
        complexSign (J₁.prodMap Tail.I) (J₁'.prodMap Tail.I) (padded S₁) *
          complexSign (J₂.prodMap Tail.I) (J₂'.prodMap Tail.I) (padded S₂) := by
  have i₁ := isInvertible_padded h₁
  have i₂ := isInvertible_padded h₂
  have a₁ := isAlmostComplex_padded hJ₁ hJ₁' h₁ hc₁
  have a₂ := isAlmostComplex_padded hJ₂ hJ₂' h₂ hc₂
  have k₁ := prodMap_comp_self hJ₁ Tail.I_comp_I
  have k₁' := prodMap_comp_self hJ₁' Tail.I_comp_I
  have k₂ := prodMap_comp_self hJ₂ Tail.I_comp_I
  have k₂' := prodMap_comp_self hJ₂' Tail.I_comp_I
  have kp := prodMap_comp_self hJ₁ (pairI_comp_pairI hp)
  have m := prodMap_comp_self (prodMap_comp_self hJ₁ hJ₂) Tail.I_comp_I
  have m' := prodMap_comp_self (prodMap_comp_self hJ₁ hJ₂') Tail.I_comp_I
  have m'' := prodMap_comp_self (prodMap_comp_self hJ₁' hJ₂') Tail.I_comp_I
  let A : (E₁ × E₂) × Tail →L[ℝ] (E₁ × F₂) × Tail := ((regroup p₁ E₁ F₂).symm : _ →L[ℝ] _) ∘L
    (ContinuousLinearMap.id ℝ (E₁ × (Fin p₁ → ℝ))).prodMap (padded S₂) ∘L
      (regroup p₁ E₁ E₂ : _ →L[ℝ] _)
  let B : (E₁ × F₂) × Tail →L[ℝ] (F₁ × F₂) × Tail := ((exchangeLast F₁ F₂ Tail).symm : _ →L[ℝ] _) ∘L
    (padded S₁).prodMap (ContinuousLinearMap.id ℝ F₂) ∘L (exchangeLast E₁ F₂ Tail : _ →L[ℝ] _)
  have e : padded (E := E₁ × E₂) (F := F₁ × F₂) (together S₁ S₂) = B ∘L A := by
    refine ContinuousLinearMap.ext fun ⟨x, z⟩ => ?_
    obtain ⟨⟨a, z⟩, rfl⟩ := (Tail.cons p₁).surjective z
    obtain ⟨⟨b, y⟩, rfl⟩ := (Tail.cons p₂).surjective z
    have e₁ : A (x, Tail.cons p₁ (a, Tail.cons p₂ (b, y))) = ((x.1, (S₂ (x.2, b)).1),
        Tail.cons p₁ (a, Tail.cons q₂ ((S₂ (x.2, b)).2, y))) := by
      refine (regroup p₁ E₁ F₂).injective (((regroup p₁ E₁ F₂).apply_symm_apply _).trans ?_)
      rw [regroup_cons]
      refine (congrArg ((ContinuousLinearMap.id ℝ (E₁ × (Fin p₁ → ℝ))).prodMap (padded S₂))
        (regroup_cons p₁ x a (Tail.cons p₂ (b, y)))).trans ?_
      exact congrArg (Prod.mk (x.1, a)) (padded_cons S₂ x.2 b y)
    rw [padded_together_apply, ContinuousLinearMap.comp_apply, e₁]
    exact congrArg (fun z : F₁ × Tail => ((z.1, (S₂ (x.2, b)).1), z.2))
      (padded_cons S₁ x.1 a _).symm
  have d₁ := (isComplexIso_regroup hp J₁ J₂').inverse
  have d₂ := (isComplexIso_exchangeLast J₁' J₂').inverse
  rw [ContinuousLinearMap.inverse_equiv] at d₁ d₂
  have id₁ := isComplexIso_id (J₁.prodMap (pairI p₁))
  have id₂ := isComplexIso_id J₂'
  have aA := id₁.isAlmostComplex.prodMap a₂
  have aB := a₁.prodMap id₂.isAlmostComplex
  have jA := id₁.isInvertible.prodMap i₂
  have jB := i₁.prodMap id₂.isInvertible
  rw [e, complexSign_comp_eq_mul m m' m'' (.comp ⟨_, rfl⟩ (jA.comp ⟨_, rfl⟩))
    ((aA.comp_right (isComplexIso_regroup hp J₁ J₂).comm).comp_left d₁.comm)
    (.comp ⟨_, rfl⟩ (jB.comp ⟨_, rfl⟩))
    ((aB.comp_right (isComplexIso_exchangeLast J₁ J₂').comm).comp_left d₂.comm),
    complexSign_comp (prodMap_comp_self k₁ hJ₂') (prodMap_comp_self k₁' hJ₂') d₂
      (isComplexIso_exchangeLast J₁ J₂') jB aB,
    complexSign_comp (prodMap_comp_self kp k₂) (prodMap_comp_self kp k₂') d₁
      (isComplexIso_regroup hp J₁ J₂) jA aA,
    complexSign_prodMap k₁ k₁' hJ₂' hJ₂' i₁ a₁ id₂.isInvertible id₂.isAlmostComplex,
    complexSign_prodMap kp kp k₂ k₂' id₁.isInvertible id₁.isAlmostComplex i₂ a₂,
    complexSign_of_isComplexIso hJ₂' id₂, complexSign_of_isComplexIso kp id₁, mul_one, one_mul]

/-- **The complex sign of two operators side by side** is the product of their signs. -/
theorem complexSign_padded_together (hJ₁ : J₁ ∘L J₁ = -.id ℝ E₁) (hJ₁' : J₁' ∘L J₁' = -.id ℝ F₁)
    (hJ₂ : J₂ ∘L J₂ = -.id ℝ E₂) (hJ₂' : J₂' ∘L J₂' = -.id ℝ F₂) (h₁ : S₁.IsInvertible)
    (h₂ : S₂.IsInvertible) (hc₁ : IsAlmostComplex J₁ J₁' (corner S₁))
    (hc₂ : IsAlmostComplex J₂ J₂' (corner S₂)) :
    complexSign ((J₁.prodMap J₂).prodMap Tail.I) ((J₁'.prodMap J₂').prodMap Tail.I)
      (padded (E := E₁ × E₂) (F := F₁ × F₂) (together S₁ S₂)) =
        complexSign (J₁.prodMap Tail.I) (J₁'.prodMap Tail.I) (padded S₁) *
          complexSign (J₂.prodMap Tail.I) (J₂'.prodMap Tail.I) (padded S₂) := by
  rcases Nat.even_or_odd p₁ with hp | hp
  · exact complexSign_together_of_even hJ₁ hJ₁' hJ₂ hJ₂' h₁ h₂ hc₁ hc₂ hp
  obtain ⟨S, hS, hp', hc⟩ := exists_padded_eq h₁
  have h := complexSign_together_of_even hJ₁ hJ₁' hJ₂ hJ₂' hS h₂ (hc ▸ hc₁) hc₂ hp.add_one
  rw [hp'] at h
  rw [← h]
  have hpq := even_add_of_isAlmostComplex hJ₂ hJ₂' h₂ hc₂
  have hs := sign_together hS h₁ h₂ h₂ (by rw [hc, sub_self]; exact zero_mem _)
    (by rw [sub_self]; exact zero_mem _)
  rw [sign_self, mul_one, sign, sign, hp', relSign_self, mul_one,
    (hpq.mul_left _).neg_one_pow] at hs
  have hC := (congrArg (IsAlmostComplex (J₁.prodMap J₂) (J₁'.prodMap J₂')) (corner_together
    (S₁ := S) (S₂ := S₂))).mpr ((hc ▸ hc₁ : IsAlmostComplex J₁ J₁' (corner S)).prodMap hc₂)
  rw [← complexSign_mul_relSign (prodMap_comp_self (prodMap_comp_self hJ₁ hJ₂) Tail.I_comp_I)
    (prodMap_comp_self (prodMap_comp_self hJ₁' hJ₂') Tail.I_comp_I)
    (isInvertible_padded (E := E₁ × E₂) (F := F₁ × F₂) (isInvertible_together hS h₂))
    (isInvertible_padded (E := E₁ × E₂) (F := F₁ × F₂) (isInvertible_together h₁ h₂))
    (isAlmostComplex_padded (E := E₁ × E₂) (F := F₁ × F₂) (prodMap_comp_self hJ₁ hJ₂)
      (prodMap_comp_self hJ₁' hJ₂') (isInvertible_together hS h₂) hC)
    (padded_sub_padded_mem (E := E₁ × E₂) (F := F₁ × F₂) (isInvertible_together hS h₂)
      (isInvertible_together h₁ h₂) (by
        rw [corner_together, corner_together, hc, sub_self]
        exact zero_mem _)), hs, mul_one]

end FurtherProofs.InstantonKnot
