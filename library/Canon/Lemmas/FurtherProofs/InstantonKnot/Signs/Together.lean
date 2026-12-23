/-
Operators side by side, with their further unknowns and equations in order.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Beside
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Framing
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Border
import Mathlib.GroupTheory.Perm.Fin

/-!
# Operators side by side

The direct sum of two operators with further unknowns and equations has the unknowns and the
equations of the first operator, followed by those of the second one.  Its relative signs are
products, up to a sign which comes from the order.

## Main definitions

* `FurtherProofs.InstantonKnot.append m n`: two finite sequences as one.
* `FurtherProofs.InstantonKnot.together S₁ S₂`: the direct sum.
* `FurtherProofs.InstantonKnot.swapped S₁ S₂`: the direct sum with the other order of the further
  unknowns and equations.
* `FurtherProofs.InstantonKnot.deal E₁ E₂ u`: further numbers are dealt out to two factors.

## Main results

* `FurtherProofs.InstantonKnot.sign_comp_id_prodMap`: other coordinates.
* `FurtherProofs.InstantonKnot.sign_together`: relative signs.
-/

namespace FurtherProofs.InstantonKnot

open PropertyP

/-- Two finite sequences of numbers, one after the other. -/
noncomputable def append (m n : ℕ) : ((Fin m → ℝ) × (Fin n → ℝ)) ≃L[ℝ] (Fin (m + n) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { Fin.appendEquiv m n with
      map_add' := fun x y => funext fun i => i.addCases (fun i => by simp) fun i => by simp
      map_smul' := fun c x => funext fun i => i.addCases (fun i => by simp) fun i => by simp }

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {p q : ℕ}
  {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] {p₁ q₁ p₂ q₂ p₁' q₁' p₂' q₂' : ℕ}

/-- The direct sum of two operators.  The further unknowns and equations of the first one come
first. -/
noncomputable def together (S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ))
    (S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)) :
    (E₁ × E₂) × (Fin (p₁ + p₂) → ℝ) →L[ℝ] (F₁ × F₂) × (Fin (q₁ + q₂) → ℝ) :=
  ((ContinuousLinearEquiv.refl ℝ (F₁ × F₂)).prodCongr (append q₁ q₂) : _ →L[ℝ] _) ∘L
    beside S₁ S₂ ∘L
    ((ContinuousLinearEquiv.refl ℝ (E₁ × E₂)).prodCongr (append p₁ p₂).symm : _ →L[ℝ] _)

variable {S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ)}
  {S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)}

theorem together_apply (x : E₁ × E₂) (a : Fin p₁ → ℝ) (b : Fin p₂ → ℝ) :
    together S₁ S₂ (x, append p₁ p₂ (a, b)) =
      (((S₁ (x.1, a)).1, (S₂ (x.2, b)).1), append q₁ q₂ ((S₁ (x.1, a)).2, (S₂ (x.2, b)).2)) := by
  have h := congrArg (fun c => (ContinuousLinearEquiv.refl ℝ (F₁ × F₂)).prodCongr (append q₁ q₂)
    (beside S₁ S₂ (x, c))) ((append p₁ p₂).symm_apply_apply (a, b))
  exact h

theorem corner_together :
    corner (E := E₁ × E₂) (F := F₁ × F₂) (together S₁ S₂) = (corner S₁).prodMap (corner S₂) :=
  ContinuousLinearMap.ext fun x => by
    have h := together_apply (S₁ := S₁) (S₂ := S₂) x 0 0
    rw [Prod.mk_zero_zero, map_zero] at h
    exact congrArg Prod.fst h

theorem isInvertible_together (h₁ : S₁.IsInvertible) (h₂ : S₂.IsInvertible) :
    (together S₁ S₂).IsInvertible :=
  .comp ⟨_, rfl⟩ ((isInvertible_beside h₁ h₂).comp ⟨_, rfl⟩)

theorem append_apply (m n : ℕ) (x : (Fin m → ℝ) × (Fin n → ℝ)) :
    append m n x = Fin.append x.1 x.2 := rfl

theorem Tail.cons_append {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) (y : Tail) :
    cons (m + n) (append m n (a, b), y) = cons m (a, cons n (b, y)) := by
  ext k
  rw [cons_apply, cons_apply]
  dsimp only
  rw [cons_apply, append_apply]
  split_ifs with h1 h2 h3 h2 h3 <;> try omega
  · exact Fin.append_left a b ⟨k, h2⟩
  · exact (congrArg (Fin.append a b) (Fin.ext (by simp; omega))).trans
      (Fin.append_right a b ⟨k - m, h3⟩)
  · exact congrArg y (by omega)

variable (E₁ E₂) in
/-- Further numbers are dealt out to the two factors, as `u` says. -/
noncomputable def deal {U U₁ U₂ : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup U₁] [NormedSpace ℝ U₁] [NormedAddCommGroup U₂] [NormedSpace ℝ U₂]
    (u : (U₁ × U₂) ≃L[ℝ] U) : ((E₁ × E₂) × U) ≃L[ℝ] (E₁ × U₁) × (E₂ × U₂) :=
  ((ContinuousLinearEquiv.refl ℝ (E₁ × E₂)).prodCongr u.symm).trans
    (ContinuousLinearEquiv.prodProdProdComm ℝ E₁ E₂ U₁ U₂)

/-- The direct sum with a sequence of further unknowns: the first ones go to the first factor. -/
theorem padded_together :
    padded (E := E₁ × E₂) (F := F₁ × F₂) (p := p₁ + p₂) (q := q₁ + q₂) (together S₁ S₂) =
    ((deal F₁ F₂ (Tail.cons q₁)).symm : (F₁ × (Fin q₁ → ℝ)) × F₂ × Tail →L[ℝ] (F₁ × F₂) × Tail) ∘L
      S₁.prodMap (padded S₂) ∘L
        (deal E₁ E₂ (Tail.cons p₁) : (E₁ × E₂) × Tail →L[ℝ] (E₁ × (Fin p₁ → ℝ)) × E₂ × Tail) := by
  refine ContinuousLinearMap.ext fun ⟨x, y⟩ => ?_
  obtain ⟨⟨a, y⟩, rfl⟩ := (Tail.cons p₁).surjective y
  obtain ⟨⟨b, y⟩, rfl⟩ := (Tail.cons p₂).surjective y
  have h3 : deal E₁ E₂ (Tail.cons p₁) (x, Tail.cons p₁ (a, Tail.cons p₂ (b, y))) =
      ((x.1, a), (x.2, Tail.cons p₂ (b, y))) :=
    congrArg (fun c : (Fin p₁ → ℝ) × Tail => ((x.1, c.1), (x.2, c.2)))
      ((Tail.cons p₁).symm_apply_apply _)
  rw [← Tail.cons_append, padded_cons, together_apply, Tail.cons_append, Tail.cons_append]
  refine Eq.trans ?_ (congrArg (fun c => (deal F₁ F₂ (Tail.cons q₁)).symm
    (S₁.prodMap (padded S₂) c)) h3.symm)
  exact congrArg (fun c : F₂ × Tail => (deal F₁ F₂ (Tail.cons q₁)).symm (S₁ (x.1, a), c))
    (padded_cons S₂ x.2 b y).symm

section

variable {S₁' : E₁ × (Fin p₁' → ℝ) →L[ℝ] F₁ × (Fin q₁' → ℝ)}
  {S₂' : E₂ × (Fin p₂' → ℝ) →L[ℝ] F₂ × (Fin q₂' → ℝ)}

/-- Relative signs of operators beside a given one. -/
theorem sign_together_left [CompleteSpace E₂] [CompleteSpace F₂] (h₁ : S₁.IsInvertible)
    (h₂ : S₂.IsInvertible) (h₂' : S₂'.IsInvertible)
    (h : corner S₂' - corner S₂ ∈ approximable E₂ F₂) :
    sign (E := E₁ × E₂) (F := F₁ × F₂) (together S₁ S₂) (together S₁ S₂') = sign S₂ S₂' := by
  have h0 : S₁ - S₁ ∈ approximable (E₁ × (Fin p₁ → ℝ)) (F₁ × (Fin q₁ → ℝ)) := by
    rw [sub_self]
    exact zero_mem _
  have h1 := padded_sub_padded_mem h₂ h₂' h
  have h2 := isInvertible_padded h₂
  have h3 := isInvertible_padded h₂'
  rw [sign, padded_together, padded_together, relSign_comp_left ⟨_, rfl⟩,
    relSign_comp_right (h₁.prodMap h2) (h₁.prodMap h3) (prodMap_mem_approximable h0 h1) ⟨_, rfl⟩,
    relSign_prodMap h₁ h₁ h0 h2 h3 h1, relSign_self, one_mul, sign]

end

private theorem coe_finRotate_pow {N : ℕ} (m : ℕ) (i : Fin N) :
    ((finRotate N ^ m) i : ℕ) = (i + m) % N := by
  cases N with
  | zero => exact i.elim0
  | succ N =>
    induction m with
    | zero => exact (Nat.mod_eq_of_lt i.2).symm
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih]
      simp [← add_assoc, Nat.add_mod]

/-- The sign of the permutation which puts the last `m` of `n + m` numbers in front. -/
private theorem sign_finAddFlip (n m : ℕ) :
    Equiv.Perm.sign ((finAddFlip (m := n) (n := m)).trans (finCongr (add_comm m n))) =
      (-1) ^ (n * m) := by
  have h1 : (finAddFlip (m := n) (n := m)).trans (finCongr (add_comm m n)) =
      finRotate (n + m) ^ m := by
    refine Equiv.ext fun i => Fin.ext ?_
    rw [coe_finRotate_pow]
    refine i.addCases (fun i => ?_) fun i => ?_
    · simpa [add_comm] using (Nat.mod_eq_of_lt (by omega : (i : ℕ) + m < n + m)).symm
    · have h2 : n + (i : ℕ) + m = i + (n + m) := by omega
      simpa [h2] using (Nat.mod_eq_of_lt (by omega : (i : ℕ) < n + m)).symm
  rw [h1, map_pow, sign_finRotate, ← pow_mul]
  rcases m with _ | m
  · simp
  · have h2 : (n + (m + 1) - 1) * (m + 1) = n * (m + 1) + m * (m + 1) := by
      rw [Nat.add_succ_sub_one, add_mul]
    rw [h2, pow_add, (Nat.even_mul_succ_self m).neg_one_pow, mul_one]

private theorem sign_det_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) {A : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ}
    (hA : ∀ v i, A v i = v (σ i)) : (SignType.sign (LinearMap.det A) : ℤ) = Equiv.Perm.sign σ := by
  have h1 : LinearMap.toMatrix' A = (1 : Matrix (Fin n) (Fin n) ℝ).submatrix σ id := by
    ext i j
    simp [LinearMap.toMatrix'_apply, hA, Matrix.one_apply, Pi.single_apply]
  rw [← LinearMap.det_toMatrix', h1, Matrix.det_permute, Matrix.det_one, mul_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {B : V →L[ℝ] V}

private theorem prodMap_sub_id_mem :
    (ContinuousLinearMap.id ℝ E).prodMap B - .id ℝ (E × V) ∈ approximable (E × V) (E × V) := by
  have h := prodMap_mem_approximable (zero_mem (approximable E E))
    (mem_approximable_of_finiteDimensional (B - .id ℝ V) (.inl inferInstance))
  convert h using 1
  ext <;> simp

private theorem relSign_id_prodMap (hB : B.IsInvertible) :
    relSign (.id ℝ (E × V)) ((ContinuousLinearMap.id ℝ E).prodMap B) =
      SignType.sign (LinearMap.det B.toLinearMap) := by
  have h1 : (ContinuousLinearMap.id ℝ E).prodMap (.id ℝ V) = .id ℝ (E × V) := by ext <;> simp
  have h2 : ContinuousLinearMap.id ℝ E - .id ℝ E ∈ approximable E E := by
    rw [sub_self]
    exact zero_mem _
  rw [← h1, relSign_prodMap (isInvertible_id E) (isInvertible_id E) h2 (isInvertible_id V) hB
    (mem_approximable_of_finiteDimensional _ (.inl inferInstance)), relSign_self, one_mul,
    relSign_id_eq hB]

end

/-- **Other coordinates of the further unknowns and equations.** -/
theorem sign_comp_id_prodMap {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (hS : S.IsInvertible)
    {A : (Fin p → ℝ) →L[ℝ] Fin p → ℝ} (hA : A.IsInvertible) {B : (Fin q → ℝ) →L[ℝ] Fin q → ℝ}
    (hB : B.IsInvertible) :
    sign S ((ContinuousLinearMap.id ℝ F).prodMap B ∘L S ∘L
      (ContinuousLinearMap.id ℝ E).prodMap A) = SignType.sign (LinearMap.det A.toLinearMap) *
        SignType.sign (LinearMap.det B.toLinearMap) := by
  have hA1 := (isInvertible_id E).prodMap hA
  have hB1 := (isInvertible_id F).prodMap hB
  have hA2 := relSign_id_prodMap (E := E) hA
  have hB2 := relSign_id_prodMap (E := F) hB
  have hA3 := prodMap_sub_id_mem (E := E) (B := A)
  have hB3 := prodMap_sub_id_mem (E := F) (B := B)
  generalize (ContinuousLinearMap.id ℝ E).prodMap A = A₁ at *
  generalize (ContinuousLinearMap.id ℝ F).prodMap B = B₁ at *
  have h1 := comp_mem_approximable S hA3
  have h2 := mem_approximable_comp hB3 (S ∘L A₁)
  have h3 := relSign_comp_left hS (.id ℝ _) A₁
  have h4 := relSign_comp_right (isInvertible_id _) hB1 hB3 (hS.comp hA1)
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id] at h1
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp] at h2
  rw [ContinuousLinearMap.comp_id] at h3
  rw [ContinuousLinearMap.id_comp] at h4
  rw [sign_eq_relSign hS (hB1.comp (hS.comp hA1)) (by simpa using add_mem h1 h2),
    ← relSign_mul_relSign hS (hS.comp hA1) (hB1.comp (hS.comp hA1)) h1 h2, h3, h4, hA2, hB2]

/-- **The order of the further unknowns and equations.** -/
private theorem sign_reorder {p' q' : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}
    (hS : S.IsInvertible) (hp : p' = p) (hq : q = q') (σ : Fin p ≃ Fin p') (τ : Fin q' ≃ Fin q)
    {A : (Fin p' → ℝ) ≃L[ℝ] (Fin p → ℝ)} (hA : ∀ v i, A v i = v (σ i))
    {B : (Fin q → ℝ) ≃L[ℝ] (Fin q' → ℝ)} (hB : ∀ v i, B v i = v (τ i)) :
    sign S ((ContinuousLinearMap.id ℝ F).prodMap (B : (Fin q → ℝ) →L[ℝ] Fin q' → ℝ) ∘L S ∘L
      (ContinuousLinearMap.id ℝ E).prodMap (A : (Fin p' → ℝ) →L[ℝ] Fin p → ℝ)) =
      Equiv.Perm.sign (σ.trans (finCongr hp)) * Equiv.Perm.sign (τ.trans (finCongr hq)) := by
  subst hp hq
  exact (sign_comp_id_prodMap hS ⟨A, rfl⟩ ⟨B, rfl⟩).trans
    (congrArg₂ (· * ·) (sign_det_eq σ hA) (sign_det_eq τ hB))

/-- Two finite sequences in the other order. -/
private noncomputable def flip (m n : ℕ) : (Fin (m + n) → ℝ) ≃L[ℝ] (Fin (n + m) → ℝ) :=
  (append m n).symm.trans ((ContinuousLinearEquiv.prodComm ℝ _ _).trans (append n m))

private theorem flip_append {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    flip m n (append m n (a, b)) = append n m (b, a) :=
  congrArg (fun c : (Fin m → ℝ) × (Fin n → ℝ) => append n m (c.2, c.1))
    ((append m n).symm_apply_apply (a, b))

private theorem flip_apply (m n : ℕ) (v : Fin (m + n) → ℝ) (i : Fin (n + m)) :
    flip m n v i = v (finAddFlip i) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (append m n).surjective v
  rw [flip_append, append_apply, append_apply]
  refine i.addCases (fun i => ?_) fun i => ?_ <;> simp

variable {S₁' : E₁ × (Fin p₁' → ℝ) →L[ℝ] F₁ × (Fin q₁' → ℝ)}
  {S₂' : E₂ × (Fin p₂' → ℝ) →L[ℝ] F₂ × (Fin q₂' → ℝ)}

/-- The direct sum of two operators.  The further unknowns and equations of the second one come
first. -/
noncomputable def swapped (S₁ : E₁ × (Fin p₁ → ℝ) →L[ℝ] F₁ × (Fin q₁ → ℝ))
    (S₂ : E₂ × (Fin p₂ → ℝ) →L[ℝ] F₂ × (Fin q₂ → ℝ)) :
    (E₁ × E₂) × (Fin (p₂ + p₁) → ℝ) →L[ℝ] (F₁ × F₂) × (Fin (q₂ + q₁) → ℝ) :=
  (ContinuousLinearEquiv.prodComm ℝ F₂ F₁ : F₂ × F₁ →L[ℝ] F₁ × F₂).prodMap (.id ℝ _) ∘L
    together S₂ S₁ ∘L
      (ContinuousLinearEquiv.prodComm ℝ E₁ E₂ : E₁ × E₂ →L[ℝ] E₂ × E₁).prodMap (.id ℝ _)

theorem isInvertible_swapped (h₁ : S₁.IsInvertible) (h₂ : S₂.IsInvertible) :
    (swapped S₁ S₂).IsInvertible :=
  .comp (.prodMap ⟨_, rfl⟩ (isInvertible_id _)) ((isInvertible_together h₂ h₁).comp
    (.prodMap ⟨_, rfl⟩ (isInvertible_id _)))

theorem sign_swapped_together (h₁ : S₁.IsInvertible) (h₂ : S₂.IsInvertible) :
    sign (E := E₁ × E₂) (F := F₁ × F₂) (swapped S₁ S₂) (together S₁ S₂) =
      (-1) ^ (p₁ * p₂ + q₁ * q₂) := by
  have h1 : together S₁ S₂ = (ContinuousLinearMap.id ℝ (F₁ × F₂)).prodMap
      (flip q₂ q₁ : (Fin (q₂ + q₁) → ℝ) →L[ℝ] Fin (q₁ + q₂) → ℝ) ∘L swapped S₁ S₂ ∘L
        (ContinuousLinearMap.id ℝ (E₁ × E₂)).prodMap
          (flip p₁ p₂ : (Fin (p₁ + p₂) → ℝ) →L[ℝ] Fin (p₂ + p₁) → ℝ) := by
    refine ContinuousLinearMap.ext fun ⟨x, y⟩ => ?_
    obtain ⟨⟨a, b⟩, rfl⟩ := (append p₁ p₂).surjective y
    have h1 : swapped S₁ S₂ (x, append p₂ p₁ (b, a)) = (((S₁ (x.1, a)).1, (S₂ (x.2, b)).1),
        append q₂ q₁ ((S₂ (x.2, b)).2, (S₁ (x.1, a)).2)) :=
      congrArg (fun c : (F₂ × F₁) × (Fin (q₂ + q₁) → ℝ) => (c.1.swap, c.2))
        (together_apply (S₁ := S₂) (S₂ := S₁) x.swap b a)
    let Φ (c : (F₁ × F₂) × (Fin (q₂ + q₁) → ℝ)) : (F₁ × F₂) × (Fin (q₁ + q₂) → ℝ) :=
      (c.1, flip q₂ q₁ c.2)
    have h2 : Φ (swapped S₁ S₂ (x, flip p₁ p₂ (append p₁ p₂ (a, b)))) =
        together S₁ S₂ (x, append p₁ p₂ (a, b)) := by
      rw [flip_append, h1, together_apply]
      exact congrArg (Prod.mk _) (flip_append _ _)
    exact h2.symm
  rw [h1, sign_reorder (E := E₁ × E₂) (F := F₁ × F₂) (S := swapped S₁ S₂)
    (isInvertible_swapped h₁ h₂) (add_comm p₁ p₂) (add_comm q₂ q₁) finAddFlip finAddFlip
    (flip_apply p₁ p₂) (flip_apply q₂ q₁), sign_finAddFlip, sign_finAddFlip, pow_add,
    mul_comm p₁ p₂]
  push_cast
  rfl

theorem corner_swapped :
    corner (E := E₁ × E₂) (F := F₁ × F₂) (swapped S₁ S₂) = (corner S₁).prodMap (corner S₂) :=
  ContinuousLinearMap.ext fun x => congrArg Prod.swap
    (DFunLike.congr_fun (corner_together (S₁ := S₂) (S₂ := S₁)) x.swap)

private theorem prodMap_sub_mem {T₁ T₁' : E₁ →L[ℝ] F₁} {T₂ T₂' : E₂ →L[ℝ] F₂}
    (h₁ : T₁' - T₁ ∈ approximable E₁ F₁) (h₂ : T₂' - T₂ ∈ approximable E₂ F₂) :
    T₁'.prodMap T₂' - T₁.prodMap T₂ ∈ approximable (E₁ × E₂) (F₁ × F₂) :=
  prodMap_mem_approximable h₁ h₂

private theorem sub_self_mem (T : E →L[ℝ] F) : T - T ∈ approximable E F := by
  rw [sub_self]
  exact zero_mem _

private theorem sign_eq_mul_mul [CompleteSpace E] [CompleteSpace F] {p' q' p'' q'' p₃ q₃ : ℕ}
    {T : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} {U : E × (Fin p' → ℝ) →L[ℝ] F × (Fin q' → ℝ)}
    {U' : E × (Fin p'' → ℝ) →L[ℝ] F × (Fin q'' → ℝ)} {T' : E × (Fin p₃ → ℝ) →L[ℝ] F × (Fin q₃ → ℝ)}
    (hT : T.IsInvertible) (hU : U.IsInvertible) (hU' : U'.IsInvertible) (hT' : T'.IsInvertible)
    (hUT : corner T = corner U) (h : corner U' - corner U ∈ approximable E F)
    (hUT' : corner T' = corner U') : sign T T' = sign U T * sign U U' * sign U' T' := by
  have h1 : corner U - corner T ∈ approximable E F := hUT ▸ sub_self_mem _
  have h2 : corner T - corner U ∈ approximable E F := hUT ▸ sub_self_mem _
  have h3 : corner T' - corner U' ∈ approximable E F := hUT' ▸ sub_self_mem _
  have h4 : corner T' - corner U ∈ approximable E F := hUT' ▸ h
  rw [mul_assoc, sign_mul_sign hU hU' hT' h h3, sign_comm hU hT h2, sign_mul_sign hT hU hT' h1 h4]

private theorem neg_one_pow_eq {m n k l : ℕ} (h : m + 2 * k = n + 2 * l) :
    (-1 : ℤ) ^ m = (-1) ^ n := by
  simpa [pow_add, pow_mul] using congrArg ((-1 : ℤ) ^ ·) h

variable [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂]

private theorem sign_together_right (h₁ : S₁.IsInvertible) (h₁' : S₁'.IsInvertible)
    (h₂ : S₂.IsInvertible) (h : corner S₁' - corner S₁ ∈ approximable E₁ F₁) :
    sign (E := E₁ × E₂) (F := F₁ × F₂) (together S₁ S₂) (together S₁' S₂) =
      (-1) ^ ((p₁ + p₁') * (p₂ + q₂)) * sign S₁ S₁' := by
  have e1 : sign (E := E₁ × E₂) (F := F₁ × F₂) (swapped S₁ S₂) (swapped S₁' S₂) = sign S₁ S₁' := by
    have h1 : corner (E := E₂ × E₁) (F := F₂ × F₁) (together S₂ S₁') -
        corner (E := E₂ × E₁) (F := F₂ × F₁) (together S₂ S₁) ∈
          approximable (E₂ × E₁) (F₂ × F₁) := by
      rw [corner_together, corner_together]
      exact prodMap_sub_mem (sub_self_mem _) h
    rw [← sign_together_left h₂ h₁ h₁' h]
    exact sign_comp_prodMap (E := E₂ × E₁) (F := F₂ × F₁) (G := E₁ × E₂) (H := F₁ × F₂)
      (S := together S₂ S₁) (S' := together S₂ S₁') (isInvertible_together h₂ h₁)
      (isInvertible_together h₂ h₁') h1
      ⟨ContinuousLinearEquiv.prodComm ℝ E₁ E₂, rfl⟩ ⟨ContinuousLinearEquiv.prodComm ℝ F₂ F₁, rfl⟩
  have h1 : corner (E := E₁ × E₂) (F := F₁ × F₂) (swapped S₁' S₂) -
      corner (E := E₁ × E₂) (F := F₁ × F₂) (swapped S₁ S₂) ∈ approximable (E₁ × E₂) (F₁ × F₂) := by
    rw [corner_swapped, corner_swapped]
    exact prodMap_sub_mem h (sub_self_mem _)
  have h2 := add_eq_add h₁ h₁' h
  rw [sign_eq_mul_mul (E := E₁ × E₂) (F := F₁ × F₂) (U := swapped S₁ S₂) (U' := swapped S₁' S₂)
    (isInvertible_together h₁ h₂) (isInvertible_swapped h₁ h₂) (isInvertible_swapped h₁' h₂)
    (isInvertible_together h₁' h₂) (corner_together.trans corner_swapped.symm) h1
    (corner_together.trans corner_swapped.symm), e1, sign_swapped_together h₁ h₂,
    sign_swapped_together h₁' h₂, mul_right_comm, ← pow_add]
  congr 1
  refine neg_one_pow_eq (k := p₁' * q₂) (l := q₁' * q₂) ?_
  linear_combination q₂ * h2

/-- **Relative signs of operators side by side.** -/
theorem sign_together (h₁ : S₁.IsInvertible) (h₁' : S₁'.IsInvertible) (h₂ : S₂.IsInvertible)
    (h₂' : S₂'.IsInvertible) (hS₁ : corner S₁' - corner S₁ ∈ approximable E₁ F₁)
    (hS₂ : corner S₂' - corner S₂ ∈ approximable E₂ F₂) :
    sign (E := E₁ × E₂) (F := F₁ × F₂) (together S₁ S₂) (together S₁' S₂') =
      (-1) ^ ((p₁ + p₁') * (p₂ + q₂)) * sign S₁ S₁' * sign S₂ S₂' := by
  have h1 : corner (E := E₁ × E₂) (F := F₁ × F₂) (together S₁' S₂) -
      corner (E := E₁ × E₂) (F := F₁ × F₂) (together S₁ S₂) ∈ approximable (E₁ × E₂) (F₁ × F₂) := by
    rw [corner_together, corner_together]
    exact prodMap_sub_mem hS₁ (sub_self_mem _)
  have h2 : corner (E := E₁ × E₂) (F := F₁ × F₂) (together S₁' S₂') -
      corner (E := E₁ × E₂) (F := F₁ × F₂) (together S₁' S₂) ∈
        approximable (E₁ × E₂) (F₁ × F₂) := by
    rw [corner_together, corner_together]
    exact prodMap_sub_mem (sub_self_mem _) hS₂
  rw [← sign_mul_sign (E := E₁ × E₂) (F := F₁ × F₂) (S' := together S₁' S₂)
    (isInvertible_together h₁ h₂) (isInvertible_together h₁' h₂) (isInvertible_together h₁' h₂')
    h1 h2, sign_together_right h₁ h₁' h₂ hS₁, sign_together_left h₁' h₂ h₂' hS₂]

end FurtherProofs.InstantonKnot
