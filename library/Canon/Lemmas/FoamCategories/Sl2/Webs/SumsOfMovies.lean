/-
Sums of shifted ladders by matrices of foams, at any place of a closed web.
-/
import Canon.Lemmas.FoamCategories.Sl2.Webs.SumsOfLadders

/-!
# Sums of ladders by matrices

Every web in a strip is a sum of shifts of a ladder by foams in a square.  On families of heights
these foams are matrices, and the same holds wherever the web is seen in a closed web, the square
being moved there.

* `FoamCat.Sl2.IsMatrixSum.trans`: sums of sums.
* `FoamCat.Sl2.StripMultiple.exists_isMatrixSum`: webs that are sums of shifts of another one.
* `FoamCat.Sl2.IsWeb.exists_isMatrixSum`: **every web is a sum of shifts of a ladder**, at any place
  of a closed web.
-/

open PresentedBicategory GlFoam GlFoam.Brick
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

variable {m n : ℕ} {K : Type} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {ℓ ℓ' : Labels m}
  {W V : ℤ × ℤ → ℤ} {R R' : Set (ℤ × ℤ)} {H H' H'' : ℤ × ℤ →₀ ℤ} {ι κ : Type} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] {t : ι → ℤ} {t' : κ → ℤ}

/-- Sums in a set are sums in every larger set. -/
theorem IsMatrixSum.mono (hR : R ⊆ R') (h : IsMatrixSum φ R H H' t) : IsMatrixSum φ R' H H' t := by
  obtain ⟨P, Q, hP, hQ, h⟩ := h
  exact ⟨P, Q, fun i => movieHom_mono hR (hP i), fun i => movieHom_mono hR (hQ i), h⟩

/-- The summands in another order. -/
theorem IsMatrixSum.comp_symm (h : IsMatrixSum φ R H H' t) (e : ι ≃ κ) :
    IsMatrixSum φ R H H' (t ∘ e.symm) := by
  obtain ⟨P, Q, hP, hQ, h₁, h₂⟩ := h
  refine ⟨P ∘ e.symm, Q ∘ e.symm, fun i => hP _, fun i => hQ _, ?_, fun i j => ?_⟩
  · exact (e.symm.sum_comp fun i => P i * Q i).trans h₁
  · simp only [Function.comp_apply, h₂, e.symm.injective.eq_iff]

/-- Isomorphic webs. -/
theorem WebIso.isMatrixSum (h : WebIso φ R H H') : IsMatrixSum φ R H H' fun _ : Unit => 0 := by
  obtain ⟨P, hP, Q, hQ, h₁, h₂⟩ := h
  exact ⟨fun _ => P, fun _ => Q, fun _ => hP, fun _ => by simpa using hQ, by simpa using h₁,
    fun _ _ => by simpa using h₂⟩

/-- Webs that split. -/
theorem WebSplits.isMatrixSum (h : WebSplits φ R H H') : IsMatrixSum φ R H H' ![1, -1] := by
  obtain ⟨P, hP, Q, hQ, P', hP', Q', hQ', h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨![P, P'], ![Q, Q'], fun i => ?_, fun i => ?_, by simpa using h₅, fun i j => ?_⟩
  · fin_cases i
    exacts [hP, hP']
  · fin_cases i
    exacts [hQ, by simpa using hQ']
  · fin_cases i <;> fin_cases j
    exacts [h₁, h₃, h₄, h₂]

/-- **Sums of sums.** -/
theorem IsMatrixSum.trans (h : IsMatrixSum φ R H H' t) (h' : IsMatrixSum φ R H' H'' t') :
    IsMatrixSum φ R H H'' fun i : ι × κ => t i.1 + t' i.2 := by
  obtain ⟨P, Q, hP, hQ, h₁, h₂⟩ := h
  obtain ⟨P', Q', hP', hQ', h₁', h₂'⟩ := h'
  refine ⟨fun i => P i.1 * P' i.2, fun i => Q' i.2 * Q i.1,
    fun i => mul_mem_movieHom (hP _) (hP' _), fun i => ?_, ?_, fun i j => ?_⟩
  · rw [neg_add_rev]
    exact mul_mem_movieHom (hQ' _) (hQ _)
  · calc ∑ i : ι × κ, P i.1 * P' i.2 * (Q' i.2 * Q i.1) =
          ∑ i, P i * (∑ j, P' j * Q' j) * Q i := by
          rw [Fintype.sum_prod_type]
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = 1 := by simp only [h₁', Matrix.mul_one, h₁]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Q i.1), h₂]
    by_cases h : i.1 = j.1
    · simp [h, h₂', Prod.ext_iff]
    · simp [h, Prod.ext_iff]

/-- Moved sums. -/
theorem IsMatrixSum.moveHeight (z : ℤ × ℤ) (h : IsMatrixSum φ R H H' t) :
    IsMatrixSum φ ((z + ·) '' R) (moveHeight z H) (moveHeight z H') t := by
  obtain ⟨P, Q, hP, hQ, h₁, h₂⟩ := h
  refine ⟨_, _, fun i => submatrix_mem_movieHom z (hP i), fun i => submatrix_mem_movieHom z (hQ i),
    ?_, fun i j => ?_⟩
  · simp only [Matrix.submatrix_mul_equiv]
    rw [← Matrix.submatrix_one_equiv (familyEquiv z H).symm, ← h₁]
    ext a b
    simp [Matrix.sum_apply]
  · rw [Matrix.submatrix_mul_equiv, h₂]
    split_ifs
    · exact Matrix.submatrix_one_equiv _
    · rw [Matrix.submatrix_zero]
      rfl

/-- **Webs that are sums of shifts of another one** are so by matrices in a square, with the same
shifts in all closed webs. -/
theorem StripMultiple.exists_isMatrixSum (h : StripMultiple φ V W n) :
    ∃ t : Fin (2 ^ n) → ℤ, ∃ N : ℕ, (∀ p ∉ box N, V p = W p) ∧
      ∀ (H H' : ℤ × ℤ →₀ ℤ) (c : ℤ), IsBounded 2 H → (∀ p ∈ box (N + 1), H p = c + W p) →
        (∀ p, H' p = H p + (V p - W p)) → IsMatrixSum φ (box N) H H' t := by
  induction h with
  | iso _ h =>
    obtain ⟨N, hN, h⟩ := h
    exact ⟨_, N, hN, fun H H' c hb hH hH' => (h H H' c hb hH hH').isMatrixSum.comp_symm
      (Fintype.equivFinOfCardEq rfl)⟩
  | @split W W' n _ h h' ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨N, hN, e⟩ := exists_common_box (P := WebSplits φ)
      (P' := fun R H H' => IsMatrixSum φ R H H' t) (fun hR h => h.mono hR) (fun hR h => h.mono hR)
      h'.isPlaneWeb h ht
    let f : Fin 2 × Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) :=
      finProdFinEquiv.trans (finCongr (pow_succ' 2 n).symm)
    refine ⟨(fun i => (![1, -1] : Fin 2 → ℤ) i.1 + t i.2) ∘ f.symm, N, hN,
      fun H H'' c hb hH hH'' => ?_⟩
    obtain ⟨G, h₁, h₂⟩ := e H H'' c hb hH hH''
    exact (h₁.isMatrixSum.trans h₂).comp_symm f

/-- **Every web is a sum of shifts of a ladder** by matrices of foams in a square, at any place `z`
of a closed web. -/
theorem IsWeb.exists_isMatrixSum (hφ : φ (X 0) ≠ φ (X 1)) (h0 : φ (X 0) + φ (X 1) = 0)
    (hW : IsWeb ℓ ℓ' W) : ∃ (v : List (Rung m)) (n : ℕ) (t : Fin n → ℤ) (N : ℕ),
      wordAct Rung.act v (some ℓ) = some ℓ' ∧ (∀ p ∉ box N, ladderWeb ℓ (v.map some) p = W p) ∧
        ∀ (z : ℤ × ℤ) (H H' : ℤ × ℤ →₀ ℤ) (c : ℤ), IsBounded 2 H →
          (∀ p ∈ box (N + 1), H (z + p) = c + W p) →
            (∀ p, H' (z + p) = H (z + p) + (ladderWeb ℓ (v.map some) p - W p)) →
              IsMatrixSum φ ((z + ·) '' box N) H H' t := by
  obtain ⟨v, n, hv, h⟩ := hW.exists_stripMultiple hφ h0
  obtain ⟨t, N, hN, h⟩ := h.exists_isMatrixSum
  refine ⟨v, _, t, N, hv, hN, fun z H H' c hb hH hH' => ?_⟩
  have hm : ∀ H : ℤ × ℤ →₀ ℤ, moveHeight z (moveHeight (-z) H) = H := fun H => by
    simpa using moveHeight_neg_moveHeight (-z) H
  have hz : ∀ (H : ℤ × ℤ →₀ ℤ) p, moveHeight (-z) H p = H (z + p) := fun H p => by
    rw [moveHeight_apply, neg_neg]
  have e := (h (moveHeight (-z) H) (moveHeight (-z) H') c (fun s => ?_) (fun p hp => ?_)
    fun p => ?_).moveHeight z
  · rwa [hm, hm] at e
  · have := hb (z + s.1, s.2)
    rwa [← jump_moveHeight (-z), show (-z + (z + s.1, s.2).1, (z + s.1, s.2).2) = s by simp] at this
  · rw [hz, hH p hp]
  · rw [hz, hz, hH']

end FoamCat.Sl2
