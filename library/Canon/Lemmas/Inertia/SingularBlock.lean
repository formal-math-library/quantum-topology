/-
Bordering a singular symmetric matrix to a nonsingular one.
-/
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.Inertia.Perturbation

/-!
# Bordering a singular matrix

If a symmetric matrix `A` is bordered by one row and one column `b`, and some vector in the
kernel of `A` pairs nontrivially with `b`, the bordered matrix has one more positive and one more
negative eigenvalue.

## Main result

* `Matrix.signature_fromBlocks_eq_of_mulVec_eq_zero`: the signature stays the same.
-/

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Bordering by one row and one column raises the positive inertia by at most one. -/
theorem posInertia_fromBlocks_le_succ {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {B : Matrix n (Fin 1) ℝ} {C : Matrix (Fin 1) n ℝ} {D : Matrix (Fin 1) (Fin 1) ℝ}
    (hM : (fromBlocks A B C D).IsHermitian) :
    (fromBlocks A B C D).posInertia ≤ A.posInertia + 1 := by
  have h0 : (fromBlocks A 0 0 (0 : Matrix (Fin 1) (Fin 1) ℝ)).IsHermitian :=
    hA.fromBlocks (conjTranspose_zero) isHermitian_zero
  have hz : (0 : Matrix (Fin 1) (Fin 1) ℝ).posInertia = 0 := by
    rw [← diagonal_zero, posInertia_diagonal]
    simp
  have h := h0.posInertia_le_succ hM (Sum.elim 0 1) fun v hv => ?_
  · rwa [posInertia_fromBlocks_zero, hz, add_zero] at h
  · have hr : v ∘ Sum.inr = 0 := by
      funext i
      obtain rfl := Subsingleton.elim i 0
      simpa [dotProduct, Fintype.sum_sum_type] using hv
    have hr0 : v (Sum.inr 0) = 0 := congrFun hr 0
    simp [fromBlocks_mulVec, hr, hr0, dotProduct, Fintype.sum_sum_type]

/-- If a vector of the kernel of `A` pairs nontrivially with the bordering column, the bordered
matrix has more positive inertia than `A`. -/
theorem succ_posInertia_le_fromBlocks {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {B : Matrix n (Fin 1) ℝ} {C : Matrix (Fin 1) n ℝ} {D : Matrix (Fin 1) (Fin 1) ℝ}
    (hM : (fromBlocks A B C D).IsHermitian) {x : n → ℝ} (hx : A *ᵥ x = 0)
    (hbx : (fun i => B i 0) ⬝ᵥ x ≠ 0) :
    A.posInertia + 1 ≤ (fromBlocks A B C D).posInertia := by
  set b : n → ℝ := fun i => B i 0
  obtain ⟨W, hdim, hW⟩ := hA.exists_finrank_eq_posInertia
  set s : ℝ := (1 - D 0 0) / (2 * (b ⬝ᵥ x))
  let f : (n → ℝ) × ℝ →ₗ[ℝ] (n ⊕ Fin 1 → ℝ) :=
    { toFun := fun q => Sum.elim (q.1 - ((b ⬝ᵥ q.1) / (b ⬝ᵥ x)) • x + (q.2 * s) • x) fun _ => q.2
      map_add' := fun q q' => by
        ext (i | i)
        · simp [dotProduct_add]; ring
        · simp
      map_smul' := fun t q => by
        ext (i | i)
        · simp [dotProduct_smul]; ring
        · simp }
  have hCB : ∀ i, C 0 i = b i := fun i => by
    simpa using (hM.apply (Sum.inr 0) (Sum.inl i)).symm
  have hsymm : ∀ w, x ⬝ᵥ A *ᵥ w = 0 := fun w => by
    have hAT : Aᵀ = A := by rw [← conjTranspose_eq_transpose_of_trivial, hA.eq]
    rw [dotProduct_mulVec, ← mulVec_transpose, hAT, hx, zero_dotProduct]
  have hq : ∀ q, f q ⬝ᵥ fromBlocks A B C D *ᵥ f q = q.1 ⬝ᵥ A *ᵥ q.1 + q.2 ^ 2 := by
    rintro ⟨w, t⟩
    set v := w - ((b ⬝ᵥ w) / (b ⬝ᵥ x)) • x + (t * s) • x with hv
    have hbv : b ⬝ᵥ v = t * s * (b ⬝ᵥ x) := by
      simp [hv, dotProduct_add, dotProduct_sub, dotProduct_smul, div_mul_cancel₀ _ hbx]
    have hAv : v ⬝ᵥ A *ᵥ v = w ⬝ᵥ A *ᵥ w := by
      simp [hv, mulVec_add, mulVec_sub, mulVec_smul, hx, add_dotProduct, sub_dotProduct,
        smul_dotProduct, hsymm]
    have e : f (w, t) ⬝ᵥ fromBlocks A B C D *ᵥ f (w, t) =
        v ⬝ᵥ A *ᵥ v + 2 * t * (b ⬝ᵥ v) + t ^ 2 * D 0 0 := by
      show Sum.elim v (fun _ => t) ⬝ᵥ fromBlocks A B C D *ᵥ Sum.elim v (fun _ => t) = _
      simp [dotProduct, Fintype.sum_sum_type, mulVec, hCB, b, Finset.mul_sum,
        mul_add, Finset.sum_add_distrib]
      rw [← sub_eq_zero]
      simp only [mul_comm, mul_left_comm, mul_assoc, ← Finset.mul_sum]
      ring
    rw [e, hAv, hbv]
    simp only [s]
    field_simp
    ring
  have hpos : ∀ (w : W) (t : ℝ), (w, t) ≠ 0 →
      0 < f (↑w, t) ⬝ᵥ fromBlocks A B C D *ᵥ f (↑w, t) := by
    intro w t hne
    rw [hq]
    by_cases hw0 : w = 0
    · subst hw0
      have ht : t ≠ 0 := fun h => hne (by rw [h]; rfl)
      simpa using pow_pos (abs_pos.2 ht) 2
    · exact add_pos_of_pos_of_nonneg (hW w w.2 fun h => hw0 (Subtype.ext h)) (sq_nonneg t)
  let g : W × ℝ →ₗ[ℝ] (n ⊕ Fin 1 → ℝ) := f.comp (W.subtype.prodMap LinearMap.id)
  have hinj : Function.Injective g := by
    refine (injective_iff_map_eq_zero _).2 fun q hq0 => ?_
    by_contra hne
    have := hpos q.1 q.2 hne
    rw [show f (↑q.1, q.2) = 0 from hq0] at this
    simp at this
  have h := hM.finrank_le_posInertia (LinearMap.range g) ?_
  · rwa [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_self, hdim] at h
  · rintro _ ⟨q, rfl⟩ hne
    exact hpos q.1 q.2 fun h => hne (show g q = 0 by rw [show q = 0 from h, map_zero])

/-- **A matrix bordered transversally to its kernel keeps its signature.**  If a vector of the
kernel of a symmetric matrix `A` pairs nontrivially with the bordering column, bordering raises
both inertias by one. -/
theorem signature_fromBlocks_eq_of_mulVec_eq_zero {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {B : Matrix n (Fin 1) ℝ} {C : Matrix (Fin 1) n ℝ} {D : Matrix (Fin 1) (Fin 1) ℝ}
    (hM : (fromBlocks A B C D).IsHermitian) {x : n → ℝ} (hx : A *ᵥ x = 0)
    (hbx : (fun i => B i 0) ⬝ᵥ x ≠ 0) :
    (fromBlocks A B C D).signature = A.signature := by
  have h1 := posInertia_fromBlocks_le_succ hA hM
  have h2 := succ_posInertia_le_fromBlocks hA hM hx hbx
  have hM' : (fromBlocks (-A) (-B) (-C) (-D)).IsHermitian := by
    rw [← fromBlocks_neg]
    exact hM.neg
  have h3 := posInertia_fromBlocks_le_succ hA.neg hM'
  have h4 := succ_posInertia_le_fromBlocks hA.neg hM' (x := x) (by rw [neg_mulVec, hx, neg_zero])
    (show (-fun i => B i 0) ⬝ᵥ x ≠ 0 by rwa [neg_dotProduct, neg_ne_zero])
  rw [← fromBlocks_neg, ← negInertia_eq_posInertia_neg, ← negInertia_eq_posInertia_neg] at h3 h4
  unfold signature
  omega

end Matrix
