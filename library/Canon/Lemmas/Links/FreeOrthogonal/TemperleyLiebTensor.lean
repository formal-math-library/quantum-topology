import Canon.Lemmas.Links.FreeOrthogonal.TemperleyLieb

/-!
# Tensor products of Temperley–Lieb operators

The tensor product of two Temperley–Lieb operators is a Temperley–Lieb operator.
-/

open Matrix Kronecker

namespace Published.FreeOrthogonal

variable {n : ℕ} {F : Matrix (Fin n) (Fin n) ℂ} {k l k' l' : ℕ}

/-- Two words with the same letters are equal, even if their lengths are written differently. -/
theorem comp_cast_eq {a b : ℕ} {u : Fin a → Fin n} {v : Fin b → Fin n} (h : b = a)
    (e : List.ofFn u = List.ofFn v) : u ∘ Fin.cast h = v :=
  List.ofFn_injective ((List.ofFn_congr h.symm u).symm.trans e)

theorem append_eq_append_iff {a b : ℕ} {u u' : Fin a → Fin n} {v v' : Fin b → Fin n} :
    Fin.append u v = Fin.append u' v' ↔ u = u' ∧ v = v' :=
  (Fin.appendEquiv a b).injective.eq_iff.trans (Prod.mk.injEq ..).to_iff

theorem submatrix_cast_mem_temperleyLieb {T : Matrix (Fin l → Fin n) (Fin k → Fin n) ℂ}
    (hT : T ∈ temperleyLieb F k l) (hk : k = k') (hl : l = l') :
    T.submatrix (fun w => w ∘ Fin.cast hl) (fun w => w ∘ Fin.cast hk) ∈ temperleyLieb F k' l' := by
  subst hk hl
  exact hT

/-- A Temperley–Lieb operator tensored with the identity on the right. -/
theorem kronecker_one_mem_temperleyLieb {T : Matrix (Fin l → Fin n) (Fin k → Fin n) ℂ}
    (hT : T ∈ temperleyLieb F k l) (s : ℕ) :
    (T ⊗ₖ (1 : Matrix (Fin s → Fin n) (Fin s → Fin n) ℂ)).reindex (Fin.appendEquiv l s)
      (Fin.appendEquiv k s) ∈ temperleyLieb F (k + s) (l + s) := by
  induction hT using temperleyLieb_induction with
  | cup r' s' =>
    have h := submatrix_cast_mem_temperleyLieb
      (cupMatrix_mem_temperleyLieb (F := F) (r := r') (s := s' + s))
      (Nat.add_assoc r' s' s).symm (Nat.add_assoc (r' + 2) s' s).symm
    convert h
    ext x y
    obtain ⟨⟨x, x'⟩, rfl⟩ := (Fin.appendEquiv _ _).surjective x
    obtain ⟨⟨x, q'⟩, rfl⟩ := (Fin.appendEquiv _ _).surjective x
    obtain ⟨⟨p', x⟩, rfl⟩ := (Fin.appendEquiv _ _).surjective x
    obtain ⟨⟨a, b⟩, rfl⟩ := (finTwoArrowEquiv _).symm.surjective x
    obtain ⟨⟨y, y'⟩, rfl⟩ := (Fin.appendEquiv _ _).surjective y
    obtain ⟨⟨p, q⟩, rfl⟩ := (Fin.appendEquiv _ _).surjective y
    rw [reindex_apply, submatrix_apply, submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, kronecker_apply]
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk, finTwoArrowEquiv_symm_apply]
    rw [comp_cast_eq (v := Fin.append (Fin.append p' ![a, b]) (Fin.append q' x')) _
        (by simp only [List.ofFn_fin_append, List.append_assoc]),
      comp_cast_eq (v := Fin.append p (Fin.append q y')) _
        (by simp only [List.ofFn_fin_append, List.append_assoc]), cupMatrix_append,
      cupMatrix_append, one_apply, mul_ite, mul_one, mul_zero, ← ite_and]
    exact if_congr (by rw [append_eq_append_iff]; tauto) rfl rfl
  | one k => rw [one_kronecker_one, reindex_apply, submatrix_one_equiv]; exact one_mem_temperleyLieb
  | mul k l m S T _ _ h1 h2 =>
    have h := mul_mem_temperleyLieb h2 h1
    simp only [reindex_apply] at h ⊢
    rwa [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul] at h
  | adjoint k l T _ h =>
    have h' := conjTranspose_mem_temperleyLieb h
    rwa [conjTranspose_reindex, conjTranspose_kronecker, conjTranspose_one] at h'
  | zero k l =>
    rw [zero_kronecker]
    exact zero_mem _
  | add k l S T _ _ h1 h2 =>
    rw [add_kronecker]
    exact add_mem h1 h2
  | smul k l c T _ h =>
    rw [smul_kronecker]
    exact Submodule.smul_mem _ c h

/-- A Temperley–Lieb operator tensored with the identity on the left. -/
theorem one_kronecker_mem_temperleyLieb {T : Matrix (Fin l → Fin n) (Fin k → Fin n) ℂ}
    (hT : T ∈ temperleyLieb F k l) (r : ℕ) :
    ((1 : Matrix (Fin r → Fin n) (Fin r → Fin n) ℂ) ⊗ₖ T).reindex (Fin.appendEquiv r l)
      (Fin.appendEquiv r k) ∈ temperleyLieb F (r + k) (r + l) := by
  induction hT using temperleyLieb_induction with
  | cup r' s' =>
    have h := submatrix_cast_mem_temperleyLieb
      (cupMatrix_mem_temperleyLieb (F := F) (r := r + r') (s := s'))
      (Nat.add_assoc r r' s') (k' := r + (r' + s')) (l' := r + (r' + 2 + s')) (by omega)
    convert h
    ext x y
    obtain ⟨⟨x', x⟩, rfl⟩ := (Fin.appendEquiv _ _).surjective x
    obtain ⟨⟨x, q'⟩, rfl⟩ := (Fin.appendEquiv _ _).surjective x
    obtain ⟨⟨p', x⟩, rfl⟩ := (Fin.appendEquiv _ _).surjective x
    obtain ⟨⟨a, b⟩, rfl⟩ := (finTwoArrowEquiv _).symm.surjective x
    obtain ⟨⟨y', y⟩, rfl⟩ := (Fin.appendEquiv _ _).surjective y
    obtain ⟨⟨p, q⟩, rfl⟩ := (Fin.appendEquiv _ _).surjective y
    rw [reindex_apply, submatrix_apply, submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, kronecker_apply]
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk, finTwoArrowEquiv_symm_apply]
    rw [comp_cast_eq (v := Fin.append (Fin.append (Fin.append x' p') ![a, b]) q') _
        (by simp only [List.ofFn_fin_append, List.append_assoc]),
      comp_cast_eq (v := Fin.append (Fin.append y' p) q) _
        (by simp only [List.ofFn_fin_append, List.append_assoc]), cupMatrix_append,
      cupMatrix_append, one_apply, ite_mul, one_mul, zero_mul, ← ite_and]
    exact if_congr (by rw [append_eq_append_iff, and_assoc]) rfl rfl
  | one k => rw [one_kronecker_one, reindex_apply, submatrix_one_equiv]; exact one_mem_temperleyLieb
  | mul k l m S T _ _ h1 h2 =>
    have h := mul_mem_temperleyLieb h2 h1
    simp only [reindex_apply] at h ⊢
    rwa [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul] at h
  | adjoint k l T _ h =>
    have h' := conjTranspose_mem_temperleyLieb h
    rwa [conjTranspose_reindex, conjTranspose_kronecker, conjTranspose_one] at h'
  | zero k l =>
    rw [kronecker_zero]
    exact zero_mem _
  | add k l S T _ _ h1 h2 =>
    rw [kronecker_add]
    exact add_mem h1 h2
  | smul k l c T _ h =>
    rw [kronecker_smul]
    exact Submodule.smul_mem _ c h

/-- The tensor product of two Temperley–Lieb operators. -/
theorem kronecker_mem_temperleyLieb {S : Matrix (Fin l → Fin n) (Fin k → Fin n) ℂ}
    {T : Matrix (Fin l' → Fin n) (Fin k' → Fin n) ℂ} (hS : S ∈ temperleyLieb F k l)
    (hT : T ∈ temperleyLieb F k' l') :
    (S ⊗ₖ T).reindex (Fin.appendEquiv l l') (Fin.appendEquiv k k') ∈
      temperleyLieb F (k + k') (l + l') := by
  have h := mul_mem_temperleyLieb (kronecker_one_mem_temperleyLieb hS l')
    (one_kronecker_mem_temperleyLieb hT k)
  simp only [reindex_apply] at h ⊢
  rwa [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul] at h

end Published.FreeOrthogonal
