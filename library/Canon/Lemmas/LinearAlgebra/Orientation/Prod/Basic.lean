/-
Lemmas on the product orientation of `E × F`.
-/
import Canon.Lemmas.LinearAlgebra.Orientation.Congr
import Canon.LinearAlgebra.Orientation.Prod
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant

/-!
# Lemmas on `Orientation.prod`

The product orientation is characterised by its value on bases and by its behaviour under
reversal; it is natural for linear equivalences of the factors, associative, and exchanging the
factors changes it by the sign `(-1) ^ (dim E * dim F)`.
-/

open Module

noncomputable section

section Combinatorics

/-- Iterating the rotation of `Fin N` adds to the value modulo `N`. -/
theorem coe_finRotate_pow {N : ℕ} (j : ℕ) (k : Fin N) :
    (((finRotate N) ^ j) k : ℕ) = (k + j) % N := by
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by have := k.pos; omega⟩
  induction j with
  | zero => simp [Nat.mod_eq_of_lt k.isLt]
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, coe_finRotate]
    have hmod : (k + (j + 1)) % (N + 1) = ((k + j) % (N + 1) + 1) % (N + 1) := by
      rw [Nat.mod_add_mod, Nat.add_assoc]
    split_ifs with h
    · have h' : (((finRotate (N + 1)) ^ j) k : ℕ) = N := by rw [h]; rfl
      rw [ih] at h'
      rw [hmod, h']
      simp
    · have h' : (((finRotate (N + 1)) ^ j) k : ℕ) < N := Fin.val_lt_last h
      rw [ih] at h' ⊢
      rw [hmod, Nat.mod_eq_of_lt (Nat.succ_lt_succ h')]

/-- The permutation of `Fin (m + n)` moving the first `m` indices behind the last `n` has sign
`(-1) ^ (m * n)`. -/
theorem sign_finSumFinEquiv_sumComm {m n N N' : ℕ} (h₁ : m + n = N') (h₂ : n + m = N)
    (e : N' = N) :
    Equiv.Perm.sign (((finCongr e).symm.trans (finSumFinEquiv.trans (finCongr h₁)).symm).trans
      ((Equiv.sumComm (Fin m) (Fin n)).trans (finSumFinEquiv.trans (finCongr h₂)))) =
      (-1) ^ (m * n) := by
  subst h₁ e
  have hrot : ((finCongr (rfl : m + n = m + n)).symm.trans
      (finSumFinEquiv.trans (finCongr (rfl : m + n = m + n))).symm).trans
      ((Equiv.sumComm (Fin m) (Fin n)).trans (finSumFinEquiv.trans (finCongr h₂))) =
      (finRotate (m + n)) ^ n := by
    ext k
    rw [coe_finRotate_pow]
    obtain ⟨s, rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective k
    rcases s with i | j
    · have := i.isLt
      simp only [finCongr_refl, Equiv.refl_symm, Equiv.trans_refl, Equiv.refl_trans,
        finSumFinEquiv_apply_left, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
        Equiv.sumComm_apply, Sum.swap_inl, finSumFinEquiv_apply_right, finCongr_apply,
        Fin.cast_natAdd, Fin.val_addNat, Fin.val_castAdd]
      rw [Nat.mod_eq_of_lt (Nat.add_lt_add_right this _)]
    · have := j.isLt
      simp only [finCongr_refl, Equiv.refl_symm, Equiv.trans_refl, Equiv.refl_trans,
        finSumFinEquiv_apply_right, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
        Equiv.sumComm_apply, Sum.swap_inr, finSumFinEquiv_apply_left, finCongr_apply,
        Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
      rw [show m + j + n = j + (m + n) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt
          (Nat.lt_add_left _ this)]
  rw [hrot, map_pow, sign_finRotate, ← pow_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hpar : (m + n - 1) * n = m * n + n * (n - 1) := by
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [show m + (n + 1) - 1 = m + n from Nat.succ_sub_one _]
      ring
    rw [hpar, pow_add, (Nat.even_mul_pred_self n).neg_one_pow, mul_one]

end Combinatorics

namespace Orientation

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {E F : Type*} [AddCommGroup E] [Module R E] [FiniteDimensional R E]
  [AddCommGroup F] [Module R F] [FiniteDimensional R F]

/-- Reversing an orientation twice gives it back. -/
theorem neg_neg_eq {ι : Type*} {V : Type*} [AddCommGroup V] [Module R V]
    (x : Orientation R V ι) : - -x = x :=
  neg_neg x

/-- An orientation is the reverse of another exactly when the other is its reverse. -/
theorem neg_eq_iff {ι : Type*} {V : Type*} [AddCommGroup V] [Module R V]
    {x y : Orientation R V ι} : -x = y ↔ x = -y :=
  ⟨fun h => by rw [← h, neg_neg_eq], fun h => by rw [h, neg_neg_eq]⟩

/-- The opposite of an orientation is the orientation of a basis exactly when the orientation
itself is not. -/
theorem neg_eq_basis_orientation_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*}
    [AddCommGroup V] [Module R V] (b : Basis ι R V) (x : Orientation R V ι) :
    -x = b.orientation ↔ x ≠ b.orientation := by
  rw [b.orientation_ne_iff_eq_neg, neg_eq_iff]

/-- The product orientation when both factors have the orientation of the reference bases, or
both have the opposite one. -/
theorem prod_of_iff {oE : Orientation R E (Fin (finrank R E))}
    {oF : Orientation R F (Fin (finrank R F))}
    (h : oE = (finBasis R E).orientation ↔ oF = (finBasis R F).orientation) :
    Orientation.prod oE oF =
      (((finBasis R E).prod (finBasis R F)).reindex (finSumFinrankEquiv R E F)).orientation := by
  unfold Orientation.prod
  exact if_pos h

/-- The product orientation when exactly one factor has the orientation of its reference
basis. -/
theorem prod_of_not_iff {oE : Orientation R E (Fin (finrank R E))}
    {oF : Orientation R F (Fin (finrank R F))}
    (h : ¬(oE = (finBasis R E).orientation ↔ oF = (finBasis R F).orientation)) :
    Orientation.prod oE oF =
      -(((finBasis R E).prod (finBasis R F)).reindex (finSumFinrankEquiv R E F)).orientation := by
  unfold Orientation.prod
  exact if_neg h

/-- Reversing the first factor reverses the product orientation. -/
theorem prod_neg_left (oE : Orientation R E (Fin (finrank R E)))
    (oF : Orientation R F (Fin (finrank R F))) :
    Orientation.prod (-oE) oF = -Orientation.prod oE oF := by
  by_cases h : (oE = (finBasis R E).orientation ↔ oF = (finBasis R F).orientation)
  · have h' : ¬(-oE = (finBasis R E).orientation ↔ oF = (finBasis R F).orientation) := by
      rw [neg_eq_basis_orientation_iff]
      tauto
    rw [prod_of_iff h, prod_of_not_iff h']
  · have h' : (-oE = (finBasis R E).orientation ↔ oF = (finBasis R F).orientation) := by
      rw [neg_eq_basis_orientation_iff]
      tauto
    rw [prod_of_not_iff h, prod_of_iff h']
    exact (neg_neg_eq _).symm

/-- Reversing the second factor reverses the product orientation. -/
theorem prod_neg_right (oE : Orientation R E (Fin (finrank R E)))
    (oF : Orientation R F (Fin (finrank R F))) :
    Orientation.prod oE (-oF) = -Orientation.prod oE oF := by
  by_cases h : (oE = (finBasis R E).orientation ↔ oF = (finBasis R F).orientation)
  · have h' : ¬(oE = (finBasis R E).orientation ↔ -oF = (finBasis R F).orientation) := by
      rw [neg_eq_basis_orientation_iff]
      tauto
    rw [prod_of_iff h, prod_of_not_iff h']
  · have h' : (oE = (finBasis R E).orientation ↔ -oF = (finBasis R F).orientation) := by
      rw [neg_eq_basis_orientation_iff]
      tauto
    rw [prod_of_not_iff h, prod_of_iff h']
    exact (neg_neg_eq _).symm

/-- Reversing both factors leaves the product orientation unchanged. -/
theorem prod_neg_neg (oE : Orientation R E (Fin (finrank R E)))
    (oF : Orientation R F (Fin (finrank R F))) :
    Orientation.prod (-oE) (-oF) = Orientation.prod oE oF := by
  rw [prod_neg_left, prod_neg_right, neg_neg_eq]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The determinant of one concatenated basis of `E × F` with respect to another is the product
of the determinants on the factors. -/
theorem det_prod_reindex (b B : Basis (Fin (finrank R E)) R E)
    (c C : Basis (Fin (finrank R F)) R F) :
    ((b.prod c).reindex (finSumFinrankEquiv R E F)).det
        ((B.prod C).reindex (finSumFinrankEquiv R E F)) = b.det B * c.det C := by
  set T : E ≃ₗ[R] E := b.equiv B (Equiv.refl _) with hT
  set S : F ≃ₗ[R] F := c.equiv C (Equiv.refl _) with hS
  have hB : (B : Fin (finrank R E) → E) = (T : E →ₗ[R] E) ∘ b := by
    funext i
    simp [hT, Basis.equiv_apply]
  have hC : (C : Fin (finrank R F) → F) = (S : F →ₗ[R] F) ∘ c := by
    funext i
    simp [hS, Basis.equiv_apply]
  have hBC : (((B.prod C).reindex (finSumFinrankEquiv R E F)) : _ → E × F) =
      ((T : E →ₗ[R] E).prodMap (S : F →ₗ[R] F)) ∘
        ((b.prod c).reindex (finSumFinrankEquiv R E F)) := by
    funext k
    simp only [Basis.reindex_apply, Function.comp_apply]
    rcases (finSumFinrankEquiv R E F).symm k with i | j
    · ext <;> simp [hT, Basis.equiv_apply]
    · ext <;> simp [hS, Basis.equiv_apply]
  rw [hBC, Basis.det_comp, Basis.det_self, mul_one, LinearMap.det_prodMap, hB, hC,
    Basis.det_comp, Basis.det_self, mul_one, Basis.det_comp, Basis.det_self, mul_one]

/-- The defining property of the product orientation: a basis of `E` followed by a basis of `F`
has the product of their orientations. In particular the product does not depend on the
reference bases used to define it. -/
theorem prod_basis_orientation (b : Basis (Fin (finrank R E)) R E)
    (c : Basis (Fin (finrank R F)) R F) :
    Orientation.prod b.orientation c.orientation =
      ((b.prod c).reindex (finSumFinrankEquiv R E F)).orientation := by
  have hdet := det_prod_reindex b (finBasis R E) c (finBasis R F)
  have hb : b.det (finBasis R E) ≠ 0 := (b.isUnit_det _).ne_zero
  have hc : c.det (finBasis R F) ≠ 0 := (c.isUnit_det _).ne_zero
  by_cases h : (b.orientation = (finBasis R E).orientation ↔
      c.orientation = (finBasis R F).orientation)
  · rw [prod_of_iff h, eq_comm, Basis.orientation_eq_iff_det_pos, hdet]
    rw [Basis.orientation_eq_iff_det_pos, Basis.orientation_eq_iff_det_pos] at h
    rcases lt_or_gt_of_ne hb with hb' | hb'
    · have hc' : c.det (finBasis R F) < 0 :=
        lt_of_le_of_ne (not_lt.1 fun hpos => absurd (h.2 hpos) (not_lt.2 hb'.le)) hc
      exact mul_pos_of_neg_of_neg hb' hc'
    · exact mul_pos hb' (h.1 hb')
  · rw [prod_of_not_iff h, eq_comm, ← Basis.orientation_ne_iff_eq_neg, Ne,
      Basis.orientation_eq_iff_det_pos, hdet]
    rw [Basis.orientation_eq_iff_det_pos, Basis.orientation_eq_iff_det_pos] at h
    rcases lt_or_gt_of_ne hb with hb' | hb'
    · have hc' : 0 < c.det (finBasis R F) := by
        by_contra hneg
        exact h ⟨fun hpos => absurd hpos (not_lt.2 hb'.le), fun hpos => absurd hpos hneg⟩
      exact not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hb'.le hc'.le)
    · have hc' : ¬ 0 < c.det (finBasis R F) := fun hpos => h ⟨fun _ => hpos, fun _ => hb'⟩
      exact not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hb'.le (not_lt.1 hc'))

/-- Scaling the factors by units scales the product orientation by the product of the units. -/
theorem prod_units_smul (u v : Rˣ) (oE : Orientation R E (Fin (finrank R E)))
    (oF : Orientation R F (Fin (finrank R F))) :
    Orientation.prod (u • oE) (v • oF) = (u * v) • Orientation.prod oE oF := by
  rcases lt_or_gt_of_ne u.ne_zero with hu | hu <;> rcases lt_or_gt_of_ne v.ne_zero with hv | hv
  · rw [Module.Ray.units_smul_of_neg u hu, Module.Ray.units_smul_of_neg v hv, prod_neg_neg,
      Module.Ray.units_smul_of_pos (u * v) (by simpa using mul_pos_of_neg_of_neg hu hv)]
  · rw [Module.Ray.units_smul_of_neg u hu, Module.Ray.units_smul_of_pos v hv, prod_neg_left,
      Module.Ray.units_smul_of_neg (u * v) (by simpa using mul_neg_of_neg_of_pos hu hv)]
  · rw [Module.Ray.units_smul_of_pos u hu, Module.Ray.units_smul_of_neg v hv, prod_neg_right,
      Module.Ray.units_smul_of_neg (u * v) (by simpa using mul_neg_of_pos_of_neg hu hv)]
  · rw [Module.Ray.units_smul_of_pos u hu, Module.Ray.units_smul_of_pos v hv,
      Module.Ray.units_smul_of_pos (u * v) (by simpa using mul_pos hu hv)]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The determinant of a product of two linear automorphisms is the product of the
determinants. -/
theorem det_prodCongr (A : E ≃ₗ[R] E) (A' : F ≃ₗ[R] F) :
    LinearEquiv.det (A.prodCongr A') = LinearEquiv.det A * LinearEquiv.det A' := by
  apply Units.ext
  rw [Units.val_mul, LinearEquiv.coe_det, LinearEquiv.coe_det, LinearEquiv.coe_det,
    LinearEquiv.coe_prodCongr, LinearMap.det_prodMap]

/-- The product orientation is natural for linear automorphisms of the two factors. -/
theorem map_prodCongr_prod (A : E ≃ₗ[R] E) (A' : F ≃ₗ[R] F)
    (oE : Orientation R E (Fin (finrank R E))) (oF : Orientation R F (Fin (finrank R F))) :
    Orientation.map (Fin (finrank R (E × F))) (A.prodCongr A') (Orientation.prod oE oF) =
      Orientation.prod (Orientation.map (Fin (finrank R E)) A oE)
        (Orientation.map (Fin (finrank R F)) A' oF) := by
  rw [Orientation.map_eq_det_inv_smul _ _ (Fintype.card_fin _),
    Orientation.map_eq_det_inv_smul _ _ (Fintype.card_fin _),
    Orientation.map_eq_det_inv_smul _ _ (Fintype.card_fin _), prod_units_smul, det_prodCongr,
    mul_inv]

section Congr

variable {E' F' : Type*} [AddCommGroup E'] [Module R E'] [FiniteDimensional R E']
  [AddCommGroup F'] [Module R F'] [FiniteDimensional R F']

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Transporting a concatenated basis of `E × F` along a product of linear equivalences gives the
concatenation of the transported bases. -/
theorem prod_reindex_map_prodCongr (A : E ≃ₗ[R] E') (A' : F ≃ₗ[R] F')
    (b : Basis (Fin (finrank R E)) R E) (c : Basis (Fin (finrank R F)) R F) :
    (((b.prod c).reindex (finSumFinrankEquiv R E F)).map (A.prodCongr A')).reindex
        (finCongr (A.prodCongr A').finrank_eq) =
      (((b.map A).reindex (finCongr A.finrank_eq)).prod
        ((c.map A').reindex (finCongr A'.finrank_eq))).reindex (finSumFinrankEquiv R E' F') := by
  apply Basis.eq_of_apply_eq
  intro k
  obtain ⟨s, rfl⟩ := (finSumFinrankEquiv R E' F').surjective k
  rw [Basis.reindex_apply, Basis.map_apply, Basis.reindex_apply, Basis.reindex_apply,
    Equiv.symm_apply_apply]
  rcases s with i | j
  · have h : (finSumFinrankEquiv R E F).symm
        ((finCongr (A.prodCongr A').finrank_eq).symm (finSumFinrankEquiv R E' F' (Sum.inl i))) =
        Sum.inl ((finCongr A.finrank_eq).symm i) := by
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      simp [finSumFinrankEquiv]
    rw [h]
    ext <;> simp
  · have h : (finSumFinrankEquiv R E F).symm
        ((finCongr (A.prodCongr A').finrank_eq).symm (finSumFinrankEquiv R E' F' (Sum.inr j))) =
        Sum.inr ((finCongr A'.finrank_eq).symm j) := by
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      simp [finSumFinrankEquiv, A.finrank_eq]
    rw [h]
    ext <;> simp

/-- The product orientation is natural for linear equivalences of the two factors, on
orientations of bases. -/
theorem congr_prodCongr_prod_basis (A : E ≃ₗ[R] E') (A' : F ≃ₗ[R] F')
    (b : Basis (Fin (finrank R E)) R E) (c : Basis (Fin (finrank R F)) R F) :
    Orientation.congr (A.prodCongr A') (Orientation.prod b.orientation c.orientation) =
      Orientation.prod (Orientation.congr A b.orientation)
        (Orientation.congr A' c.orientation) := by
  rw [prod_basis_orientation, congr_basis_orientation, congr_basis_orientation,
    congr_basis_orientation, prod_basis_orientation, prod_reindex_map_prodCongr]

/-- The product orientation is natural for linear equivalences of the two factors. -/
theorem congr_prodCongr_prod (A : E ≃ₗ[R] E') (A' : F ≃ₗ[R] F')
    (oE : Orientation R E (Fin (finrank R E))) (oF : Orientation R F (Fin (finrank R F))) :
    Orientation.congr (A.prodCongr A') (Orientation.prod oE oF) =
      Orientation.prod (Orientation.congr A oE) (Orientation.congr A' oF) := by
  rcases (finBasis R E).orientation_eq_or_eq_neg oE with rfl | rfl <;>
    rcases (finBasis R F).orientation_eq_or_eq_neg oF with rfl | rfl
  · exact congr_prodCongr_prod_basis A A' _ _
  · rw [prod_neg_right, congr_neg, congr_neg, prod_neg_right, congr_prodCongr_prod_basis]
  · rw [prod_neg_left, congr_neg, congr_neg, prod_neg_left, congr_prodCongr_prod_basis]
  · rw [prod_neg_neg, congr_neg, congr_neg, prod_neg_neg, congr_prodCongr_prod_basis]

end Congr

section Swap

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Swapping the factors carries a concatenated basis of `E × F` to the concatenated basis of
`F × E` with its two blocks of indices exchanged. -/
theorem prod_reindex_map_prodComm (b : Basis (Fin (finrank R E)) R E)
    (c : Basis (Fin (finrank R F)) R F) (k : Fin (finrank R (F × E))) :
    ((((b.prod c).reindex (finSumFinrankEquiv R E F)).map (LinearEquiv.prodComm R E F)).reindex
        (finCongr (LinearEquiv.prodComm R E F).finrank_eq)) k =
      ((c.prod b).reindex (finSumFinrankEquiv R F E))
        ((((finCongr (LinearEquiv.prodComm R E F).finrank_eq).symm.trans
          (finSumFinrankEquiv R E F).symm).trans
            ((Equiv.sumComm _ _).trans (finSumFinrankEquiv R F E))) k) := by
  rw [Basis.reindex_apply, Basis.map_apply, Basis.reindex_apply, Basis.reindex_apply]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  rcases (finSumFinrankEquiv R E F).symm
    ((finCongr (LinearEquiv.prodComm R E F).finrank_eq).symm k) with i | j
  · ext <;> simp
  · ext <;> simp

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The determinant of the swapped concatenated basis with respect to the concatenated basis of
the swapped factors is the sign `(-1) ^ (dim E * dim F)`. -/
theorem det_prod_reindex_map_prodComm (b : Basis (Fin (finrank R E)) R E)
    (c : Basis (Fin (finrank R F)) R F) :
    ((c.prod b).reindex (finSumFinrankEquiv R F E)).det
      ((((b.prod c).reindex (finSumFinrankEquiv R E F)).map (LinearEquiv.prodComm R E F)).reindex
        (finCongr (LinearEquiv.prodComm R E F).finrank_eq)) =
      (-1) ^ (finrank R E * finrank R F) := by
  have h : (((((b.prod c).reindex (finSumFinrankEquiv R E F)).map
      (LinearEquiv.prodComm R E F)).reindex
        (finCongr (LinearEquiv.prodComm R E F).finrank_eq)) : _ → F × E) =
      ((c.prod b).reindex (finSumFinrankEquiv R F E)) ∘
        (((finCongr (LinearEquiv.prodComm R E F).finrank_eq).symm.trans
          (finSumFinrankEquiv R E F).symm).trans
            ((Equiv.sumComm _ _).trans (finSumFinrankEquiv R F E))) :=
    funext fun k => prod_reindex_map_prodComm b c k
  rw [h, AlternatingMap.map_perm, Basis.det_self]
  unfold finSumFinrankEquiv
  rw [sign_finSumFinEquiv_sumComm]
  rcases Nat.even_or_odd (finrank R E * finrank R F) with h' | h'
  · rw [h'.neg_one_pow, h'.neg_one_pow, one_smul]
  · rw [h'.neg_one_pow, h'.neg_one_pow, Units.neg_smul, one_smul]

/-- Swapping the factors of a product of even total parity `dim E * dim F` carries the product
orientation to the product orientation, on orientations of bases. -/
theorem congr_prodComm_prod_basis_of_even (h : Even (finrank R E * finrank R F))
    (b : Basis (Fin (finrank R E)) R E) (c : Basis (Fin (finrank R F)) R F) :
    Orientation.congr (LinearEquiv.prodComm R E F)
        (Orientation.prod b.orientation c.orientation) =
      Orientation.prod c.orientation b.orientation := by
  rw [prod_basis_orientation, congr_basis_orientation, prod_basis_orientation, eq_comm,
    Basis.orientation_eq_iff_det_pos, det_prod_reindex_map_prodComm, h.neg_one_pow]
  exact one_pos

/-- Swapping the factors carries the product orientation of `E × F` to the product orientation
of `F × E` when `dim E * dim F` is even. -/
theorem congr_prodComm_prod_of_even (h : Even (finrank R E * finrank R F))
    (oE : Orientation R E (Fin (finrank R E))) (oF : Orientation R F (Fin (finrank R F))) :
    Orientation.congr (LinearEquiv.prodComm R E F) (Orientation.prod oE oF) =
      Orientation.prod oF oE := by
  rcases (finBasis R E).orientation_eq_or_eq_neg oE with rfl | rfl <;>
    rcases (finBasis R F).orientation_eq_or_eq_neg oF with rfl | rfl
  · exact congr_prodComm_prod_basis_of_even h _ _
  · rw [prod_neg_right, congr_neg, prod_neg_left, congr_prodComm_prod_basis_of_even h]
  · rw [prod_neg_left, congr_neg, prod_neg_right, congr_prodComm_prod_basis_of_even h]
  · rw [prod_neg_neg, prod_neg_neg, congr_prodComm_prod_basis_of_even h]

end Swap

end Orientation
