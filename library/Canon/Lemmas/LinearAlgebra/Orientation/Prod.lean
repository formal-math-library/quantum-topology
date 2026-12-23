/-
Lemmas on the product orientation of `E × F`.
-/
import Canon.LinearAlgebra.Orientation.Prod
import Canon.Lemmas.LinearAlgebra.Orientation.Congr
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.GroupTheory.Perm.Fin
import Canon.Lemmas.LinearAlgebra.Orientation.Prod.Basic

/-!
# Lemmas on `Orientation.prod`

The product orientation is characterised by its value on bases and by its behaviour under
reversal; it is natural for linear equivalences of the factors, associative, and exchanging the
factors changes it by the sign `(-1) ^ (dim E * dim F)`.
-/

open Module

noncomputable section

section Combinatorics

end Combinatorics

namespace Orientation

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {E F : Type*} [AddCommGroup E] [Module R E] [FiniteDimensional R E]
  [AddCommGroup F] [Module R F] [FiniteDimensional R F]

/-- The line `R`, oriented so that `1` is positive, has as product with itself the plane `R × R`
oriented so that the basis `(1, 0)`, `(0, 1)` is positive. -/
theorem prod_singleton_orientation :
    Orientation.prod
        ((Basis.singleton (Fin 1) R).reindex (finCongr (finrank_self R).symm)).orientation
        ((Basis.singleton (Fin 1) R).reindex (finCongr (finrank_self R).symm)).orientation =
      ((Basis.finTwoProd R).reindex
        (finCongr (show 2 = finrank R (R × R) by simp))).orientation := by
  rw [prod_basis_orientation]
  congr 1
  apply Basis.eq_of_apply_eq
  intro k
  obtain ⟨s, rfl⟩ := (finSumFinrankEquiv R R R).surjective k
  rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.reindex_apply]
  rcases s with i | j
  · have h : (finCongr (show 2 = finrank R (R × R) by simp)).symm
        (finSumFinrankEquiv R R R (Sum.inl i)) = 0 := by
      apply Fin.ext
      have := i.isLt
      simp [finSumFinrankEquiv] at this ⊢
      omega
    rw [h, Basis.finTwoProd_zero]
    simp
  · have h : (finCongr (show 2 = finrank R (R × R) by simp)).symm
        (finSumFinrankEquiv R R R (Sum.inr j)) = 1 := by
      apply Fin.ext
      have := j.isLt
      simp [finSumFinrankEquiv] at this ⊢
      omega
    rw [h, Basis.finTwoProd_one]
    simp

section Congr

variable {E' F' : Type*} [AddCommGroup E'] [Module R E'] [FiniteDimensional R E']
  [AddCommGroup F'] [Module R F'] [FiniteDimensional R F']

end Congr

section Swap

/-- Swapping the factors of a product of odd total parity `dim E * dim F` carries the product
orientation to the opposite of the product orientation, on orientations of bases. -/
theorem congr_prodComm_prod_basis_of_odd (h : Odd (finrank R E * finrank R F))
    (b : Basis (Fin (finrank R E)) R E) (c : Basis (Fin (finrank R F)) R F) :
    Orientation.congr (LinearEquiv.prodComm R E F)
        (Orientation.prod b.orientation c.orientation) =
      -Orientation.prod c.orientation b.orientation := by
  rw [prod_basis_orientation, congr_basis_orientation, prod_basis_orientation,
    ← Basis.orientation_ne_iff_eq_neg, ne_comm, Ne, Basis.orientation_eq_iff_det_pos,
    det_prod_reindex_map_prodComm, h.neg_one_pow]
  exact not_lt.2 (neg_nonpos.2 zero_le_one)

/-- Swapping the factors carries the product orientation of `E × F` to the opposite of the
product orientation of `F × E` when `dim E * dim F` is odd. -/
theorem congr_prodComm_prod_of_odd (h : Odd (finrank R E * finrank R F))
    (oE : Orientation R E (Fin (finrank R E))) (oF : Orientation R F (Fin (finrank R F))) :
    Orientation.congr (LinearEquiv.prodComm R E F) (Orientation.prod oE oF) =
      -Orientation.prod oF oE := by
  rcases (finBasis R E).orientation_eq_or_eq_neg oE with rfl | rfl <;>
    rcases (finBasis R F).orientation_eq_or_eq_neg oF with rfl | rfl
  · exact congr_prodComm_prod_basis_of_odd h _ _
  · rw [prod_neg_right, congr_neg, prod_neg_left, congr_prodComm_prod_basis_of_odd h]
  · rw [prod_neg_left, congr_neg, prod_neg_right, congr_prodComm_prod_basis_of_odd h]
  · rw [prod_neg_neg, prod_neg_neg, congr_prodComm_prod_basis_of_odd h]

end Swap

section Assoc

variable {G : Type*} [AddCommGroup G] [Module R G] [FiniteDimensional R G]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Reassociating the factors carries the concatenation of (a concatenated basis of `E × F`) and
a basis of `G` to the concatenation of the basis of `E` and (the concatenated basis of
`F × G`). -/
theorem prod_reindex_map_prodAssoc (b : Basis (Fin (finrank R E)) R E)
    (c : Basis (Fin (finrank R F)) R F) (d : Basis (Fin (finrank R G)) R G) :
    (((((b.prod c).reindex (finSumFinrankEquiv R E F)).prod d).reindex
        (finSumFinrankEquiv R (E × F) G)).map (LinearEquiv.prodAssoc R E F G)).reindex
          (finCongr (LinearEquiv.prodAssoc R E F G).finrank_eq) =
      (b.prod ((c.prod d).reindex (finSumFinrankEquiv R F G))).reindex
        (finSumFinrankEquiv R E (F × G)) := by
  apply Basis.eq_of_apply_eq
  intro k
  obtain ⟨s, rfl⟩ := (finSumFinrankEquiv R E (F × G)).surjective k
  rw [Basis.reindex_apply, Basis.map_apply, Basis.reindex_apply, Basis.reindex_apply,
    Equiv.symm_apply_apply]
  rcases s with i | t
  · have h : (finSumFinrankEquiv R (E × F) G).symm
        ((finCongr (LinearEquiv.prodAssoc R E F G).finrank_eq).symm
          (finSumFinrankEquiv R E (F × G) (Sum.inl i))) =
        Sum.inl (finSumFinrankEquiv R E F (Sum.inl i)) := by
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      simp [finSumFinrankEquiv]
    rw [h]
    ext <;> simp
  · obtain ⟨s', rfl⟩ := (finSumFinrankEquiv R F G).surjective t
    rcases s' with j | l
    · have h : (finSumFinrankEquiv R (E × F) G).symm
          ((finCongr (LinearEquiv.prodAssoc R E F G).finrank_eq).symm
            (finSumFinrankEquiv R E (F × G) (Sum.inr (finSumFinrankEquiv R F G (Sum.inl j))))) =
          Sum.inl (finSumFinrankEquiv R E F (Sum.inr j)) := by
        rw [Equiv.symm_apply_eq]
        apply Fin.ext
        simp [finSumFinrankEquiv]
      rw [h]
      ext <;> simp
    · have h : (finSumFinrankEquiv R (E × F) G).symm
          ((finCongr (LinearEquiv.prodAssoc R E F G).finrank_eq).symm
            (finSumFinrankEquiv R E (F × G) (Sum.inr (finSumFinrankEquiv R F G (Sum.inr l))))) =
          Sum.inr l := by
        rw [Equiv.symm_apply_eq]
        apply Fin.ext
        simp [finSumFinrankEquiv, Nat.add_assoc]
      rw [h]
      ext <;> simp

/-- The product orientation is associative, on orientations of bases. -/
theorem congr_prodAssoc_prod_basis (b : Basis (Fin (finrank R E)) R E)
    (c : Basis (Fin (finrank R F)) R F) (d : Basis (Fin (finrank R G)) R G) :
    Orientation.congr (LinearEquiv.prodAssoc R E F G)
        (Orientation.prod (Orientation.prod b.orientation c.orientation) d.orientation) =
      Orientation.prod b.orientation (Orientation.prod c.orientation d.orientation) := by
  rw [prod_basis_orientation, prod_basis_orientation, congr_basis_orientation,
    prod_basis_orientation, prod_basis_orientation, prod_reindex_map_prodAssoc]

/-- The product orientation is associative: reassociating `(E × F) × G` as `E × (F × G)` carries
the product of (the product of `oE` and `oF`) and `oG` to the product of `oE` and (the product of
`oF` and `oG`). -/
theorem congr_prodAssoc_prod (oE : Orientation R E (Fin (finrank R E)))
    (oF : Orientation R F (Fin (finrank R F))) (oG : Orientation R G (Fin (finrank R G))) :
    Orientation.congr (LinearEquiv.prodAssoc R E F G)
        (Orientation.prod (Orientation.prod oE oF) oG) =
      Orientation.prod oE (Orientation.prod oF oG) := by
  rcases (finBasis R E).orientation_eq_or_eq_neg oE with rfl | rfl <;>
    rcases (finBasis R F).orientation_eq_or_eq_neg oF with rfl | rfl <;>
    rcases (finBasis R G).orientation_eq_or_eq_neg oG with rfl | rfl <;>
    simp only [prod_neg_left, prod_neg_right, congr_neg, neg_neg_eq,
      congr_prodAssoc_prod_basis]

end Assoc

end Orientation
