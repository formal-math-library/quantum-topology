/-
The recursion of the finite symmetrizers, as Elias and Hogancamp print it.
-/
import Canon.KnotsQuivers.SymmetrizerFamily
import Canon.Lemmas.Soergel.Symmetrizer.ConeCalculus
import Canon.Lemmas.Soergel.Symmetrizer.SelfExt

/-!
# The recursion of the symmetrizers through a Jucys-Murphy braid

`KnotsQuivers.IsSymmetrizerFamily` asks the recursion of Remark 2.20 of Elias and Hogancamp.
Their Proposition 2.18 has it before the rotation: `K_(l+1)` is the cone of a map from `q K_l` to
`K_l` with the last strand led once around all others. For complexes that kill the bimodules of
all crossings the two recursions are equivalent.

* `KnotsQuivers.isSymmetrizerFamily_iff_isCone_loop`: the families are those of Proposition 2.18.
-/

noncomputable section

namespace KnotsQuivers

open Soergel Soergel.BimoduleComplex Soergel.Symmetrizer

variable {k : Type} [CommRing k]

/-- The word of `σ_0⁻¹ ⋯ σ_(l-1)⁻¹` is the inverse of that of `σ_(l-1) ⋯ σ_0`. -/
theorem invRev_falling (n a l : ℕ) :
    FreeGroup.invRev (falling n a l true) = rising n a l false := by
  rw [FreeGroup.invRev, falling, ← List.map_reverse, List.reverse_reverse, rising, rising,
    List.map_filterMap]
  refine List.filterMap_congr fun j _ => ?_
  split <;> rfl

variable {n : ℕ} {M : BimoduleComplex k n}

/-- The complex of a braid word commutes with shifts of the complex that it acts on. -/
theorem htpyEquiv_rouquierEH_tensor_shift (w : List (Fin (n - 1) × Bool)) (a b : ℤ) :
    HtpyEquiv ((rouquierEH k n w).tensor (M.shift a b))
      (((rouquierEH k n w).tensor M).shift a b) :=
  (htpyEquiv_wordTensor _ w).symm.trans
    ((htpyEquiv_wordTensor_shift _ w a b).trans ((htpyEquiv_wordTensor _ w).shift a b))

/-- The complex of a product of two braid words acts by that of the second word and then by that of
the first. -/
theorem htpyEquiv_rouquierEH_append_tensor (u v : List (Fin (n - 1) × Bool)) :
    HtpyEquiv ((rouquierEH k n (u ++ v)).tensor M)
      ((rouquierEH k n u).tensor ((rouquierEH k n v).tensor M)) := by
  refine (htpyEquiv_wordTensor _ (u ++ v)).symm.trans ?_
  rw [wordTensor_append]
  exact (htpyEquiv_wordTensor _ u).trans ((HtpyEquiv.refl _).tensor (htpyEquiv_wordTensor _ v))

/-- The complex of a braid word undoes that of the inverse word. -/
theorem htpyEquiv_rouquierEH_invRev_tensor (w : List (Fin (n - 1) × Bool)) :
    HtpyEquiv ((rouquierEH k n w).tensor ((rouquierEH k n (FreeGroup.invRev w)).tensor M)) M :=
  (((htpyEquiv_wordTensor _ w).trans
    ((HtpyEquiv.refl _).tensor (htpyEquiv_wordTensor _ (FreeGroup.invRev w)))).symm).trans
      (htpyEquiv_wordTensor_invRev_right _ w)

/-- **The symmetrizers of Proposition 2.18.** The families of finite symmetrizers are those with
`K 1` the regular bimodule, whose members kill the bimodules of all crossings, and for which
`K (l + 1)` is, for every `l ≥ 1`, the mapping cone of a chain map from `q (K l)[y]` to the complex
of the braid `σ_(l-1) ⋯ σ_0 σ_0 ⋯ σ_(l-1)`, the last strand led around all others, acting on
`(K l)[y]`. -/
theorem isSymmetrizerFamily_iff_isCone_loop {K : (l : ℕ) → BimoduleComplex k l} :
    IsSymmetrizerFamily K ↔ HtpyEquiv (K 1) (regular k 1) ∧
      (∀ l (i : Fin (l - 1)), Contractible ((soergel k l i).tensor (K l)) ∧
        Contractible ((K l).tensor (soergel k l i))) ∧
      ∀ l : ℕ, 1 ≤ l → IsCone (K (l + 1)) ((K l).extend.shift 2 0)
        ((rouquierEH k (l + 1) (falling (l + 1) 0 l true ++ rising (l + 1) 0 l true)).tensor
          (K l).extend) := by
  refine and_congr_right fun _ => and_congr_right fun hK => forall_congr' fun l =>
    forall_congr' fun _ => ?_
  have hN : rising (l + 1) 0 l false = FreeGroup.invRev (falling (l + 1) 0 l true) :=
    (invRev_falling (l + 1) 0 l).symm
  have habs : HtpyEquiv ((rouquierEH k (l + 1) (rising (l + 1) 0 l false)).tensor (K (l + 1)))
      ((K (l + 1)).shift l (-l)) := by
    have h := (htpyEquiv_wordTensor _ (rising (l + 1) 0 l false)).symm.trans
      (htpyEquiv_wordTensor_of_contractible fun x _ => (hK (l + 1) x.1).1)
    rwa [wordExp_rising _ _ _ _ (by omega), if_neg Bool.false_ne_true, neg_neg] at h
  constructor
  · intro h
    have e : HtpyEquiv (K (l + 1)) ((rouquierEH k (l + 1) (falling (l + 1) 0 l true)).tensor
        ((K (l + 1)).shift l (-l))) := by
      refine HtpyEquiv.symm (((HtpyEquiv.refl _).tensor habs.symm).trans ?_)
      rw [hN]
      exact htpyEquiv_rouquierEH_invRev_tensor _
    refine ((h.tensorLeft (rouquierEH k (l + 1) (falling (l + 1) 0 l true))).congr
      ((htpyEquiv_rouquierEH_tensor_shift _ 2 0).trans (HtpyEquiv.shift ?_ 2 0))
      (htpyEquiv_rouquierEH_append_tensor _ _).symm).of_htpyEquiv e
    rw [hN]
    exact htpyEquiv_rouquierEH_invRev_tensor _
  · intro h
    refine ((h.tensorLeft (rouquierEH k (l + 1) (rising (l + 1) 0 l false))).congr
      (htpyEquiv_rouquierEH_tensor_shift _ 2 0) ?_).of_htpyEquiv habs.symm
    refine ((HtpyEquiv.refl _).tensor (htpyEquiv_rouquierEH_append_tensor _ _)).trans ?_
    have e := htpyEquiv_rouquierEH_invRev_tensor (k := k)
      (M := (rouquierEH k (l + 1) (rising (l + 1) 0 l true)).tensor (K l).extend)
      (FreeGroup.invRev (falling (l + 1) 0 l true))
    rwa [FreeGroup.invRev_invRev, ← hN] at e

end KnotsQuivers
