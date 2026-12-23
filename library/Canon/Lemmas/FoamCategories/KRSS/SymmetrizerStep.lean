import Canon.Lemmas.FoamCategories.KRSS.KerLast
import Canon.Lemmas.Soergel.Symmetrizer.Interface
import Canon.Lemmas.Soergel.Symmetrizer.KeyLemma
import Canon.Lemmas.Soergel.Symmetrizer.SelfExt

/-!
# The invariants of a grown symmetrizer

Let `K` kill the bimodules of the crossings of its `m + 1` strands from the left, and let `C` be
a cone `q Y K[y] → X K[y]` as in the growth of a symmetrizer. The invariants of the new variable
on the source are contractible and those on the target are a shift of `K`, so the invariants of
`C` are a shift of `K`.

## Main results

* `FoamCat.htpyEquiv_kerLast_of_isCone`: the invariants of the cone.
-/

noncomputable section

namespace FoamCat

open Soergel Soergel.BimoduleComplex Soergel.Symmetrizer

variable {k : Type} [CommRing k]

/-- The invariants of the last variable commute with the action of a word in the crossings of the
old strands. -/
theorem htpyEquiv_kerLast_wordTensor {n : ℕ} :
    ∀ (u : List (ℕ × Bool)), (∀ x ∈ u, x.1 < n - 1) → ∀ Z : BimoduleComplex k (n + 1),
      HtpyEquiv (wordTensor (word (n + 1) u) Z).kerLast (wordTensor (word n u) Z.kerLast)
  | [], _, _ => HtpyEquiv.refl _
  | (i, e) :: u, h, Z => by
    have hi : i < n - 1 := h _ List.mem_cons_self
    rw [word_cons_of_lt n i e u hi, word_cons_of_lt (n + 1) i e u (by omega)]
    have ih := htpyEquiv_kerLast_wordTensor u (fun x hx => h x (List.mem_cons_of_mem _ hx)) Z
    cases e
    · exact (htpyEquiv_kerLast_negativeEH_tensor ⟨i, hi⟩ ⟨i, by omega⟩ rfl _).trans
        ((HtpyEquiv.refl _).tensor ih)
    · exact (htpyEquiv_kerLast_positiveEH_tensor ⟨i, hi⟩ ⟨i, by omega⟩ rfl _).trans
        ((HtpyEquiv.refl _).tensor ih)

variable {m : ℕ}

theorem rising_succ_lastCrossing (e : Bool) :
    rising (m + 2) 0 (m + 1) e = word (m + 2) (risingNat 0 m e) ++ [(lastCrossing m, e)] := by
  rw [rising_succ (m + 2) 0 m e (by omega), word_risingNat]
  exact congrArg (fun x => rising (m + 2) 0 m e ++ [(x, e)]) (Fin.ext (Nat.zero_add m))

/-- The invariants of the new variable on the two ends of the growth cone. -/
theorem htpyEquiv_kerLast_wordTensor_extend (K : BimoduleComplex k (m + 1)) (e : Bool) :
    HtpyEquiv ((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) e)).tensor K.extend).kerLast
      (wordTensor (word (m + 1) (risingNat 0 m e))
        ((letterEH k (m + 2) (lastCrossing m, e)).tensor K.extend).kerLast) := by
  refine (htpyEquiv_kerLast (htpyEquiv_wordTensor K.extend _).symm).trans ?_
  rw [rising_succ_lastCrossing, wordTensor_append]
  refine htpyEquiv_kerLast_wordTensor (risingNat 0 m e) (fun x hx => ?_) _
  simp only [risingNat, List.mem_map, List.mem_range] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  omega

/-- The invariants of the new variable on the source of the growth cone are contractible. -/
theorem contractible_kerLast_source (K : BimoduleComplex k (m + 1)) :
    Contractible
      ((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) false)).tensor K.extend).kerLast := by
  refine Contractible.of_htpyEquiv (htpyEquiv_kerLast_wordTensor_extend K false).symm ?_
  have h : Contractible ((letterEH k (m + 2) (lastCrossing m, false)).tensor K.extend).kerLast :=
    Contractible.of_htpyEquiv
      (htpyEquiv_kerLast (negativeEH_tensor k (m + 2) (lastCrossing m) K.extend)).symm
      (contractible_kerLast_Fm_extend K)
  exact Contractible.of_nullHom
    ((nullHom_wordTensor_iff _).mpr (h.nullHom_left _ 0 0))

/-- The invariants of the new variable on the target of the growth cone are a shift of `K`. -/
theorem htpyEquiv_kerLast_target (K : BimoduleComplex k (m + 1))
    (hK : ∀ i : Fin (m + 1 - 1), Contractible ((soergel k (m + 1) i).tensor K)) :
    HtpyEquiv ((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) true)).tensor K.extend).kerLast
      (K.shift (-(m + 1)) (m + 1)) := by
  refine (htpyEquiv_kerLast_wordTensor_extend K true).trans ?_
  have h : HtpyEquiv ((letterEH k (m + 2) (lastCrossing m, true)).tensor K.extend).kerLast
      (K.shift (-1) 1) :=
    (htpyEquiv_kerLast (positiveEH_tensor k (m + 2) (lastCrossing m) K.extend)).trans
      (HtpyEquiv.kerLast_Fp_extend K)
  refine (Soergel.HtpyEquiv.wordTensor _ h).trans ((htpyEquiv_wordTensor_shift _ _ _ _).trans ?_)
  refine ((htpyEquiv_wordTensor_of_contractible fun x _ => hK x.1).shift _ _).trans
    (HtpyEquiv.shift_shift K _ _ _ _ ?_ ?_)
  · simp only [word_risingNat, wordExp_rising (m + 1) 0 m true (by omega), if_true]
    ring
  · simp only [word_risingNat, wordExp_rising (m + 1) 0 m true (by omega), if_true]

/-- The invariants of the new variable on a normalised growth cone are a shift of `K`. -/
theorem htpyEquiv_kerLast_of_isCone (K : BimoduleComplex k (m + 1))
    (hK : ∀ i : Fin (m + 1 - 1), Contractible ((soergel k (m + 1) i).tensor K))
    (C : BimoduleComplex k (m + 2)) (a b : ℤ)
    (hC : IsCone (C.shift a b)
      (((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) false)).tensor K.extend).shift 2 0)
      ((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) true)).tensor K.extend)) :
    HtpyEquiv C.kerLast (K.shift (-(m + 1) - a) ((m : ℤ) + 1 - b)) := by
  set S := ((rouquierEH k (m + 2) (rising (m + 2) 0 (m + 1) false)).tensor K.extend)
  obtain ⟨φ, e⟩ := hC
  have h1 : Contractible ((S.shift 2 0).shift 0 (-1)).kerLast := by
    have h2 : Contractible (S.shift 2 0).kerLast :=
      Contractible.of_htpyEquiv (htpyEquiv_kerLast_shift S 2 0).symm
        ((contractible_kerLast_source K).shift 2 0)
    exact Contractible.of_htpyEquiv (htpyEquiv_kerLast_shift (S.shift 2 0) 0 (-1)).symm
      (h2.shift 0 (-1))
  have h3 := ((htpyEquiv_kerLast e).trans (htpyEquiv_kerLast_twist φ)).trans
    (HtpyEquiv.twist_of_contractible_left (twistMapKerLast φ) h1)
  have h4 : HtpyEquiv (C.kerLast.shift a b) (K.shift (-(m + 1)) (m + 1)) :=
    ((htpyEquiv_kerLast_shift C a b).symm.trans h3).trans (htpyEquiv_kerLast_target K hK)
  have h5 : HtpyEquiv ((C.kerLast.shift a b).shift (-a) (-b)) C.kerLast :=
    (HtpyEquiv.shift_shift C.kerLast a b (-a) (-b) (e := 0) (f := 0) (by ring) (by ring)).trans
      (HtpyEquiv.shift_zero _)
  exact (h5.symm.trans (h4.shift (-a) (-b))).trans
    (HtpyEquiv.shift_shift K _ _ _ _ (by ring) (by ring))

end FoamCat
