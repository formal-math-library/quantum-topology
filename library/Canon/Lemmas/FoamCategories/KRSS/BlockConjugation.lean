/-
Conjugation by braids that fix the base block.
-/
import Canon.Lemmas.FoamCategories.KRSS.BlockTrace
import Canon.Lemmas.FoamCategories.KRSS.CableBraid
import Canon.Lemmas.Soergel.Symmetrizer.BlockCalculus
import Canon.Lemmas.Soergel.Symmetrizer.Interchange
import Canon.Lemmas.Soergel.RightFreeCrossing

/-!
# Conjugation away from the base block

The reduced coloured homology of a word does not change when the word is conjugated by a word
none of whose crossings involves the first strand, whatever the family of symmetrizers.

## Main results

* `FoamCat.nonempty_reducedBlockHomology_conj_extendTo`: for any word on the strands.
* `FoamCat.reducedBlockHomology_equiv_of_conj`.
-/

noncomputable section

namespace FoamCat

open Soergel Soergel.BimoduleComplex KnotsQuivers Braid Braid.BraidGroup

variable {n r : ℕ}

/-- The cable of a word that avoids the first strand avoids the first block. -/
theorem le_of_mem_cableWord {v : List (Fin (n - 1) × Bool)} (hv : ∀ x ∈ v, 1 ≤ x.1.val)
    {y : Fin (n * r - 1) × Bool} (hy : y ∈ cableWord r v) : r ≤ y.1.val := by
  obtain ⟨x, hx, hy⟩ := List.mem_flatMap.mp hy
  have key : ∀ y ∈ cableLetter r n x.1, r ≤ y.1.val := fun y hy => by
    simp only [cableLetter, List.mem_flatMap, List.mem_map] at hy
    obtain ⟨a, -, b, -, rfl⟩ := hy
    exact le_add_right (le_add_right (Nat.le_mul_of_pos_left r (hv x hx)))
  split at hy
  · exact key y hy
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact key z (List.mem_reverse.mp hz)

/-- A word in the generators of the added strands commutes with an extended complex. -/
theorem mk_mem_commutingBraids_extendTo {k : Type} [CommRing k] {l N : ℕ}
    (M : BimoduleComplex k l) (hN : l ≤ N) :
    ∀ w : List (Fin (N - 1) × Bool), (∀ x ∈ w, l ≤ x.1.val) →
      BraidGroup.mk N (FreeGroup.mk w) ∈ commutingBraids (M.extendTo N)
  | [], _ => by
    rw [← FreeGroup.one_eq_mk, map_one]
    exact one_mem _
  | (i, b) :: w, h => by
    rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul]
    refine mul_mem ?_ (mk_mem_commutingBraids_extendTo M hN w
      fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hi := σNat_mem_commutingBraids_extendTo M hN i.val (h (i, b) List.mem_cons_self)
    rw [σNat_val] at hi
    cases b
    · exact inv_mem hi
    · exact hi

/-- The cable of an inverse word is an inverse of the cable. -/
theorem mk_cableWord_invRev (v : List (Fin (n - 1) × Bool)) :
    BraidGroup.mk (n * r) (FreeGroup.mk (cableWord r (FreeGroup.invRev v))) =
      (BraidGroup.mk (n * r) (FreeGroup.mk (cableWord r v)))⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← map_mul, FreeGroup.mul_mk, cableWord, cableWord, ← List.flatMap_append]
  refine (mk_cableWord_eq_of_mk_eq (w' := []) ?_).trans (map_one _)
  rw [← FreeGroup.mul_mk, map_mul, ← FreeGroup.inv_mk, map_inv, mul_inv_cancel]
  exact (map_one _).symm

/-- **Conjugation by the added strands.** For a complex on the first `r` strands, conjugating
a word by one in the crossings of the other strands does not change the reduced homology at the
block of the `r` strands. -/
theorem nonempty_reducedBlockHomology_conj_extendTo {N : ℕ} (hr : 1 ≤ r)
    {L : BimoduleComplex ℚ r} (hL : L.RightFree) (hrN : r ≤ N)
    (g u : List (Fin (N - 1) × Bool)) (hg : ∀ x ∈ g, r ≤ x.1.val) (a j b : ℤ) :
    Nonempty (ReducedBlockHomology
        ((rouquierEH ℚ N (g ++ u ++ FreeGroup.invRev g)).tensor (L.extendTo N)) r a j b ≃ₗ[ℚ]
      ReducedBlockHomology ((rouquierEH ℚ N u).tensor (L.extendTo N)) r a j b) := by
  let e : Fin r ⊕ Fin (N - r) ≃ Fin (N) :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hrN))
  have hval : ∀ q, (e (Sum.inr q)).val = r + q.val := fun q => rfl
  obtain ⟨A', A, hA', hA, ⟨E⟩⟩ := exists_variableExtension_rouquierEH (k := ℚ) e g
    fun y hy => by
      have h := hg y hy
      refine ⟨⟨y.1.val - r, by omega⟩, ⟨y.1.val + 1 - r, by omega⟩, Fin.ext ?_, Fin.ext ?_⟩
      · show y.1.val = r + (y.1.val - r)
        omega
      · show y.1.val + 1 = r + (y.1.val + 1 - r)
        omega
  set S := L.extendTo (N)
  set F := fun u : List (Fin (N - 1) × Bool) => rouquierEH ℚ (N) u
  set cv := g
  set cw := u
  set cu := FreeGroup.invRev g
  have hcu : BraidGroup.mk N (FreeGroup.mk cu) = (BraidGroup.mk N (FreeGroup.mk cv))⁻¹ := by
    rw [← map_inv, FreeGroup.inv_mk]
  have hcomm : HtpyEquiv ((F cu).tensor S) (S.tensor (F cu)) := by
    have h := mem_commutingBraids.mp
      (inv_mem (mk_mem_commutingBraids_extendTo L hrN cv hg))
    have he := htpyEquiv_rouquierBraid_of_mk_eq (k := ℚ) hcu
    exact ((he.symm.tensor (HtpyEquiv.refl S)).trans h).trans ((HtpyEquiv.refl S).tensor he)
  have hcancel : HtpyEquiv ((F cu).tensor (F cv)) (regular ℚ (N)) :=
    (htpyEquiv_rouquierEH_append cu cv).symm.trans
      (rouquierEH_htpyEquiv_of_mk_eq ℚ (N) _ [] (by
        rw [← FreeGroup.mul_mk, map_mul, hcu, inv_mul_cancel, ← FreeGroup.one_eq_mk, map_one]))
  set M := ((F cw).tensor S).tensor (F cu)
  have hM : M.RightFree :=
    ((rightFree_rouquierEH cw).tensor (hL.extendTo hrN)).tensor (rightFree_rouquierEH cu)
  have hleft : HtpyEquiv ((F (cv ++ cw ++ cu)).tensor S) (A.tensor M) := by
    refine ((((htpyEquiv_rouquierEH_append (cv ++ cw) cu).trans
      ((htpyEquiv_rouquierEH_append cv cw).tensor (HtpyEquiv.refl _))).tensor
        (HtpyEquiv.refl S)).trans ((HtpyEquiv.assoc _ _ _).trans
          ((HtpyEquiv.refl _).tensor hcomm))).trans ?_
    exact ((HtpyEquiv.assoc _ _ _).trans ((HtpyEquiv.refl _).tensor
      (HtpyEquiv.assoc _ _ _).symm)).trans (hA.tensor (HtpyEquiv.refl M))
  have hright : HtpyEquiv (M.tensor A) ((F cw).tensor S) :=
    ((HtpyEquiv.refl M).tensor hA.symm).trans ((HtpyEquiv.assoc _ _ _).trans
      (((HtpyEquiv.refl _).tensor hcancel).trans (HtpyEquiv.rightUnit _)))
  obtain ⟨e₂⟩ := nonempty_reducedBlockHomology_equiv hleft r a j b
  obtain ⟨e₄⟩ := nonempty_reducedBlockHomology_equiv hright r a j b
  obtain ⟨e₃⟩ := E.nonempty_reducedBlockHomology_tensor_comm hA' hM
    (fun p q h => Fin.lt_def.mpr (by rw [hval, hval]; exact Nat.add_lt_add_left h r)) hr
    (Finset.ext fun i => by
      simp only [outsideBlock, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.trans_apply, Function.Embedding.inr_apply, Equiv.coe_toEmbedding]
      refine ⟨fun hi => ⟨⟨i.val - r, by omega⟩, Fin.ext ?_⟩, ?_⟩
      · rw [hval]
        show r + (i.val - r) = i.val
        omega
      · rintro ⟨q, rfl⟩
        rw [hval]
        omega)
    a j b
  exact ⟨e₂.trans (e₃.trans e₄)⟩

/-- **Conjugation away from the base block.** Conjugating a word by one that avoids the first
strand does not change the reduced coloured homology in any tridegree. -/
theorem reducedBlockHomology_equiv_of_conj (hr : 1 ≤ r) {K : (l : ℕ) → BimoduleComplex ℚ l}
    (hK : IsSymmetrizerFamily K) (v w : List (Fin (n - 1) × Bool)) (hv : ∀ x ∈ v, 1 ≤ x.1.val)
    (a j b : ℤ) :
    Nonempty (ReducedBlockHomology (colouredComplex K r (v ++ w ++ FreeGroup.invRev v)) r a j b
      ≃ₗ[ℚ] ReducedBlockHomology (colouredComplex K r w) r a j b) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain rfl : v = [] := List.eq_nil_iff_forall_not_mem.mpr fun x => x.1.elim0
    obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.mpr fun x => x.1.elim0
    exact ⟨LinearEquiv.refl ℚ _⟩
  obtain ⟨K', hK', hfree⟩ := exists_isSymmetrizerFamily ℚ
  obtain ⟨e₁⟩ := reducedBlockHomology_equiv_of_isSymmetrizerFamily hK hK' hr hn
    (v ++ w ++ FreeGroup.invRev v) a j b
  obtain ⟨e₅⟩ := reducedBlockHomology_equiv_of_isSymmetrizerFamily hK' hK hr hn w a j b
  obtain ⟨e₂⟩ := nonempty_reducedBlockHomology_equiv ((rouquierEH_htpyEquiv_of_mk_eq ℚ (n * r)
    (cableWord r (v ++ w ++ FreeGroup.invRev v))
    (cableWord r v ++ cableWord r w ++ FreeGroup.invRev (cableWord r v)) (by
      simp only [cableWord, List.flatMap_append, ← FreeGroup.mul_mk, map_mul]
      simp only [← cableWord.eq_1, mk_cableWord_invRev, ← map_inv, FreeGroup.inv_mk])).tensor
        (HtpyEquiv.refl ((K' r).extendTo (n * r)))) r a j b
  obtain ⟨e₃⟩ := nonempty_reducedBlockHomology_conj_extendTo hr (hfree r)
    (Nat.le_mul_of_pos_left r hn) (cableWord r v) (cableWord r w)
    (fun y => le_of_mem_cableWord hv) a j b
  exact ⟨e₁.trans (e₂.trans (e₃.trans e₅))⟩

end FoamCat

end
