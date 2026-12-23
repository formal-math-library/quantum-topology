import Canon.Lemmas.Braid.CableGen
import Canon.KnotsQuivers.CabledWord
import Canon.Lemmas.FoamCategories.KRSS.BlockInvariance

/-!
# The cable depends only on the braid

The crossings of adjacent blocks satisfy the braid relations, so words of the same braid have
cables of the same braid, and by Rouquier's theorem the same reduced coloured homology.

## Main results

* `FoamCat.mk_cableWord_eq_of_mk_eq`.
* `FoamCat.reducedBlockHomology_equiv_of_mk_eq`.
-/

noncomputable section

namespace FoamCat

open KnotsQuivers ArtinFamily Braid Braid.BraidGroup

variable {r n : ℕ}

/-- The crossing of two blocks, as a product of members of the family of Artin generators. -/
theorem mk_cableLetter (i : Fin (n - 1)) :
    BraidGroup.mk (n * r) (FreeGroup.mk (cableLetter r n i)) =
      cableGen (σNat (n * r)) r i.val := by
  have hword : ∀ L : List (Fin (n * r - 1)),
      BraidGroup.mk (n * r) (FreeGroup.mk (L.map fun x => (x, true))) = (L.map σ).prod := fun L => by
    induction L with
    | nil => exact map_one _
    | cons x L ih =>
      rw [List.map_cons, ← List.singleton_append, ← FreeGroup.mul_mk, map_mul, ih, List.map_cons,
        List.prod_cons]
      rfl
  have hle : (i.val + 2) * r ≤ n * r := Nat.mul_le_mul_right r (by omega)
  rw [Nat.add_mul, Nat.two_mul] at hle
  rw [show cableLetter r n i = ((List.finRange r).flatMap fun a => (List.finRange r).reverse.map
    fun b => (⟨i.val * r + a.val + b.val, by omega⟩ : Fin (n * r - 1))).map fun x => (x, true) by
      simp [cableLetter, List.map_flatMap, List.map_map, Function.comp_def],
    hword, cableGen_def, blockProd, List.map_flatMap, List.flatMap_def, List.prod_flatten,
    ← List.map_coe_finRange_eq_range, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun a _ => ?_)
  simp only [Function.comp_apply, descProd_eq_prod, List.map_map]
  rw [← List.map_coe_finRange_eq_range, ← List.map_reverse, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun b _ => ?_)
  simp only [Function.comp_apply, shift_apply]
  rw [← Nat.add_assoc, mul_comm r i.val, σNat_of_lt]

/-- Words of the same braid have cables of the same braid. -/
theorem mk_cableWord_eq_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    BraidGroup.mk (n * r) (FreeGroup.mk (cableWord r w)) =
      BraidGroup.mk (n * r) (FreeGroup.mk (cableWord r w')) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : BraidGroup n →* BraidGroup (n * r),
      ∀ v : List (Fin (n - 1) × Bool), φ (BraidGroup.mk n (FreeGroup.mk v)) =
        BraidGroup.mk (n * r) (FreeGroup.mk (cableWord r v)) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · exact ⟨1, fun v => by
        rw [show v = [] from List.eq_nil_iff_forall_not_mem.mpr fun x => x.1.elim0]
        exact (map_one _).symm⟩
    have hrel : Rel (cableGen (σNat (n * r)) r) (n - 1) :=
      (σNat_rel (n * r)).cableGen_rel (by rw [Nat.sub_add_cancel hn, mul_comm r n]; omega)
    refine ⟨lift (fun i => cableGen (σNat (n * r)) r i.val)
      (fun i j hij => hrel.comm i j hij j.isLt) (fun i j hij => by
        have h := hrel.braid i.val (by omega)
        rwa [hij] at h), fun v => ?_⟩
    induction v with
    | nil => exact (map_one _).trans (map_one _).symm
    | cons x v ih =>
      obtain ⟨i, e⟩ := x
      rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul, map_mul, ih]
      have hi : BraidGroup.mk n (FreeGroup.mk [(i, true)]) = σ i := rfl
      rw [show cableWord r ([(i, e)] ++ v) = (if e then cableLetter r n i
          else FreeGroup.invRev (cableLetter r n i)) ++ cableWord r v by
        cases e
        · simp only [cableWord, List.singleton_append, List.flatMap_cons, Bool.false_eq_true,
            if_false, FreeGroup.invRev, List.map_reverse, List.append_cancel_right_eq,
            List.reverse_inj]
          refine List.map_congr_left fun y hy => Prod.ext rfl ?_
          simp only [cableLetter, List.mem_flatMap, List.mem_map] at hy
          obtain ⟨a, -, b, -, rfl⟩ := hy
          rfl
        · simp [cableWord], ← FreeGroup.mul_mk, map_mul]
      refine congrArg (· * _) ?_
      cases e
      · rw [show FreeGroup.mk [(i, false)] = (FreeGroup.mk [(i, true)])⁻¹ from rfl, map_inv,
          map_inv, hi, lift_σ, if_neg (by simp), ← FreeGroup.inv_mk, map_inv, mk_cableLetter]
      · rw [hi, lift_σ, if_pos rfl, mk_cableLetter]
  rw [← hφ, ← hφ, h]

/-- Words of the same braid have the same reduced coloured homology, whatever the family. -/
theorem reducedBlockHomology_equiv_of_mk_eq (K : (l : ℕ) → Soergel.BimoduleComplex ℚ l)
    {w w' : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) (a j b : ℤ) :
    Nonempty (ReducedBlockHomology (colouredComplex K r w) r a j b ≃ₗ[ℚ]
      ReducedBlockHomology (colouredComplex K r w') r a j b) := by
  obtain ⟨e⟩ := (Soergel.rouquierEH_htpyEquiv_of_mk_eq ℚ (n * r) _ _
    (mk_cableWord_eq_of_mk_eq h)).tensor
      (Soergel.BimoduleComplex.HtpyEquiv.refl ((K r).extendTo (n * r)))
  exact ⟨reducedBlockHomologyEquiv r e a j b⟩

end FoamCat
