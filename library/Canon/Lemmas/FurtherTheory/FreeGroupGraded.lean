import Canon.Lemmas.GroupTheory.LowerCentralFreeLie

/-!
# The graded Lie ring of a free group

The graded Lie ring of the lower central series of a free group is the free Lie ring on the
generators.
-/

namespace FreeGroup

open FreeLieAlgebra

variable {X : Type*}

/-- The map of Lie rings from the free Lie ring to the graded Lie ring of the lower central series
is surjective. -/
theorem gradedClassLie_surjective : Function.Surjective (gradedClassLie X) := by
  intro a
  induction a using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x + y, map_add _ x y⟩
  | of k a =>
    obtain ⟨k, hk⟩ := k
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    obtain ⟨_, g, rfl, hg⟩ := a
    obtain ⟨ℓ, -, e⟩ := exists_leadsIn_gradedClassLie_eq (X := X) k g
      (Subgroup.lowerCentralFiltration_rel_one_iff.mp hg)
    exact ⟨ℓ, e.trans (gradedClass_eq_of hg)⟩

/-- The image of a Lie element of degree `k + 1` is the class of an element of the group, with
which it leads. -/
theorem exists_gradedClassLie_eq (k : ℕ) {ℓ : FreeLieAlgebra ℤ X}
    (hℓ : ℓ ∈ gradedPart ℤ X (k + 1)) :
    ∃ g, ∃ hg : (Subgroup.lowerCentralFiltration (FreeGroup X)).rel k.succPNat g 1,
      LeadsIn ℤ X (k + 1) g ℓ ∧ gradedClassLie X ℓ = DirectSum.of
        (fun k => Additive ((Subgroup.lowerCentralFiltration (FreeGroup X)).gradedPiece k))
        k.succPNat (Additive.ofMul
          ⟨(Subgroup.lowerCentralFiltration (FreeGroup X)).unitsMk k.succPNat g, g, rfl, hg⟩) := by
  obtain ⟨g, hg⟩ := leadingLie_surjective (X := X) k (Multiplicative.ofAdd ⟨ℓ, hℓ⟩)
  obtain ⟨ℓ', h', e⟩ := exists_leadsIn_gradedClassLie_eq k g.1 g.2
  have h : ℓ' = ℓ := by rw [← leadingLie_eq h', hg]; rfl
  subst h
  exact ⟨g.1, Subgroup.lowerCentralFiltration_rel_one_iff.mpr g.2, h', e.trans
    (gradedClass_eq_of (k := k.succPNat) (Subgroup.lowerCentralFiltration_rel_one_iff.mpr g.2))⟩

/-- The map of Lie rings from the free Lie ring to the graded Lie ring of the lower central series
is injective. -/
theorem gradedClassLie_injective : Function.Injective (gradedClassLie X) := by
  refine (injective_iff_map_eq_zero (gradedClassLie X)).2 fun ℓ h₀ => ?_
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1
    (iSup_gradedPart (R := ℤ) (X := X) ▸ Submodule.mem_top : ℓ ∈ ⨆ n, gradedPart ℤ X n)
  have hf₀ : f 0 = 0 := (Submodule.mem_bot ℤ).1 (gradedPart_zero (R := ℤ) (X := X) ▸ hf 0)
  refine Finset.sum_eq_zero fun n hn => ?_
  obtain _ | n := n
  · exact hf₀
  obtain ⟨g, hg, hl, e⟩ := exists_gradedClassLie_eq n (hf (n + 1))
  -- only the part of degree `n + 1` has a component in that degree
  have hne : ∀ m ∈ f.support, m ≠ n + 1 → gradedClassLie X (f m) n.succPNat = 0 := by
    intro m _ hm
    obtain _ | m := m
    · rw [hf₀, map_zero]
      rfl
    · obtain ⟨g', hg', -, e'⟩ := exists_gradedClassLie_eq m (hf (m + 1))
      rw [e']
      exact DirectSum.of_eq_of_ne _ _ _ fun h => hm (congrArg PNat.val h).symm
  have h := congrArg (fun a : (Subgroup.lowerCentralFiltration (FreeGroup X)).AssociatedGraded =>
    a n.succPNat) h₀
  simp only [Finsupp.sum, map_sum] at h
  have hs : (∑ m ∈ f.support, gradedClassLie X (f m)) n.succPNat =
      ∑ m ∈ f.support, gradedClassLie X (f m) n.succPNat := DFinsupp.finsetSum_apply _ _ _
  rw [hs, Finset.sum_eq_single_of_mem _ hn hne, e, DirectSum.of_eq_same] at h
  have h' : (Subgroup.lowerCentralFiltration (FreeGroup X)).unitsMk n.succPNat g =
      (Subgroup.lowerCentralFiltration (FreeGroup X)).unitsMk n.succPNat 1 := by
    rw [_root_.map_one]
    exact congrArg Subtype.val (Additive.ofMul.injective (h.trans ofMul_one.symm))
  exact LeadsIn.eq_of_charZero hl (leadsIn_zero_of_mem_lowerCentralSeries_succ
    (Subgroup.lowerCentralFiltration_rel_one_iff.mp (CongruenceFiltration.Aux.unitsMk_eq_iff.mp h')))

end FreeGroup
