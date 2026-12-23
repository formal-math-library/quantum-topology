import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The grading of the dual of a finite graded module

Let a finitely generated module be the direct sum of submodules `W x`. Then it is the sum of
finitely many of them, and its dual is the direct sum of the submodules of functionals that vanish
on all `W y` with `y ≠ x`. -/

namespace Published3

variable {k V ι : Type*} [CommRing k] [AddCommGroup V] [Module k V] {W : ι → Submodule k V}

/-- The projections of a finitely generated module onto the summands of a direct sum decomposition:
finitely many of them have sum the identity. -/
theorem exists_projections [Module.Finite k V] (hi : iSupIndep W) (hs : ⨆ x, W x = ⊤) :
    ∃ (s : Finset ι) (p : ι → Module.End k V), (∀ x v, p x v ∈ W x) ∧
      (∀ x y, y ≠ x → ∀ v ∈ W y, p x v = 0) ∧ (∀ x, ∀ v ∈ W x, p x v = v) ∧ ∑ x ∈ s, p x = 1 := by
  classical
  have hW : DirectSum.IsInternal W :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi hs
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hW
  have he : ∀ x, ∀ v (hv : v ∈ W x), e.symm v = DirectSum.lof k ι (fun x => W x) x ⟨v, hv⟩ :=
    fun x v hv => by
      rw [LinearEquiv.symm_apply_eq]
      exact (DirectSum.coeLinearMap_of W x ⟨v, hv⟩).symm
  let p : ι → Module.End k V := fun x =>
    (W x).subtype ∘ₗ DirectSum.component k ι (fun x => W x) x ∘ₗ e.symm.toLinearMap
  have hp : ∀ x y, ∀ v ∈ W y, p x v = if y = x then v else 0 := fun x y v hv => by
    change ((DirectSum.component k ι (fun x => W x) x (e.symm v) : W x) : V) = _
    rw [he y v hv]
    split_ifs with h
    · subst h
      rw [DirectSum.component.lof_self]
    · rw [DirectSum.component.of, dif_neg h, ZeroMemClass.coe_zero]
  obtain ⟨s, hs'⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup (Submodule k V)
    ((Submodule.fg_iff_compact ⊤).1 Module.Finite.fg_top) W hs.ge
  refine ⟨s, p, fun x v => Subtype.property _, fun x y h v hv => (hp x y v hv).trans (if_neg h),
    fun x v hv => (hp x x v hv).trans (if_pos rfl), ?_⟩
  have hle : (⨆ x, W x) ≤ LinearMap.eqLocus (∑ x ∈ s, p x) 1 := iSup_le fun y v hv => by
    rw [LinearMap.mem_eqLocus, LinearMap.sum_apply, Module.End.one_apply,
      Finset.sum_congr rfl fun x _ => hp x y v hv, Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · have hdis := (hi y).mono_right (hs'.trans (iSup₂_le fun x hx =>
        le_iSup₂_of_le (f := fun x (_ : x ≠ y) => W x) x (ne_of_mem_of_not_mem hx h) le_rfl))
      exact ((Submodule.disjoint_def.1 hdis) v hv Submodule.mem_top).symm
  rw [hs] at hle
  exact LinearMap.ext fun v => hle Submodule.mem_top

/-- The submodules of functionals that vanish on all summands but one are independent. -/
theorem iSupIndep_dualAnnihilator (hs : ⨆ x, W x = ⊤) :
    iSupIndep fun x => (⨆ y ≠ x, W y).dualAnnihilator := fun x => by
  rw [Submodule.disjoint_def]
  intro f hf hf'
  have hx : (⨆ y ≠ x, (⨆ z ≠ y, W z).dualAnnihilator) ≤ (W x).dualAnnihilator :=
    iSup₂_le fun y hy => Submodule.dualAnnihilator_anti (le_iSup₂_of_le x hy.symm le_rfl)
  have htop : (⨆ y, W y) ≤ LinearMap.ker f := iSup_le fun y => by
    by_cases hy : y = x
    · exact hy ▸ fun v hv => (Submodule.mem_dualAnnihilator f).1 (hx hf') v hv
    · exact fun v hv => (Submodule.mem_dualAnnihilator f).1 hf v
        ((le_iSup₂_of_le (f := fun y (_ : y ≠ x) => W y) y hy le_rfl) hv)
  rw [hs] at htop
  exact LinearMap.ext fun v => htop Submodule.mem_top

/-- Every functional on a finitely generated graded module is a sum of functionals that vanish on
all summands but one. -/
theorem iSup_dualAnnihilator [Module.Finite k V] (hi : iSupIndep W) (hs : ⨆ x, W x = ⊤) :
    ⨆ x, (⨆ y ≠ x, W y).dualAnnihilator = ⊤ := by
  obtain ⟨s, p, -, hp, -, hsum⟩ := exists_projections hi hs
  refine eq_top_iff.2 fun f _ => ?_
  have hf : f = ∑ x ∈ s, f ∘ₗ p x := LinearMap.ext fun v => by
    simpa using congrArg f (LinearMap.congr_fun hsum v).symm
  rw [hf]
  refine sum_mem fun x _ => Submodule.mem_iSup_of_mem x ((Submodule.mem_dualAnnihilator _).2 ?_)
  have hle : (⨆ y ≠ x, W y) ≤ LinearMap.ker (f ∘ₗ p x) := iSup₂_le fun y hy v hv => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, hp x y hy v hv, map_zero]
  exact fun v hv => hle hv

end Published3
