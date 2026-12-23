/-
The lower central series of the pure braid group and its rational dimension subgroups.
-/
import Canon.Lemmas.Braid.Magnus.GradedLieEquiv
import Canon.Lemmas.GroupTheory.ExponentSum
import Canon.Lemmas.GroupTheory.MagnusLowerCentral

/-!
# Rational dimension subgroups of pure braid groups

The rational dimension subgroups of the pure braid group are the terms of its lower central series.
Hence a pure braid of a term of the lower central series lies in the next term when its class in the
Drinfeld–Kohno Lie algebra over the rational numbers is zero.

## Main results

* `FurtherTheorems.HomologySphereFiltration.mem_pureLCS_of_mem_dimSubgroup`: the dimension subgroups.
* `FurtherTheorems.HomologySphereFiltration.mem_pureLCS_succ_of_infinitesimalClass_eq_zero`.
-/

open Braid ChordDiagram GradedCompletion GroupAlgebra MonoidAlgebra

namespace FurtherTheorems.HomologySphereFiltration

/-- An element of a free group whose rational Magnus expansion is `1` up to the degree `k` lies in
the term of index `k` of the lower central series. -/
theorem mem_lowerCentralSeries_of_magnus_rat {X : Type*} {k : ℕ} {w : FreeGroup X}
    (h : (FreeGroup.magnus ℚ X w : GradedCompletion (FreeAlgebra.gradedPart ℚ X)) - 1 ∈
      degreeGE (FreeAlgebra.gradedPart ℚ X) (k + 1)) :
    w ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k := by
  classical
  refine Checks.StringLinkMeridians.mem_lowerCentralSeries_of_magnus
    (FreeAlgebra.mem_degreeGE_iff.2 fun v hv => ?_)
  have h' := FreeAlgebra.mem_degreeGE_iff.1 h v hv
  rw [map_sub, FreeAlgebra.wordCoeffL_one, FreeGroup.wordCoeffL_magnus_intCast] at h' ⊢
  split_ifs at h' ⊢ <;> exact_mod_cast h'

/-- A homomorphism maps dimension subgroups into dimension subgroups. -/
theorem map_mem_dimSubgroup {G H : Type*} [Group G] [Group H] (f : G →* H) {k : ℕ} {g : G}
    (hg : g ∈ dimSubgroup ℚ G k) : f g ∈ dimSubgroup ℚ H k := by
  have h := mapDomain_mem_augPow f (mem_dimSubgroup.1 hg)
  rwa [map_sub, map_one, mapDomainAlgHom_apply, mapDomain_single] at h

/-- **The rational dimension subgroups of the pure braid group** are the terms of its lower central
series. -/
theorem mem_pureLCS_of_mem_dimSubgroup {n k : ℕ} {c : ↥(PureBraidGroup n)}
    (hc : c ∈ dimSubgroup ℚ ↥(PureBraidGroup n) (k + 1)) : c ∈ pureLCS n k := by
  induction n with
  | zero =>
    have := BraidGroup.subsingleton_of_le_one (Nat.zero_le 1)
    rw [Subsingleton.elim c 1]
    exact one_mem _
  | succ m ih =>
    let e := (combing m).symm.toMonoidHom
    -- the component on the first strands
    have hp := ih (map_mem_dimSubgroup (SemidirectProduct.rightHom.comp (combing m).toMonoidHom) hc)
    set p := (combing m c).right
    have hp' : e (SemidirectProduct.inr p) ∈ pureLCS (m + 1) k :=
      Subgroup.map_top_lowerCentralSeries_le (e.comp SemidirectProduct.inr) k ⟨p, hp, rfl⟩
    -- the free component
    set x := (combing m c).left
    have hcx : c = e (SemidirectProduct.inl x) * e (SemidirectProduct.inr p) := by
      rw [← map_mul, SemidirectProduct.inl_left_mul_inr_right]
      exact ((combing m).symm_apply_apply c).symm
    have hx : e (SemidirectProduct.inl x) ∈ dimSubgroup ℚ ↥(PureBraidGroup (m + 1)) (k + 1) := by
      rw [← mul_inv_eq_iff_eq_mul.2 hcx]
      exact mul_mem hc (inv_mem (lowerCentralSeries_le_dimSubgroup k hp'))
    have hM := magnusLin_mem_degreeGE ℚ (m + 1) (mem_dimSubgroup.1 hx)
    rw [map_sub, one_def, magnusLin_single, magnusLin_single, one_smul, one_smul, magnus_one] at hM
    have hM' : magnus ℚ (m + 1) (e (SemidirectProduct.inl x)) =
        HorizontalAlgebra.strandFreeCompletion ℚ (Fin.last m) (FreeGroup.magnus ℚ (Fin m) x).val := by
      have h := magnus_combing_symm ℚ x (1 : ↥(PureBraidGroup m))
      rwa [magnus_one, map_one, mul_one] at h
    have hx' : x ∈ (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries k :=
      mem_lowerCentralSeries_of_magnus_rat (mem_degreeGE.2 fun d hd =>
        HorizontalAlgebra.strandFree_injective (Fin.last m) (by
          have := mem_degreeGE.1 hM d hd
          rw [hM', ← map_one (HorizontalAlgebra.strandFreeCompletion ℚ (Fin.last m)), ← map_sub,
            HorizontalAlgebra.component_strandFreeCompletion] at this
          rw [map_zero]
          exact this))
    rw [hcx]
    exact mul_mem (Subgroup.map_top_lowerCentralSeries_le (e.comp SemidirectProduct.inl) k
      ⟨x, hx', rfl⟩) hp'

/-- **The integral lower central series of the pure braid group**: a braid of one term lies in the
next one when its class over the rational numbers is zero. -/
theorem mem_pureLCS_succ_of_infinitesimalClass_eq_zero {n k : ℕ} {c : ↥(PureBraidGroup n)}
    (hc : c ∈ pureLCS n k) (h : infinitesimalClass ℚ k c = 0) : c ∈ pureLCS n (k + 1) := by
  refine mem_pureLCS_of_mem_dimSubgroup (mem_dimSubgroup.2 (mem_augPow_succ_of_leading_eq_zero
    (single_sub_one_mem_augPow_of_mem_lowerCentralSeries hc) ?_))
  rw [← toChords_infinitesimalClass hc, h, map_zero]

end FurtherTheorems.HomologySphereFiltration
