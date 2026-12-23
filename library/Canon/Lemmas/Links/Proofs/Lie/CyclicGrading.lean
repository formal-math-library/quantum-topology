import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopCayley
import Canon.Published.Lie.CyclicGrading

/-!
# Periodic gradings of a Lie algebra

`LieAlgebra.IsPeriodicGrading` describes a grading of a Lie algebra by the integers modulo `N` as a
periodic family of subspaces with integer indices, and `Published.Lie.IsCyclicGrading` as a family
indexed by the residues. Both ask that a bilinear form pairs only opposite degrees. The first does
not ask that the sum of the subspaces is direct, but this follows for a nondegenerate form.

## Main results

* `Published.Links.CyclicGrading.isPeriodicGrading_iff`: the two notions agree for a nondegenerate
  form.
* `Published.Links.CyclicGrading.isCyclicGrading_iff`: they agree for all forms when the sum of the
  subspaces is direct.
* `Published.Links.CyclicGrading.exists_isPeriodicGrading`: for the form `0` the sum need not be
  direct.
-/

open Submodule

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace Published.Links.CyclicGrading

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {B : LinearMap.BilinForm K L} {N : ℕ}

/-- **Gradings by the residues.** For every bilinear form `B` and `N ≠ 0`, a family of subspaces
indexed by the integers modulo `N` satisfies `Published.Lie.IsCyclicGrading` exactly when it is
independent and, as a periodic family, satisfies `LieAlgebra.IsPeriodicGrading`. -/
theorem isCyclicGrading_iff (hN : N ≠ 0) (𝓛 : ZMod N → Submodule K L) :
    Lie.IsCyclicGrading B 𝓛 ↔ LieAlgebra.IsPeriodicGrading B N (fun n => 𝓛 n) ∧ iSupIndep 𝓛 := by
  have hsup : ⨆ n : ℤ, 𝓛 n = ⨆ j, 𝓛 j := (ZMod.intCast_surjective (n := N)).iSup_comp 𝓛
  constructor
  · rintro ⟨⟨h⟩, ho⟩
    obtain ⟨hi, ht⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top 𝓛).1
      (DirectSum.Decomposition.isInternal 𝓛)
    refine ⟨⟨hN, fun n => by simp, hsup.trans ht, fun {m n x y} hx hy => ?_,
      fun {m n x y} hd hx hy => ho (fun h0 => hd ?_) x hx y hy⟩, hi⟩
    · rw [Int.cast_add]
      exact h.bracket_mem hx hy
    · rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add]
  · rintro ⟨h, hi⟩
    have ht := hsup.symm.trans h.iSup_eq_top
    have hd := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top 𝓛).2 ⟨hi, ht⟩
    refine ⟨⟨{ toGradedBracket := ⟨fun i j x y hx hy => ?_⟩
               toDecomposition := hd.chooseDecomposition }⟩, fun i j hij x hx y hy => ?_⟩
    · obtain ⟨m, rfl⟩ := ZMod.intCast_surjective i
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective j
      simpa using h.lie_mem hx hy
    · obtain ⟨m, rfl⟩ := ZMod.intCast_surjective i
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective j
      exact h.form_eq_zero (fun hd => hij (by
        rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add] at hd)) hx hy

/-- The subspaces of a periodic grading for a nondegenerate form are independent. -/
theorem iSupIndep_of_separatingLeft (hB : B.SeparatingLeft) {𝓛 : ZMod N → Submodule K L}
    (h : LieAlgebra.IsPeriodicGrading B N fun n => 𝓛 n) : iSupIndep 𝓛 := by
  have ho : ∀ {i j : ZMod N}, i + j ≠ 0 → ∀ x ∈ 𝓛 i, ∀ y ∈ 𝓛 j, B x y = 0 := by
    intro i j hij x hx y hy
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective i
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective j
    exact h.form_eq_zero (fun hd => hij (by
      rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add] at hd)) hx hy
  refine fun i => disjoint_def.2 fun x hx hx' => hB x fun y => ?_
  have hy : y ∈ ⨆ n : ℤ, 𝓛 n := h.iSup_eq_top ▸ mem_top
  suffices hle : ⨆ n : ℤ, 𝓛 n ≤ LinearMap.ker (B x) from LinearMap.mem_ker.1 (hle hy)
  refine iSup_le fun n z hz => LinearMap.mem_ker.2 ?_
  by_cases hn : i + n = 0
  · -- the vector is a sum of vectors of other degrees
    suffices hle : ⨆ j, ⨆ (_ : j ≠ i), 𝓛 j ≤ LinearMap.ker (B.flip z) from
      LinearMap.mem_ker.1 (hle hx')
    exact iSup₂_le fun j hj w hw => LinearMap.mem_ker.2
      (ho (fun h0 => hj (add_right_cancel (h0.trans hn.symm))) w hw z hz)
  · exact ho hn x hx z hz

/-- **The gradings agree for a nondegenerate form.** A family `V` of subspaces with integer indices
satisfies `LieAlgebra.IsPeriodicGrading` exactly when `N ≠ 0` and `V n` depends only on the residue
of `n` modulo `N`, in such a way that the family indexed by the residues satisfies
`Published.Lie.IsCyclicGrading`. -/
theorem isPeriodicGrading_iff (hB : B.SeparatingLeft) {V : ℤ → Submodule K L} :
    LieAlgebra.IsPeriodicGrading B N V ↔
      N ≠ 0 ∧ ∃! 𝓛 : ZMod N → Submodule K L, (∀ n : ℤ, V n = 𝓛 n) ∧ Lie.IsCyclicGrading B 𝓛 := by
  constructor
  · intro h
    have hV : ∀ n : ℤ, V n = V (ZMod.cast (n : ZMod N)) := fun n =>
      h.eq_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simp))
    refine ⟨h.ne_zero, fun j => V (ZMod.cast j), ⟨hV, ?_⟩, fun 𝓛 h𝓛 => ?_⟩
    · have h' : LieAlgebra.IsPeriodicGrading B N fun n => V (ZMod.cast (n : ZMod N)) := by
        rwa [← funext hV]
      exact (isCyclicGrading_iff h.ne_zero _).2
        ⟨h', iSupIndep_of_separatingLeft (𝓛 := fun j => V (ZMod.cast j)) hB h'⟩
    · funext j
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective j
      rw [← hV, h𝓛.1]
  · rintro ⟨hN, 𝓛, ⟨hV, h⟩, -⟩
    rw [funext hV]
    exact ((isCyclicGrading_iff hN 𝓛).1 h).1

/-- For the form `0` the sum of the subspaces of a periodic grading need not be direct: on the
abelian Lie algebra `ℚ`, all of them may be `ℚ`. -/
theorem exists_isPeriodicGrading : ∃ V : ℤ → Submodule ℚ ℚ,
    LieAlgebra.IsPeriodicGrading (0 : LinearMap.BilinForm ℚ ℚ) 2 V ∧
      ∀ 𝓛 : ZMod 2 → Submodule ℚ ℚ, Lie.IsCyclicGrading (0 : LinearMap.BilinForm ℚ ℚ) 𝓛 →
        ∃ n : ℤ, V n ≠ 𝓛 n := by
  refine ⟨fun _ => ⊤, ⟨two_ne_zero, fun _ => rfl, iSup_const, fun _ _ => mem_top,
    fun _ _ _ => rfl⟩, fun 𝓛 h => ?_⟩
  by_contra! hc
  have hi := ((isCyclicGrading_iff two_ne_zero 𝓛).1 h).2.pairwiseDisjoint
    (show (0 : ZMod 2) ≠ 1 by decide)
  have h0 : 𝓛 0 = ⊤ := by simpa using (hc 0).symm
  have h1 : 𝓛 1 = ⊤ := by simpa using (hc 1).symm
  rw [Function.onFun, h0, h1] at hi
  exact top_ne_bot (disjoint_self.1 hi)

end Published.Links.CyclicGrading
