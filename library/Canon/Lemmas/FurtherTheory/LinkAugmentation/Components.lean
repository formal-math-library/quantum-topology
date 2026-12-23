import Canon.Lemmas.FurtherTheory.LinkAugmentation.Basic

/-!
# The components of the closure of a braid word

The first strands of the components, one for each component, and the points of the augmentation
variety of a link in coordinates.
-/

noncomputable section

namespace FurtherTheory.LinkAugmentation

open KnotContact

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

theorem mem_firstStrands {i : Fin n} :
    i ∈ firstStrands n w ↔ ∀ j, SameComponent w i j → i ≤ j := by
  simp [firstStrands]

theorem firstStrand_mem_firstStrands (w : List (Fin (n - 1) × Bool)) (i : Fin n) :
    firstStrand w i ∈ firstStrands n w :=
  mem_firstStrands.2 fun _ hj => firstStrand_le ((sameComponent_firstStrand w i).trans hj)

/-- Each strand lies in the component of exactly one first strand. -/
theorem existsUnique_firstStrand (w : List (Fin (n - 1) × Bool)) (i : Fin n) :
    ∃! j, j ∈ firstStrands n w ∧ SameComponent w i j :=
  ⟨firstStrand w i, ⟨firstStrand_mem_firstStrands w i, sameComponent_firstStrand w i⟩, fun _ hj =>
    le_antisymm (mem_firstStrands.1 hj.1 _ (hj.2.symm.trans (sameComponent_firstStrand w i)))
      (firstStrand_le hj.2)⟩

/-- A knot has one component, and its first strand is the first one. -/
theorem firstStrands_of_isKnotWord (hw : IsKnotWord n w) : firstStrands n w = [⟨0, hw.1⟩] := by
  have h : firstStrands n w = (List.finRange n).filter (· = ⟨0, hw.1⟩) := by
    refine List.filter_congr fun i _ => decide_eq_decide.2 ?_
    refine ⟨fun h => Fin.ext (Nat.le_zero.1 (h ⟨0, hw.1⟩ (hw.2 _ _))), ?_⟩
    rintro rfl j -
    exact Fin.le_def.2 (Nat.zero_le _)
  rw [h, List.filter_eq, List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange _)]
  rfl

/-- A pure braid closes to a link with a component for each strand. -/
theorem firstStrands_of_toPerm_eq_one
    (hw : Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)) = 1) :
    firstStrands n w = List.finRange n := by
  rw [firstStrands, List.filter_eq_self]
  intro i _
  simp [SameComponent, hw, Equiv.Perm.sameCycle_one]

/-- The points of the augmentation variety of a link. -/
theorem mem_augmentationSet_iff {k : ℕ} (hk : k ≠ 4) (p : Fin k → ℂ) :
    p ∈ augmentationSet n w k ↔ ∃ (lam μ : Fin n → ℂˣ) (Q : ℂˣ),
      (∀ i j, SameComponent w i j → lam i = lam j ∧ μ i = μ j) ∧
      List.ofFn p = (firstStrands n w).map (fun i => (μ i : ℂ)) ++
        (firstStrands n w).map (fun i => (lam i : ℂ)) ++ [(Q : ℂ)] ∧
      HasAugmentation (linkDifferential n w lam μ Q) := by
  unfold augmentationSet
  split
  · exact absurd rfl hk
  · rfl

/-- A link with `r` components has points with `2 r + 1` coordinates alone, and a knot also with
four. -/
theorem augmentationSet_eq_empty {k : ℕ} (h : k ≠ 2 * (firstStrands n w).length + 1)
    (h4 : k = 4 → ¬ IsKnotWord n w) : augmentationSet n w k = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun p hp => ?_
  by_cases hk : k = 4
  · subst hk
    exact h4 rfl hp.1
  · obtain ⟨lam, μ, Q, -, he, -⟩ := (mem_augmentationSet_iff hk p).1 hp
    have := congrArg List.length he
    simp at this
    omega

end FurtherTheory.LinkAugmentation
