import Canon.Lemmas.InfinityCat.SectionKan.CutsCombinatorics
import Canon.Lemmas.InfinityCat.SectionKan.FinPtdCombinatorics
import Canon.Lemmas.InfinityCat.SectionKan.LowCospan

/-!
# The point and the empty set

In pointed finite sets with semi-inert maps the sets with one point and with none besides the
base point form a pointed pair, and so do `[1]` and `[0]` in the opposite of the simplex
category with cellular maps: these are the low parts from which free algebras are built
(compare Lurie, *Higher algebra*, Section 3.1.3).

## Main results

* `InfinityCat.FinPtd.isPointedPair`
* `InfinityCat.Cuts.isPointedPair`
-/

universe u

open CategoryTheory

namespace InfinityCat

open SectionKan

/-- One point and none form a pointed pair for the semi-inert maps. -/
theorem FinPtd.isPointedPair :
    IsPointedPair FinPtd.semiInert.{u} (FinPtd.of 1) (FinPtd.of 0) where
  ne h := absurd (congrArg FinPtd.card h) (show ¬ (0 : ℕ) = 1 by decide)
  eq_id f _ := funext fun i ↦ Fin.elim0 i
  existsUnique := ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
    fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
  cancel g g' _ _ _ _ _ := funext fun i ↦ by
    rcases g i with _ | j
    · rcases g' i with _ | j'
      · rfl
      · exact Fin.elim0 j'
    · exact Fin.elim0 j
  comp_ne_id g h _ _ e := by
    have := congrFun e (0 : Fin 1)
    rw [FinPtd.comp_apply] at this
    rcases hg : g (0 : Fin 1) with _ | j
    · rw [hg] at this
      exact absurd this nofun
    · exact Fin.elim0 j
  id_or_null f _ := by
    have hi : ∀ i : Fin 1, i = 0 := fun i ↦ Subsingleton.elim _ _
    rcases hf : f (0 : Fin 1) with _ | j
    · refine Or.inr ⟨fun _ ↦ none, fun i ↦ Fin.elim0 i, fun _ _ _ hne ↦ absurd rfl hne,
        fun i ↦ Fin.elim0 i, funext fun i ↦ ?_⟩
      rw [hi i]
      exact hf.symm
    · refine Or.inl (funext fun i ↦ ?_)
      rw [hi i, hf, hi j]
      rfl

/-- The lengths one and zero form a pointed pair for the cellular maps. -/
theorem Cuts.isPointedPair :
    IsPointedPair Cuts.cellular.{u} (Cuts.obj 1) (Cuts.obj 0) where
  ne h := absurd (congrArg Cuts.len h) (show ¬ (0 : ℕ) = 1 by decide)
  eq_id f _ := Cuts.hom_ext fun i hi ↦ by
    rw [Cuts.app_id _ hi]
    exact (Nat.le_zero.1 (Cuts.app_le f i)).trans (Nat.le_zero.1 hi).symm
  existsUnique := ⟨Cuts.homMk (fun _ ↦ 0) (fun _ _ _ ↦ le_rfl) (Nat.zero_le _),
    Cuts.cellular_iff.2 fun i ↦ (Cuts.app_le _ (i + 1)).trans (Nat.zero_le _),
    fun f _ ↦ Cuts.hom_ext fun i _ ↦ (Nat.le_zero.1 (Cuts.app_le f i)).trans
      (Nat.le_zero.1 (Cuts.app_le _ i)).symm⟩
  cancel g g' h _ _ _ e := Cuts.hom_ext fun i hi ↦ by
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    have := congrArg (fun f ↦ Cuts.app f 0) e
    simp only [Cuts.app_comp, Nat.le_zero.1 (Cuts.app_le h 0)] at this
    exact this
  comp_ne_id g h _ _ e := by
    have h₀ := congrArg (fun f ↦ Cuts.app f 0) e
    have h₁ := congrArg (fun f ↦ Cuts.app f 1) e
    simp only [Cuts.app_comp, Nat.le_zero.1 (Cuts.app_le h 0), Nat.le_zero.1 (Cuts.app_le h 1),
      Cuts.app_id (Cuts.obj.{u} 1) (show 0 ≤ Cuts.len (Cuts.obj.{u} 1) from Nat.zero_le _),
      Cuts.app_id (Cuts.obj.{u} 1) (show 1 ≤ Cuts.len (Cuts.obj.{u} 1) from le_rfl)] at h₀ h₁
    omega
  id_or_null f _ := by
    have h₁ : Cuts.app f 1 ≤ 1 := Cuts.app_le f 1
    have h₀ : Cuts.app f 0 ≤ Cuts.app f 1 := Cuts.app_monotone f zero_le_one
    rcases lt_or_eq_of_le h₀ with h | h
    · refine Or.inl (Cuts.hom_ext fun i hi ↦ ?_)
      rw [Cuts.app_id _ hi]
      have hi' : i ≤ 1 := hi
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi' with rfl | rfl <;> omega
    · refine Or.inr ⟨Cuts.homMk (fun _ ↦ Cuts.app f 0) (fun _ _ _ ↦ le_rfl) (Cuts.app_le f 0),
        Cuts.homMk (fun _ ↦ 0) (fun _ _ _ ↦ le_rfl) (Nat.zero_le _),
        Cuts.cellular_iff.2 fun i ↦ ?_,
        Cuts.cellular_iff.2 fun i ↦ (Cuts.app_le _ (i + 1)).trans (Nat.zero_le _),
        Cuts.hom_ext fun i hi ↦ ?_⟩
      · exact Nat.le_succ _
      · refine (Cuts.app_comp _ _ i).trans (((congrArg (Cuts.app _) (Cuts.app_homMk hi)).trans
          (Cuts.app_homMk (Nat.zero_le _))).trans ?_)
        have hi' : i ≤ 1 := hi
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi' with rfl | rfl
        · rfl
        · exact h

end InfinityCat
