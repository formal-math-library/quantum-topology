/-
Births from families of counts that are morphisms up to a bounded number of inputs.
-/
import Canon.Lemmas.FurtherProofs.BorderedBirth.Birth
import Mathlib.Data.Set.Finite.List
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Births from bounded families of counts

For each number of inputs only finitely many sequences of sets of chords matter.  So families of
counts that satisfy the identity of a morphism for at most `n` inputs, one for each `n`, have a
limit along an ultrafilter, which satisfies it for all inputs.  An isotopy may then be chosen for
finitely many sequences at a time.

## Main results

* `FurtherProofs.countBoundary_congr`: the boundary sees sequences of bounded length only.
* `FurtherProofs.isHomotopyEquivalent_of_boundedCounts`: the equivalence.
-/

open Filter

namespace FurtherProofs

open BorderedFloer AInfinityModule AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The differentiated terms see sequences of the same length only. -/
theorem chordDiffTerms_congr {F F' : List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (h : ∀ σs, σs.length ≤ ρs.length → F σs = F' σs) (s : Finset (Fin (2 * k))) :
    chordDiffTerms Z s ρs F = chordDiffTerms Z s ρs F' := by
  induction ρs generalizing s F F' with
  | nil => rfl
  | cons ρ ρs ih =>
    rw [chordDiffTerms, chordDiffTerms, ih fun σs hσ => h _ (by simpa using hσ)]
    exact congrArg (· + _) (Finset.sum_congr rfl fun ρ' _ => by rw [h _ (by simp)])

/-- The multiplied terms see shorter sequences only. -/
theorem chordMergeTerms_congr {F F' : List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (h : ∀ σs, σs.length ≤ ρs.length → F σs = F' σs) (s : Finset (Fin (2 * k))) :
    chordMergeTerms Z s ρs F = chordMergeTerms Z s ρs F' := by
  induction ρs generalizing s F F' with
  | nil => rfl
  | cons ρ ρs ih =>
    cases ρs with
    | nil => rfl
    | cons σ ρs =>
      rw [chordMergeTerms, chordMergeTerms, ih fun σs hσ => h _ (by simpa using hσ)]
      exact congrArg (· + _) (Finset.sum_congr rfl fun ρ' _ => by rw [h _ (by simp)])

variable {H H' : AnalyticBorderedDiagram Z} {J : H.StructureFamily} {J' : H'.StructureFamily}
  [Fintype H.Generator] [Fintype H'.Generator]

/-- The boundary of a family of counts at a sequence sees sequences of at most its length. -/
theorem countBoundary_congr
    {F F' : H.Generator → H'.Generator → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (h : ∀ x y σs, σs.length ≤ ρs.length → F x y σs = F' x y σs) (x : H.Generator)
    (z : H'.Generator) : countBoundary J J' F x z ρs = countBoundary J J' F' x z ρs := by
  rw [countBoundary, countBoundary, chordDiffTerms_congr (h x z), chordMergeTerms_congr (h x z)]
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ ?_ ?_) rfl) rfl
  · refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h x y _ (by simp)]
  · refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h y z _ (by simp)]

/-- **A birth, from bounded families of counts.** -/
theorem isHomotopyEquivalent_of_boundedCounts {M M' : AInfinityModule (borderedDGA Z)}
    {P : Type*} [Fintype P] (σ : H'.Generator ≃ (H.Generator ⊕ P) ⊕ P)
    (hd' : ∀ p, H'.curveCount J' (σ.symm (.inr p)) (σ.symm (.inl (.inr p))) [] = 1)
    (h : ∀ n : ℕ, ∃ (F : H.Generator → H'.Generator →
        List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2) (r : H.Generator ⊕ P → ℝ),
      RespectsPairs Z H.occupied H'.occupied F ∧
        (∀ x, F x (σ.symm (.inl (.inl x))) [] = 1) ∧
        (∀ x s, F x (σ.symm (.inl s)) [] ≠ 0 → .inl x ≠ s → r (.inl x) < r s) ∧
        (∀ p s, H'.curveCount J' (σ.symm (.inr p)) (σ.symm (.inl s)) [] ≠ 0 → .inr p ≠ s →
          r (.inr p) < r s) ∧
        ∀ x z ρs, ρs.length ≤ n → (∀ ρ ∈ ρs, ρ.Nonempty) → IsChordChain Z (H.occupied x) ρs →
          countBoundary J J' F x z ρs = 0)
    (hM : H.IsTypeAModule J M) (hM' : H'.IsTypeAModule J' M') : M.IsHomotopyEquivalent M' := by
  classical
  choose F r hF hd ht ht' hb using h
  let L : H.Generator → H'.Generator → List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2 :=
    fun x y ρs => if ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), F n x y ρs = 1 then 1 else 0
  have hL : ∀ x y ρs, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), F n x y ρs = L x y ρs := by
    intro x y ρs
    by_cases h1 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), F n x y ρs = 1
    · simpa only [L, if_pos h1] using h1
    · have h0 := Ultrafilter.eventually_not.2 h1
      simp only [L, if_neg h1]
      exact h0.mono fun n hn => by
        generalize F n x y ρs = c at hn
        revert hn
        revert c
        decide
  have key : ∀ N : ℕ, ∃ n ≥ N, ∀ x y σs, σs.length ≤ N → F n x y σs = L x y σs := by
    intro N
    have h1 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ x y, ∀ σs ∈ {l : List (Finset
        (Fin (4 * k) × Fin (4 * k))) | l.length ≤ N}, F n x y σs = L x y σs :=
      eventually_all.2 fun x => eventually_all.2 fun y =>
        (eventually_all_finite (List.finite_length_le _ N)).2 fun σs _ => hL x y σs
    have h2 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), N ≤ n :=
      Nat.hyperfilter_le_atTop (eventually_ge_atTop N)
    obtain ⟨n, hn, hN⟩ := (h1.and h2).exists
    exact ⟨n, hN, hn⟩
  obtain ⟨m, -, hm⟩ := key 0
  refine isHomotopyEquivalent_of_birthCount (F := L) (fun x y ρs hne => ?_) σ (r m) (fun x => ?_)
    hd' (fun x s hs => ?_) (ht' m) (fun x z ρs hne hc => ?_) hM hM'
  · obtain ⟨n, -, hn⟩ := key ρs.length
    exact hF n x y ρs (by rwa [hn _ _ _ le_rfl])
  · rw [← hm _ _ _ le_rfl]
    exact hd m x
  · rw [← hm _ _ _ le_rfl] at hs
    exact ht m x s hs
  · obtain ⟨n, hN, hn⟩ := key ρs.length
    rw [← countBoundary_congr hn]
    exact hb n x z ρs hN hne hc

end FurtherProofs
