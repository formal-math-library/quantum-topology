import Canon.LanglandsStatement.SatakeFunctor.RootSet

/-!
# The parts of a split run

When a run is split, the earlier part is an initial segment of it and the later part a final one,
and either part determines the other.

## Main results

* `LanglandsTheory.RootSplit.mem_left_of_transGen`: the first part is an initial segment.
* `LanglandsTheory.RootSplit.mem_right_of_transGen`: the second part is a final segment.
* `LanglandsTheory.RootSplit.right_eq_diff`: the second part is the rest.
-/

universe w

open InfinityCat

namespace LanglandsTheory.RootSplit

open LanglandsStatement FactorisationOperation

variable {ρ : FactorisationOperation.{w}} {D₁ D₂ D₃ : RootSet ρ}

/-- What comes in a run before a member of the first part is in the first part. -/
theorem mem_left_of_transGen (h : RootSet.IsSplit D₁ D₂ D₃) {a b : Fin ρ.src.index.card}
    (ha : a ∈ D₃.carrier) (hb : b ∈ D₁.carrier) (hab : Relation.TransGen (Precedes ρ) a b) :
    a ∈ D₁.carrier := by
  revert ha
  induction hab using Relation.TransGen.head_induction_on with
  | single hs =>
    exact fun ha => (h.mem_or_mem ha).resolve_right fun ha' => h.not_precedes hb ha' hs
  | head hs hp ih =>
    exact fun ha => (h.mem_or_mem ha).resolve_right fun ha' =>
      h.not_precedes (ih (D₃.mem_of_between ha (h.subset_left hb) (.single hs) hp)) ha' hs

/-- What comes in a run after a member of the second part is in the second part. -/
theorem mem_right_of_transGen (h : RootSet.IsSplit D₁ D₂ D₃) {a b : Fin ρ.src.index.card}
    (ha : a ∈ D₂.carrier) (hb : b ∈ D₃.carrier) (hab : Relation.TransGen (Precedes ρ) a b) :
    b ∈ D₂.carrier :=
  (h.mem_or_mem hb).resolve_left fun hb' => Set.disjoint_left.1 h.disjoint
    (mem_left_of_transGen h (h.subset_right ha) hb' hab) ha

/-- The second part is what the first leaves of the run. -/
theorem right_eq_diff (h : RootSet.IsSplit D₁ D₂ D₃) :
    D₂.carrier = D₃.carrier \ D₁.carrier :=
  Set.ext fun _ => ⟨fun ha => ⟨h.subset_right ha, fun h₁ => Set.disjoint_left.1 h.disjoint h₁ ha⟩,
    fun ha => (h.mem_or_mem ha.1).resolve_left ha.2⟩

/-- Two parts with a common member are no split. -/
theorem not_isSplit_of_mem {a : Fin ρ.src.index.card} (h₁ : a ∈ D₁.carrier)
    (h₂ : a ∈ D₂.carrier) : ¬ RootSet.IsSplit D₁ D₂ D₃ :=
  fun h => Set.disjoint_left.1 h.disjoint h₁ h₂

end LanglandsTheory.RootSplit
