/-
Values of functions on braids on closed-up chords, and symbols.
-/
import Canon.Lemmas.Links2.Braid.Symbol
import Canon.Lemmas.Links2.Proofs.Braid.ChordList
import Canon.Other.Proofs.Lemmas.FiniteType.BraidSymbol.ChordValue
import Canon.Published2.Braid.Symbol

/-!
# Values on closed-up chords are values of the symbol

The proofs evaluate a function on braids at a permutation and a list of `n` chords: the value is
that of its extension by the skein relation at a singular braid with that permutation whose `n`
double points give those chords.  If the function is a Vassiliev invariant of order at most `n` of
the braids with that permutation, this is the value of its symbol at the diagram of the list.  The
list names the strands by their bottom ends, the diagram by their top ends.

## Main results

* `Published2.Links.Braid.chordValue_eq`: the values are those of the symbol.
* `Published2.Links.Braid.isSymbol_iff`: the symbol is the linear map with these values.
-/

noncomputable section

namespace Published2.Links.Braid

open _root_.Braid (SingularBraidMonoid IsVassilievOn skeinExtension)
open _root_.ChordDiagram (HorizontalAlgebra)
open Canon.FiniteType (braidExtend chordValue)
open Published2.Links.ChordDiagram

variable {R : Type*} [CommRing R] {A : Type*} [AddCommGroup A] [Module R A] {m : ℕ}

omit [Module R A] in
/-- The linear extension of a function on braids takes on the resolution of a word the value of its
extension by the skein relation at the singular braid of the word. -/
theorem braidExtend_resolution (f : Canon.BraidGroup m → A) (u : Canon.SingularWord m) :
    braidExtend f (u.resolution ℤ) =
      skeinExtension (fun b => f (Bridge.Braid.groupEquiv m b)) (singularBraid u) := by
  rw [← domCongr_desingularize_singularBraid, skeinExtension]
  induction SingularBraidMonoid.desingularize ℤ m (singularBraid u)
    using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single b r => simp [Canon.FiniteType.braidExtend_single]

/-- The chord diagram of the singular braid of a word with permutation `π` is determined by the
product of the chords of the word. -/
theorem chordDiagram_singularBraid_eq {π : Equiv.Perm (Fin m)} {u : Canon.SingularWord m}
    (hu : u.permutation = π) {l : List (Fin m × Fin m)}
    (hl : u.chordDiagram ℤ = (l.map fun p => Canon.chord p.1 p.2).prod) :
    SingularBraidMonoid.chordDiagram R m (singularBraid u) =
      (l.map fun p => officialChord R m (π p.1) (π p.2)).prod := by
  have h := isInfinitesimalBraidFamily_officialChord R m
  have hT : Canon.IsInfinitesimalBraidFamily fun i j => officialChord R m (π i) (π j) :=
    { symm := fun i j => h.symm _ _
      diag := fun i => h.diag _
      disjoint := fun h₁ h₂ h₃ h₄ h₅ h₆ => h.disjoint (π.injective.ne h₁) (π.injective.ne h₂)
        (π.injective.ne h₃) (π.injective.ne h₄) (π.injective.ne h₅) (π.injective.ne h₆)
      fourTerm := fun h₁ h₂ h₃ => h.fourTerm (π.injective.ne h₁) (π.injective.ne h₂)
        (π.injective.ne h₃) }
  rw [Canon.SingularWord.chordDiagram_eq_prod] at hl
  have := congrArg (Canon.HorizontalChordAlgebra.lift (R := ℤ) _ hT) hl
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map] at this
  simp only [Function.comp_def, Canon.HorizontalChordAlgebra.lift_chord] at this
  rw [chordDiagram_singularBraid, hu, ← this, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun p _ =>
    Canon.HorizontalChordAlgebra.lift_chord _ _ _ _)

/-- **Values on closed-up chords are values of the symbol.**  Let `W` be the symbol of the function
`f m`, as an invariant of order at most `n` of the braids with permutation `π`.  For every list of
`n` chords the value of `f` is that of `W` at the diagram of the list, the strand with bottom end
`s` renamed by its top end `π s`. -/
theorem chordValue_eq (f : ∀ m, Canon.BraidGroup m → A) {n : ℕ} {π : Equiv.Perm (Fin m)}
    {W : HorizontalAlgebra R m →ₗ[R] A}
    (hW : Braid.IsSymbol π n (fun b => f m (Bridge.Braid.groupEquiv m b)) W)
    {l : List (Fin m × Fin m)} (hl : l.length = n) :
    chordValue f n m π l = W (l.map fun p => officialChord R m (π p.1) (π p.2)).prod := by
  by_cases h : ∃ u : Canon.SingularWord m, u.permutation = π ∧ u.doublePoints = n ∧
      u.chordDiagram ℤ = (l.map fun p => Canon.chord p.1 p.2).prod
  · obtain ⟨h₁, h₂, h₃⟩ := h.choose_spec
    rw [chordValue, dif_pos h, braidExtend_resolution, ← chordDiagram_singularBraid_eq h₁ h₃]
    exact (hW _ ((toPerm_singularBraid _).trans h₁) ((doublePoints_singularBraid _).trans h₂)).symm
  · obtain ⟨p, hp, he⟩ : ∃ p ∈ l, p.1 = p.2 := by
      by_contra! hne
      obtain ⟨u, h₁, h₂, h₃⟩ := Canon.SingularWord.exists_word_prod π l hne
      exact h ⟨u, h₁, h₂.trans hl, h₃⟩
    rw [chordValue, dif_neg h, List.prod_eq_zero (List.mem_map.2 ⟨p, hp, by
      rw [he, (isInfinitesimalBraidFamily_officialChord R m).diag]⟩), map_zero]

/-- **The symbol is the linear map with these values.**  Let the function `f m` be a Vassiliev
invariant of order at most `n` of the braids with permutation `π`.  A linear map on horizontal
chord diagrams is its symbol exactly when it takes the values of `f` at all lists of `n` chords. -/
theorem isSymbol_iff (f : ∀ m, Canon.BraidGroup m → A) {n : ℕ} {π : Equiv.Perm (Fin m)}
    (hf : IsVassilievOn π n fun b => f m (Bridge.Braid.groupEquiv m b))
    (W : HorizontalAlgebra R m →ₗ[R] A) :
    Braid.IsSymbol π n (fun b => f m (Bridge.Braid.groupEquiv m b)) W ↔
      ∀ l : List (Fin m × Fin m), l.length = n → chordValue f n m π l =
        W (l.map fun p => officialChord R m (π p.1) (π p.2)).prod := by
  refine ⟨fun hW l hl => chordValue_eq f hW hl, fun h x hx hn => ?_⟩
  obtain ⟨W', hW'⟩ := _root_.Braid.exists_apply_chordDiagram_eq_skeinExtension R hf
  obtain ⟨u, rfl⟩ := singularBraid_surjective m x
  have hl : u.chordList.length = n := by
    rw [Canon.SingularWord.length_chordList, ← doublePoints_singularBraid, hn]
  rw [← hW' _ hx hn, chordDiagram_singularBraid_eq ((toPerm_singularBraid u).symm.trans hx)
    (Canon.SingularWord.chordDiagram_eq_prod ℤ u), ← h _ hl, chordValue_eq f hW' hl]

end Published2.Links.Braid

end
