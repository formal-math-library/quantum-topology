/-
The points of the moduli spaces of punctured discs are classes of discs.
-/
import Canon.Lemmas.ContactCurves.ConormalDGA.Weight
import Canon.Lemmas.KnotContact.DiscWeight.EndpointPaths

/-!
# Points of moduli spaces

A point of a moduli space of punctured discs is the class of each disc that represents it.

* `Supplements.mem_discs_iff`: the discs that represent a point.
-/

open ContactCurves.ConormalDGA

noncomputable section

namespace Supplements

open KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {N : ℝ → Space} {hN : IsSeifertNormal K N}
  {b : unitConormal K} {path : ∀ c : ReebChord K, CappingPath b c} {D E : ConeDisc K J}
  {q₀ : ReebChord K} {q : List (ReebChord K)} {A : List (Fin 2 → ℤ)}

/-- Discs that are the same have the same chords. -/
theorem chords_eq_of_isSame (h : D.IsSame E) :
    E.positive = D.positive ∧ List.ofFn E.negative = List.ofFn D.negative := by
  obtain ⟨_, _, _, _, _, hn, hp, hi, _⟩ := h
  rw [List.ofFn_congr hn.symm]
  exact ⟨hp.symm, congrArg List.ofFn (funext fun i => (hi i).1)⟩

/-- Discs that are the same have the same classes. -/
theorem exists_hasArcClasses_of_isSame (h : D.IsSame E) {B : Fin (D.arity + 1) → Fin 2 → ℤ}
    (hB : D.HasArcClasses hN path B) :
    ∃ B', E.HasArcClasses hN path B' ∧ List.ofFn B' = List.ofFn B := by
  obtain ⟨P, β, hP⟩ := exists_fits hN path
  obtain ⟨A, hA, e, -⟩ := ContactCurves.ConormalDGA.exists_hasArcClasses_of_isSame h
    ((D.hasArcClasses_iff hP).1 hB)
  refine ⟨fun j => -A j.rev, (E.hasArcClasses_iff hP).2 (by simpa using hA), ?_⟩
  exact (congrArg (fun s : (n : ℕ) × (Fin n → Fin 2 → ℤ) => List.ofFn fun j => -s.2 j.rev)
    (List.ofFn_inj'.1 e)).trans (by simp)

/-- Every point of a moduli space is represented by a disc. -/
theorem nonempty_discs (x : PuncturedDisc J hN path q₀ q A) : (discs x).Nonempty := by
  obtain ⟨D, h⟩ := Quot.exists_rep x
  exact ⟨D.1, D.2, h⟩

/-- A disc represents at most one point. -/
theorem eq_of_mem_discs {x y : PuncturedDisc J hN path q₀ q A} (h : D ∈ discs x)
    (h' : D ∈ discs y) : x = y :=
  h.choose_spec.symm.trans h'.choose_spec

/-- **The discs that represent a point** are those that are the same as one of them. -/
theorem mem_discs_iff {x : PuncturedDisc J hN path q₀ q A} (hD : D ∈ discs x) :
    E ∈ discs x ↔ D.IsSame E := by
  obtain ⟨⟨h1, h2, B, h3, h4⟩, rfl⟩ := hD
  constructor
  · rintro ⟨hE, h⟩
    exact isSame_symm ((Equivalence.mk (r := fun D D' : {D : ConeDisc K J // D.positive = q₀ ∧
      List.ofFn D.negative = q.reverse ∧ ∃ B, D.HasArcClasses hN path B ∧ List.ofFn B = A} =>
        D.1.IsSame D'.1) (fun D => isSame_refl D.1) isSame_symm isSame_trans).eqvGen_iff.1
          (Quot.eqvGen_exact h))
  · intro h
    obtain ⟨hp, hn⟩ := chords_eq_of_isSame h
    have ⟨B', hB, e⟩ := exists_hasArcClasses_of_isSame h h3
    exact ⟨⟨hp.trans h1, hn.trans h2, B', hB, e.trans h4⟩, Quot.sound (isSame_symm h)⟩

end Supplements
