import Canon.Lemmas.ChordDiagram.Horizontal
import Canon.Other.Proofs.FiniteType.DrinfeldKohno

/-!
# The algebra of horizontal chord diagrams

The algebra of horizontal chord diagrams on `m` strands that the proofs on associators and on the
Kontsevich integral use, `Canon.HorizontalChordAlgebra`, is isomorphic to the official algebra
`ChordDiagram.HorizontalAlgebra`. The isomorphism takes the chord between two strands to the chord
between them, and the combinations of diagrams with `d` chords to those with `d` chords.

## Main definitions and results

* `Published2.Links.ChordDiagram.horizontalEquiv`
* `Published2.Links.ChordDiagram.map_degree_horizontalEquiv`
-/

noncomputable section

namespace Published2.Links.ChordDiagram

open _root_.ChordDiagram

variable (R : Type*) [CommRing R] (m : ℕ)

/-- The official chords, with zero for a chord from a strand to itself. -/
def officialChord (i j : Fin m) : HorizontalAlgebra R m :=
  if h : i ≠ j then HorizontalAlgebra.chord R i j h else 0

variable {m}

/-- The official chord between two distinct strands. -/
theorem officialChord_of_ne {i j : Fin m} (h : i ≠ j) :
    officialChord R m i j = HorizontalAlgebra.chord R i j h :=
  dif_pos h

variable (m)

/-- The official chords satisfy the infinitesimal pure braid relations of the proofs. -/
theorem isInfinitesimalBraidFamily_officialChord :
    Canon.IsInfinitesimalBraidFamily (officialChord R m) where
  symm i j := by
    by_cases h : i = j
    · rw [h]
    · rw [officialChord_of_ne R h, officialChord_of_ne R (Ne.symm h),
        HorizontalAlgebra.chord_comm]
  diag i := dif_neg fun h ↦ h rfl
  disjoint hij hkl hik hil hjk hjl := by
    rw [officialChord_of_ne R hij, officialChord_of_ne R hkl]
    exact HorizontalAlgebra.chord_mul_chord_of_disjoint _ _ _ _ hij hkl hik hil hjk hjl
  fourTerm hij hik hjk := by
    rw [officialChord_of_ne R hij, officialChord_of_ne R hik, officialChord_of_ne R hjk]
    exact HorizontalAlgebra.chord_mul_add _ _ _ hij hik hjk

/-- The two algebras of horizontal chord diagrams on `m` strands are isomorphic, for all `m` and
over every commutative ring. -/
def horizontalEquiv : Canon.HorizontalChordAlgebra R m ≃ₐ[R] HorizontalAlgebra R m :=
  AlgEquiv.ofAlgHom
    (Canon.HorizontalChordAlgebra.lift _ (isInfinitesimalBraidFamily_officialChord R m))
    (HorizontalAlgebra.liftFamily Canon.chord Canon.chord_comm
      (fun _ _ _ _ hil hjl ↦ (Canon.commute_chord_add hil hjl).eq)
      fun _ _ _ _ _ _ hil him hjl hjm ↦ (Canon.commute_chord hil him hjl hjm).eq)
    (HorizontalAlgebra.algHom_ext fun c ↦ by
      obtain ⟨s, hs⟩ := c
      induction s using Sym2.ind with
      | _ i j =>
        have h : i ≠ j := fun h ↦ hs (Sym2.mk_isDiag_iff.2 h)
        change Canon.HorizontalChordAlgebra.lift _ _ (HorizontalAlgebra.liftFamily _ _ _ _
          (HorizontalAlgebra.chord R i j h)) = HorizontalAlgebra.chord R i j h
        rw [HorizontalAlgebra.liftFamily_chord, Canon.HorizontalChordAlgebra.lift_chord,
          officialChord_of_ne R h])
    (Canon.HorizontalChordAlgebra.algHom_ext fun i j ↦ by
      rw [AlgHom.comp_apply, Canon.HorizontalChordAlgebra.lift_chord, AlgHom.id_apply]
      by_cases h : i = j
      · subst h
        rw [(isInfinitesimalBraidFamily_officialChord R m).diag, map_zero, Canon.chord_self]
      · rw [officialChord_of_ne R h, HorizontalAlgebra.liftFamily_chord])

variable {m}

/-- The chord between two distinct strands goes to the official chord between them. -/
@[simp]
theorem horizontalEquiv_chord {i j : Fin m} (h : i ≠ j) :
    horizontalEquiv R m (Canon.chord i j) = HorizontalAlgebra.chord R i j h :=
  (Canon.HorizontalChordAlgebra.lift_chord _ _ i j).trans (officialChord_of_ne R h)

/-- The official chord between two distinct strands comes from the chord between them. -/
@[simp]
theorem horizontalEquiv_symm_chord {i j : Fin m} (h : i ≠ j) :
    (horizontalEquiv R m).symm (HorizontalAlgebra.chord R i j h) = Canon.chord i j := by
  rw [← horizontalEquiv_chord, AlgEquiv.symm_apply_apply]

variable (m)

/-- The combinations of diagrams with `d` chords go to the official combinations of diagrams with
`d` chords. -/
theorem map_degree_horizontalEquiv (d : ℕ) :
    (Canon.HorizontalChordAlgebra.degree R m d).map (horizontalEquiv R m).toLinearMap =
      HorizontalAlgebra.gradedPart R m d := by
  have h1 : (Submodule.span R (Set.range fun p : Fin m × Fin m ↦
      (Canon.chord p.1 p.2 : Canon.HorizontalChordAlgebra R m))).map
        (horizontalEquiv R m).toLinearMap =
        Submodule.span R (Set.range (HorizontalAlgebra.ι R)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨⟨i, j⟩, rfl⟩
      by_cases h : i = j
      · subst h
        simp
      · refine Submodule.subset_span ⟨Chord.mk i j h, ?_⟩
        exact (horizontalEquiv_chord R h).symm
    · rintro _ ⟨⟨s, hs⟩, rfl⟩
      induction s using Sym2.ind with
      | _ i j =>
        have h : i ≠ j := fun h ↦ hs (Sym2.mk_isDiag_iff.2 h)
        exact Submodule.subset_span ⟨(i, j), horizontalEquiv_chord R h⟩
  rw [Canon.HorizontalChordAlgebra.degree, HorizontalAlgebra.gradedPart_eq_pow, ← h1]
  exact Submodule.map_pow _ (horizontalEquiv R m).toAlgHom d

end Published2.Links.ChordDiagram

end
