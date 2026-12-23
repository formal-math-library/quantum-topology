/-
Sets of classes of 1-morphisms with both adjoints in the set.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Device.Cells
import Canon.Published2.HigherCat.AdjointClosed

/-!
# Sets of path components closed under adjoints

The proofs on framed field theories of fusion categories ask of a set of path components of the
space of 1-morphisms that every member have both adjoints in the set, given by adjunction cells and
up to paths (`FusionFieldTheory.Dualizable.HasAdjointsIn`).  When the simplicial space of
2-morphisms is complete, invertible 2-morphisms are the same as paths, and the condition says that
the 1-morphisms in the given components are closed under adjoints
(`Published2.HigherCat.IsAdjointClosed`).
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart (π₀_eq_of_isIso_arrow)

namespace Published2.Links.HigherCat

/-- **When the simplicial space of 2-morphisms is complete, a set of path components of 1-morphisms
has adjoints in itself in the sense of the proofs if and only if the set of all 1-morphisms in these
components is closed under adjoints.** -/
theorem hasAdjointsIn_iff_isAdjointClosed {Y : SimplicialObject (SimplicialObject SSet.{0})}
    (hc : IsCompleteSegalSpace (Y _⦋1⦌)) (S : Set (SSet.π₀ ((Y _⦋1⦌) _⦋0⦌))) :
    FusionFieldTheory.Dualizable.HasAdjointsIn Y S ↔
      Published2.HigherCat.IsAdjointClosed Y (SSet.π₀.mk ⁻¹' S) := by
  have : SSet.KanComplex ((Y _⦋1⦌) _⦋0⦌) := hc.1.kanComplex_obj (op ⦋0⦌)
  have path : ∀ {x y : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌},
      (∃ e : HoArrow (Y _⦋1⦌), e.IsIso ∧ e.src = x ∧ e.tgt = y) ↔
        SSet.π₀.mk y = SSet.π₀.mk x := fun {x y} =>
    ⟨fun ⟨e, he, hx, hy⟩ => hx ▸ hy ▸ (π₀_eq_of_isIso_arrow hc e he).symm,
      fun h => exists_isIso_of_π₀_eq h.symm⟩
  have pair : ∀ l r : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌, AdmitsAdjoints.IsAdjointPair Y l r ↔
      ∃ ω, AdmitsAdjoints.IsAdjunctionCell Y ω ∧ SSet.π₀.mk (edgeOf Y ω 1 2) = SSet.π₀.mk l ∧
        SSet.π₀.mk (edgeOf Y ω 2 3) = SSet.π₀.mk r := fun l r =>
    exists_congr fun ω => and_congr_right fun _ => and_congr path path
  refine SSet.π₀.mk_surjective.forall.trans (forall_congr' fun f => forall_congr' fun _ =>
    and_comm.trans (and_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩))
  · rintro ⟨ω, hω, e, h⟩
    exact ⟨edgeOf Y ω 1 2, h, (pair _ _).2 ⟨ω, hω, rfl, e⟩⟩
  · rintro ⟨l, hl, h⟩
    obtain ⟨ω, hω, e, e'⟩ := (pair _ _).1 h
    exact ⟨ω, hω, e', by rw [e]; exact hl⟩
  · rintro ⟨ω, hω, e, h⟩
    exact ⟨edgeOf Y ω 2 3, h, (pair _ _).2 ⟨ω, hω, e, rfl⟩⟩
  · rintro ⟨r, hr, h⟩
    obtain ⟨ω, hω, e, e'⟩ := (pair _ _).1 h
    exact ⟨ω, hω, e, by rw [e']; exact hr⟩

end Published2.Links.HigherCat
