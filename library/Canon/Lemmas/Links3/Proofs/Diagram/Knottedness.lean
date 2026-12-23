/-
Signs of oriented codes and diagrams of non-trivial knots.
-/
import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Bridge.Proofs.Diagram.Unknotted
import Canon.Diagram.KnottednessProblem
import Canon.Other.Proofs.Knot.Diagram.Orient
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar

/-!
# Signs of oriented codes and diagrams of non-trivial knots

A planar unoriented code `Canon.UnorientedDiagram` is read as the official code
`Diagram.PD.ofUnoriented`.  A choice of the slots at which the strands come in becomes an official
orientation, with the same signs of the crossings.  The code represents a non-trivial knot exactly
when the official one is a yes-instance of the knottedness problem; codes that are not planar
represent nothing.

## Main results

* `Knottedness.exists_orientation`: the signs agree.
* `Knottedness.isKnotted_iff`: the diagrams of non-trivial knots agree.
-/

open Diagram

namespace Published3.Links.Knottedness

/-- On a planar code, a choice of the slots at which the strands come in is an official orientation,
and the official sign of a crossing is `1` where the choice gives a positive crossing and `-1`
elsewhere. -/
theorem exists_orientation (D : Canon.UnorientedDiagram) (h : D.IsPlanar)
    (incoming : Fin D.numCrossings × Fin 4 → Bool)
    (hopp : ∀ x, incoming (D.opposite x) = !incoming x)
    (hedge : ∀ x, incoming (D.edge x) = !incoming x) :
    ∃ o : (PD.ofUnoriented D h).Orientation, (∀ x, o.out x = !incoming x) ∧
      ∀ c, (PD.ofUnoriented D h).sign o c = if D.orientSign incoming c then 1 else -1 := by
  refine ⟨⟨fun x => !incoming x, fun x => congrArg (!·) (hedge x), fun x => congrArg (!·) (hopp x),
    fun _ => true⟩, fun _ => rfl, fun c => ?_⟩
  have h3 : incoming (c, 3) = !incoming (c, 1) := hopp (c, 1)
  show (if ((!incoming (c, 0)) == !incoming (c, 1)) != true then (1 : ℤ) else -1) = _
  unfold Canon.UnorientedDiagram.orientSign Canon.UnorientedDiagram.orientTurn
  cases h0 : incoming (c, 0) <;> cases h1 : incoming (c, 1) <;> simp [h1, h3]

/-- A planar code read as an official code and back is unchanged. -/
theorem toUnoriented_ofUnoriented (D : Canon.UnorientedDiagram) (h : D.IsPlanar) :
    (PD.ofUnoriented D h).toUnoriented = D := by
  have he : (PD.ofUnoriented D h).slotMap = Equiv.refl _ :=
    Equiv.ext fun x => Prod.ext rfl (add_zero _)
  have key : ∀ (e : Equiv.Perm (Fin D.numCrossings × Fin 4)) (h1 : ∀ x, e (e x) = x)
      (h2 : ∀ x, e x ≠ x), e = D.edge →
        Canon.UnorientedDiagram.mk D.numCrossings D.numFreeCircles e h1 h2 = D := by
    rintro e h1 h2 rfl
    rfl
  refine key _ _ _ ?_
  rw [he]
  exact Equiv.ext fun _ => rfl

/-- A code represents a non-trivial knot exactly when it is a knot diagram that does not represent
the trivial knot. -/
theorem isKnotted_iff_not_isUnknotted (P : PD) :
    P.toUnoriented.IsKnotted ↔ P.toUnoriented.IsKnotDiagram ∧ ¬ P.toUnoriented.IsUnknotted := by
  refine and_congr_right fun hk => ⟨?_, fun hn => ?_⟩
  · rintro ⟨L, hL, hu⟩ ⟨-, M, hM, hMu⟩
    exact hu ((hL.isIsotopicUnoriented hM (hL.numComponents_eq.symm.trans hk)).trans hMu)
  · obtain ⟨k, m, v, hv⟩ := P.isPlanar.exists_isDiagramOfPolygons
    obtain ⟨o, L, hL, -⟩ := hv.exists_isDiagramOf_ambientIsotopic
    have hr := PD.exists_isDiagramOf_iff_represents.1 ⟨o, hL⟩
    exact ⟨_, hr, fun hu => hn ⟨hk, _, hr, hu⟩⟩

/-- A code represents a non-trivial knot exactly when it is planar and is, as an official code, a
yes-instance of the knottedness problem. -/
theorem isKnotted_iff (D : Canon.UnorientedDiagram) :
    D.IsKnotted ↔ ∃ (h : D.IsPlanar) (hk : (PD.ofUnoriented D h).IsKnotDiagram),
      ⟨PD.ofUnoriented D h, hk⟩ ∈ knottednessProblem := by
  constructor
  · intro hD
    obtain ⟨-, L, hL, -⟩ := id hD
    have h := hL.isPlanar
    rw [← toUnoriented_ofUnoriented D h, isKnotted_iff_not_isUnknotted] at hD
    exact ⟨h, PD.isKnotDiagram_iff_toUnoriented.2 hD.1,
      fun hu => hD.2 (PD.isUnknotted_iff_toUnoriented.1 hu)⟩
  · rintro ⟨h, hk, hn⟩
    rw [← toUnoriented_ofUnoriented D h, isKnotted_iff_not_isUnknotted]
    exact ⟨PD.isKnotDiagram_iff_toUnoriented.1 hk,
      fun hu => hn (PD.isUnknotted_iff_toUnoriented.2 hu)⟩

end Published3.Links.Knottedness
