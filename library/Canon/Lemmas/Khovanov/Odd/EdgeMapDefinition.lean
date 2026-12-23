/-
The edge maps of the odd cube are those of Ozsváth, Rasmussen and Szabó.
-/
import Canon.Lemmas.Khovanov.Odd.EdgeMapCompose

/-!
# The edge maps of odd Khovanov homology

Every circle of a state is the circle through a dart or a component without crossings.  An algebra
map between the exterior algebras of two states is therefore known from its values on these
generators, and these are the terms in which the source describes the map of an edge.

## Main results

* `OddKhovanov.eq_edgeMap_iff`: the map of an edge is the only one with the source's values.
-/

namespace OddKhovanov

open Diagram

universe u

variable {R : Type u} [CommRing R] {D : PD}

/-- An algebra map between the exterior algebras of two states is the map of the circles if it
sends the circle through a dart to the circle through this dart and fixes the components without
crossings. -/
theorem eq_transferHom_iff {s t : D.State}
    (h : ∀ x y, D.dartCircle s x = D.dartCircle s y → D.dartCircle t x = D.dartCircle t y)
    (μ : CircleExterior R D s →ₐ[R] CircleExterior R D t) :
    μ = transferHom R D s t ↔ (∀ d, μ (circleGen R D s d) = circleGen R D t d) ∧
      ∀ l, μ (ExteriorAlgebra.ι R (Finsupp.single (D.loopCircle s l) 1)) =
        ExteriorAlgebra.ι R (Finsupp.single (D.loopCircle t l) 1) := by
  have hd (d : D.Dart) : transferHom R D s t (circleGen R D s d) = circleGen R D t d := by
    rw [circleGen, transferHom_ι_single, circleTransfer_dartCircle h]
    rfl
  have hl (l : Fin D.loops) := transferHom_ι_single s t (D.loopCircle s l) (1 : R)
  refine ⟨by rintro rfl; exact ⟨hd, hl⟩, fun ⟨hd', hl'⟩ => ?_⟩
  refine ExteriorAlgebra.hom_ext (Finsupp.lhom_ext' fun C => LinearMap.ext_ring ?_)
  rcases D.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨d, rfl⟩ | ⟨l, rfl⟩
  · exact (hd' d).trans (hd d).symm
  · exact (hl' l).trans (hl l).symm

/-- **The map of an edge is that of the source.**  It is the only linear map `F` such that

* if the edge merges two circles, `F` is an algebra map which sends the circle through a dart to the
  circle through this dart and fixes the components without crossings;
* if the edge splits a circle, `F (π ω) = (a₁ - a₂) ∧ ω` for every `ω`, where `a₁` and `a₂` are the
  circles at the tail and at the head of the turned arrow, and `π` is the algebra map of the reverse
  merge. -/
theorem eq_edgeMap_iff (a : Arrows D) (e : Edge D)
    (F : CircleExterior R D e.source →ₗ[R] CircleExterior R D e.target) :
    F = edgeMap R a e ↔
      (D.dartCircle e.source (e.crossing, 0) ≠ D.dartCircle e.source (e.crossing, 2) →
        ∃ μ : CircleExterior R D e.source →ₐ[R] CircleExterior R D e.target,
          μ.toLinearMap = F ∧
          (∀ d, μ (circleGen R D e.source d) = circleGen R D e.target d) ∧
          ∀ l, μ (ExteriorAlgebra.ι R (Finsupp.single (D.loopCircle e.source l) 1)) =
            ExteriorAlgebra.ι R (Finsupp.single (D.loopCircle e.target l) 1)) ∧
      (D.dartCircle e.source (e.crossing, 0) = D.dartCircle e.source (e.crossing, 2) →
        ∀ π : CircleExterior R D e.target →ₐ[R] CircleExterior R D e.source,
          (∀ d, π (circleGen R D e.target d) = circleGen R D e.source d) →
          (∀ l, π (ExteriorAlgebra.ι R (Finsupp.single (D.loopCircle e.target l) 1)) =
            ExteriorAlgebra.ι R (Finsupp.single (D.loopCircle e.source l) 1)) →
          ∀ ω, F (π ω) = (circleGen R D e.target (a.turnedTail e.crossing) -
            circleGen R D e.target (a.turnedHead e.crossing)) * ω) := by
  by_cases h : D.dartCircle e.source (e.crossing, 0) = D.dartCircle e.source (e.crossing, 2)
  · have hs := eq_transferHom_iff (R := R) (s := e.target) (t := e.source)
      fun _ _ => dartCircle_of_split e.2 h
    have he := edgeMap_collapseHom_of_isSplit (R := R) a e h
    refine ⟨?_, fun ⟨_, hF⟩ => LinearMap.ext fun ω => ?_⟩
    · rintro rfl
      refine ⟨fun h' => absurd h h', fun _ π hd hl ω => ?_⟩
      obtain rfl := (hs π).2 ⟨hd, hl⟩
      exact he ω
    · have h1 := transferHom_transferHom (R := R) (s := e.source) (t := e.source)
        (fun _ _ => dartCircle_of_split e.2 h) ω
      rw [transferHom_self, AlgHom.id_apply] at h1
      have h2 := (hs _).1 rfl
      rw [← h1]
      exact (hF h _ h2.1 h2.2 _).trans (he _).symm
  · have hm := eq_transferHom_iff (R := R) (s := e.source) (t := e.target)
      fun _ _ => dartCircle_of_merge e.2 h
    rw [edgeMap, if_neg (show ¬ e.IsSplit from h)]
    refine ⟨?_, fun ⟨hF, _⟩ => ?_⟩
    · rintro rfl
      exact ⟨fun _ => ⟨_, rfl, (hm _).1 rfl⟩, fun h' => absurd h' h⟩
    · obtain ⟨μ, rfl, hμ⟩ := hF h
      rw [(hm μ).2 hμ]

end OddKhovanov
