/-
The complement of the Borromean rings in the 3-sphere is an orbit space of hyperbolic 3-space.
-/
import Canon.Lemmas.Topology.ClosedFamily
import Canon.Lemmas.Hyperbolic.Borromean.Cube
import Canon.Lemmas.Hyperbolic.Borromean.Orbit
import Canon.Lemmas.Knot.BorromeanOctant
import Canon.Lemmas.Knot.BorromeanSigns
import Canon.Lemmas.MeasureTheory.DisjointTranslates
import Canon.Lemmas.Topology.ProperlyDiscontinuous

/-!
# The complement of the Borromean rings

The three coordinate hyperplanes `x₀ = 0`, `x₁ = 0`, `x₂ = 0` cut the unit sphere of `ℝ⁴` into
eight octants, and the Borromean rings `Knot.borromeanRings` meet each octant in three arcs, one
in each of its three faces.  An octant without these arcs is homeomorphic to a cube without
three pairwise skew edges, and so is the chamber of the reflection group
`Hyperbolic.Borromean.labelled`, a right-angled polyhedron of hyperbolic 3-space with three
cusps; the faces of the octant correspond to the pairs of faces of the chamber of one colour.
The complement of the link is covered by the eight octants, glued along their faces by the
changes of sign of the coordinates; the orbit space of the group `Hyperbolic.Borromean.group` is
covered by eight copies of the chamber, glued along the faces by the reflections.  The two
gluings agree, so the two spaces are homeomorphic.

## Main statements

* `Knot.exists_homeomorph_octant_chamber`: the octant without the link is the chamber.
* `Knot.nonempty_homeomorph_complement_borromeanRings`: the complement of the Borromean rings is
  homeomorphic to the orbit space of `Hyperbolic.Borromean.group`.
* `Knot.exists_completeStructure_complement_borromeanRings`: the complement of the Borromean rings
  has a complete hyperbolic structure of finite volume.
-/

open Metric MeasureTheory

noncomputable section

namespace Knot

open Hyperbolic.Borromean

/-- The octant of the 3-sphere without the Borromean rings is homeomorphic to the chamber of the
reflection group, by a homeomorphism under which the face of the octant on which the coordinate
`i` vanishes corresponds to the two planes of colour `i`. -/
theorem exists_homeomorph_octant_chamber :
    ∃ Θ : ↥(octant \ borromeanRings.carrier) ≃ₜ ↥chamber,
      ∀ (p : ↥(octant \ borromeanRings.carrier)) (i : Fin 3),
        (Θ p : Hyperbolic.UpperHalfSpace) ∈ wall i ↔
          ((p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) i.castSucc
            = 0 := by
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_cube_chamber
  obtain ⟨Φ, hΦ, hΦc⟩ := exists_homeomorph_cube_octant
  have h1 : ∀ c : ↥(cube \ skewEdges),
      (Φ ⟨c.1, c.2.1⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
        octant \ borromeanRings.carrier := fun c =>
    ⟨(Φ _).2, fun hL => c.2.2 ((hΦc _).1 ((mem_carrier_borromeanRings_iff _).1 hL))⟩
  have h2 : ∀ y : ↥(octant \ borromeanRings.carrier),
      (Φ.symm ⟨y.1, y.2.1⟩ : Fin 3 → ℝ) ∈ cube \ skewEdges := fun y =>
    ⟨(Φ.symm _).2, fun hE => y.2.2 ((mem_carrier_borromeanRings_iff _).2 (by
      have := (hΦc (Φ.symm ⟨y.1, y.2.1⟩)).2 hE
      rwa [Φ.apply_symm_apply] at this))⟩
  let Φ' : ↥(cube \ skewEdges) ≃ₜ ↥(octant \ borromeanRings.carrier) :=
    { toFun := fun c => ⟨(Φ ⟨c.1, c.2.1⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), h1 c⟩
      invFun := fun y => ⟨(Φ.symm ⟨y.1, y.2.1⟩ : Fin 3 → ℝ), h2 y⟩
      left_inv := fun c => by
        apply Subtype.ext
        simp
      right_inv := fun y => by
        apply Subtype.ext
        simp
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_subtype_val.comp (Φ.continuous.comp ?_)) _
        exact Continuous.subtype_mk continuous_subtype_val _
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_subtype_val.comp (Φ.symm.continuous.comp ?_)) _
        exact Continuous.subtype_mk continuous_subtype_val _ }
  refine ⟨Φ'.symm.trans Ψ, fun p i => ?_⟩
  have h3 : (Φ ⟨(Φ'.symm p).1, (Φ'.symm p).2.1⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      p.1 := congrArg Subtype.val (Φ'.apply_symm_apply p)
  rw [Homeomorph.trans_apply, hΨ, ← hΦ ⟨(Φ'.symm p).1, (Φ'.symm p).2.1⟩ i, h3]

/-- The complement of the Borromean rings in the 3-sphere is homeomorphic to the orbit space of
hyperbolic 3-space by the group of products of reflections in the faces of the chamber with an
even number of factors of each colour. -/
theorem nonempty_homeomorph_complement_borromeanRings :
    Nonempty (↥borromeanRings.complement ≃ₜ
      MulAction.orbitRel.Quotient Hyperbolic.Borromean.group Hyperbolic.UpperHalfSpace) := by
  obtain ⟨Θ, hΘ⟩ := exists_homeomorph_octant_chamber
  obtain ⟨h, hc, hcl, hs, hfib⟩ := exists_closed_cover_complement
  obtain ⟨g, gc, gcl, gs, gfib⟩ := exists_closed_cover_orbit
  obtain ⟨F, -⟩ := exists_homeomorph_of_isClosedMap_family (g := fun ε p => g ε (Θ p)) hc hcl hs
    (fun ε => (gc ε).comp Θ.continuous) (fun ε => (gcl ε).comp Θ.isClosedMap)
    (fun q => by
      obtain ⟨ε, p, hp⟩ := gs q
      exact ⟨ε, Θ.symm p, by rw [Θ.apply_symm_apply, hp]⟩)
    (fun ε ε' s t => by
      rw [hfib, gfib, Θ.injective.eq_iff]
      exact and_congr_right fun _ => forall_congr' fun i => imp_congr_right fun _ => (hΘ s i).symm)
  exact ⟨F⟩

/-- The complement of the Borromean rings in the 3-sphere has a complete hyperbolic structure of
finite volume, with the group `Hyperbolic.Borromean.group`: this group acts freely and properly
discontinuously on hyperbolic 3-space, its orbit space is homeomorphic to the complement of the
link, and a set of finite volume, made of eight copies of the chamber, meets all its orbits. -/
theorem exists_completeStructure_complement_borromeanRings :
    ∃ S : Hyperbolic.CompleteStructure ↥borromeanRings.complement,
      S.Γ = Hyperbolic.Borromean.group ∧ S.volume < ⊤ := by
  obtain ⟨e⟩ := nonempty_homeomorph_complement_borromeanRings
  obtain ⟨F, hFm, hFv, hF⟩ := exists_measurableSet_volume_lt_top
  have hfin : ∀ (c : Hyperbolic.UpperHalfSpace) (r : ℝ), {g : group |
      ((fun p => g • p) '' closedBall c r ∩ closedBall c r).Nonempty}.Finite := fun c r =>
    ((finite_group_closedBall_inter c r).preimage Subtype.val_injective.injOn).subset
      fun g hg => ⟨g.2, hg⟩
  have : Countable group :=
    have : Nonempty Hyperbolic.UpperHalfSpace := ⟨Hyperbolic.UpperHalfSpace.mk 0 1 one_pos⟩
    countable_of_finite_closedBall hfin
  have : MeasurableConstSMul group Hyperbolic.UpperHalfSpace :=
    ⟨fun g => g.1.continuous.measurable⟩
  have : SMulInvariantMeasure group Hyperbolic.UpperHalfSpace
      (volume : Measure Hyperbolic.UpperHalfSpace) :=
    ⟨fun g _ hs => (Hyperbolic.UpperHalfSpace.measurePreserving_isometryEquiv g.1).measure_preimage
      hs.nullMeasurableSet⟩
  refine ⟨⟨group, fun g hg p h => eq_one_of_mem_group_of_apply_eq hg h,
    finite_group_closedBall_inter, e⟩, rfl, lt_of_le_of_lt (iSup₂_le fun B hB => ?_) hFv⟩
  refine measure_le_of_forall_disjoint_of_covers (G := group) hB.1
    (fun g hg => hB.2 g g.2 fun h => hg (Subtype.ext h)) hFm fun p => ?_
  obtain ⟨g, hg, h⟩ := hF p
  exact ⟨⟨g, hg⟩, h⟩

end Knot
