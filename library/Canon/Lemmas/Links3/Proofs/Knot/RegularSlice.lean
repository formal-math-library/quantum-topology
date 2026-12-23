import Canon.Bridge.Proofs.Knot.Cobordism
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Column
import Canon.Published3.LinkCobordism.RegularSlice

/-!
# Regular projections of the time slices of a link cobordism

Two descriptions of the projected time slices of a link cobordism agree at all times from `0` to
`1`.  The proofs take the cobordism to be a surface in the slab `ℝ³ × [0, 1]`
(`Knot.LinkCobordism.toSlab`) and use the plane spanned by its tangent directions; the official
surfaces are prolonged by cylinders beyond the slab, and their tangent cones are planes.

## Main results

* `Published3.Links.RegularSlice.isTransverseCrossing_iff`: crossings of the projection.
* `Published3.Links.RegularSlice.isGenericOver_iff`: regular projections over a region of the plane.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set
open Canon (SpaceTime tangentSpan shadowPoint)

namespace Published3.Links.RegularSlice

variable {n₀ n₁ : ℕ}
  {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  (S : Knot.LinkCobordism L₀ L₁)

/-- The tangent cone of the prolonged surface at a point in the slab is the plane spanned by the
tangent directions of the surface in the slab. -/
theorem tangentConeAt_carrier {p : SpaceTime} (hp : p ∈ S.surface) :
    tangentConeAt ℝ S.carrier p = tangentSpan S.toSlab.carrier p := by
  obtain ⟨V, φ, h, q, hq, rfl⟩ := S.exists_chart' p hp.1
  rw [S.carrier_toSlab, S.tangentSpan_surface h hq hp]
  refine (h.tangentConeAt_subset_range (by simp) hq).antisymm ?_
  rintro _ ⟨z, rfl⟩
  have hz : z ∈ tangentConeAt ℝ V q := by
    rw [tangentConeAt_of_mem_nhds (h.isOpen.mem_nhds hq)]
    exact mem_univ z
  exact tangentConeAt_mono (image_subset_iff.2 fun x hx => h.mapsTo hx)
    ((h.differentiableAt hq).hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone hz)

/-- The point of the plane below a point of space, in the two notations. -/
theorem vertProj_eq_iff {x y : EuclideanSpace ℝ (Fin 3)} {t : ℝ} :
    Diagram.vertProj x = Diagram.vertProj y ↔ shadowPoint (x, t) = shadowPoint (y, t) := by
  simp [Diagram.vertProj, shadowPoint]

/-- Two vectors of space have independent projections exactly when their cross product is not
zero. -/
theorem linearIndependent_vertProj_iff {v w : EuclideanSpace ℝ (Fin 3)} :
    LinearIndependent ℝ ![Diagram.vertProj v, Diagram.vertProj w] ↔
      Canon.Link.planeCross (shadowPoint (v, 0)) (shadowPoint (w, 0)) ≠ 0 := by
  have key : ∀ a b : ℝ, a • Diagram.vertProj v + b • Diagram.vertProj w = 0 ↔
      a * v 0 + b * w 0 = 0 ∧ a * v 1 + b * w 1 = 0 := fun a b => by
    rw [PiLp.ext_iff, Fin.forall_fin_two]
    simp [Diagram.vertProj]
  simp only [LinearIndependent.pair_iff, key, Canon.Link.planeCross, shadowPoint]
  constructor
  · intro h h0
    obtain ⟨h1, h2⟩ := h (w 1) (-v 1) ⟨by linarith, by ring⟩
    obtain ⟨h3, h4⟩ := h (w 0) (-v 0) ⟨by ring, by linarith⟩
    exact one_ne_zero (h 1 0 ⟨by linarith, by linarith⟩).1
  · rintro h a b ⟨h1, h2⟩
    constructor
    · refine (mul_eq_zero.1 (?_ : a * (v 0 * w 1 - v 1 * w 0) = 0)).resolve_right h
      linear_combination w 1 * h1 - w 0 * h2
    · refine (mul_eq_zero.1 (?_ : b * (v 0 * w 1 - v 1 * w 0) = 0)).resolve_right h
      linear_combination v 0 * h2 - v 1 * h1

/-- A set has at most two points exactly when of any three of its points two are equal. -/
theorem encard_le_two_iff {α : Type*} {s : Set α} :
    s.encard ≤ 2 ↔ ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x = y ∨ x = z ∨ y = z := by
  constructor
  · intro h x hx y hy z hz
    by_contra hne
    simp only [not_or] at hne
    have h3 : ({x, y, z} : Set α).encard = 3 :=
      encard_eq_three.2 ⟨x, y, z, hne.1, hne.2.1, hne.2.2, rfl⟩
    have := (encard_le_encard (s := {x, y, z}) (t := s) (by
      rintro _ (rfl | rfl | rfl) <;> assumption)).trans h
    rw [h3] at this
    exact absurd this (by decide)
  · intro h
    by_contra hlt
    obtain ⟨u, hu, h3⟩ := exists_subset_encard_eq (k := 3) (Order.add_one_le_of_lt (not_le.1 hlt))
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := encard_eq_three.1 h3
    rcases h x (hu (by simp)) y (hu (by simp)) z (hu (by simp)) with h | h | h
    exacts [hxy h, hxz h, hyz h]

variable {S} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)

include ht

/-- The tangent vectors of a slice are the horizontal tangent vectors of the surface. -/
theorem mem_sliceTangent_iff {x v : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ LinkCobordism.timeSlice S t) :
    v ∈ LinkCobordism.sliceTangent S t x ↔ (v, (0 : ℝ)) ∈ tangentSpan S.toSlab.carrier (x, t) := by
  rw [← SetLike.mem_coe, ← tangentConeAt_carrier S ⟨hx, ht⟩]
  rfl

/-- **Crossings of the projected slices agree**: two points of a slice form a transverse crossing
exactly when they are different points over one point of the plane and the projected slices cross
there. -/
theorem isTransverseCrossing_iff {x y : EuclideanSpace ℝ (Fin 3)} :
    LinkCobordism.IsTransverseCrossing S t x y ↔ (x, t) ∈ S.toSlab.carrier ∧
      (y, t) ∈ S.toSlab.carrier ∧ x ≠ y ∧ shadowPoint (x, t) = shadowPoint (y, t) ∧
        S.toSlab.CrossesAt (x, t) (y, t) := by
  constructor
  · rintro ⟨hx, hy, hne, hxy, h⟩
    refine ⟨⟨hx, ht⟩, ⟨hy, ht⟩, hne, vertProj_eq_iff.1 hxy, ?_⟩
    rintro ⟨v, _⟩ hv ⟨w, _⟩ hw rfl rfl hc
    by_contra hvw
    simp only [Prod.mk_eq_zero, and_true, not_or] at hvw
    exact linearIndependent_vertProj_iff.1 (h v ((mem_sliceTangent_iff ht hx).2 hv) w
      ((mem_sliceTangent_iff ht hy).2 hw) hvw.1 hvw.2) hc
  · rintro ⟨hx, hy, hne, hxy, h⟩
    refine ⟨hx.1, hy.1, hne, vertProj_eq_iff.2 hxy, fun v hv w hw hv0 hw0 => ?_⟩
    refine linearIndependent_vertProj_iff.2 fun hc => ?_
    rcases h _ ((mem_sliceTangent_iff ht hx.1).1 hv) _ ((mem_sliceTangent_iff ht hy.1).1 hw) rfl rfl
      hc with h | h
    · exact hv0 (congrArg Prod.fst h)
    · exact hw0 (congrArg Prod.fst h)

/-- **Regular projections of slices agree**: at the times of the slab, the picture of the slice is
in general position over a region of the plane exactly when the slice has a regular projection
there. -/
theorem isGenericOver_iff {U : Set (ℝ × ℝ)} :
    S.toSlab.IsGenericOver t U ↔
      LinkCobordism.HasRegularProjectionOver S t {p | (p 0, p 1) ∈ U} := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x hx hU => ?_, fun x hx hU v hv hv0 h0 => ?_, fun x hx y hy hne hxy hU => ?_,
      fun p hp => encard_le_two_iff.2 ?_⟩
    · by_contra hc
      simp only [not_exists, not_and, not_not, tangentConeAt_carrier S ⟨hx, ht⟩] at hc
      exact (h1 (x, t) ⟨⟨hx, ht⟩, rfl, hU⟩).1 ⟨⟨hx, ht⟩, hc⟩
    · have := (h1 (x, t) ⟨⟨hx, ht⟩, rfl, hU⟩).2 (v, 0) ((mem_sliceTangent_iff ht hx).1 hv) rfl
        (by simpa [Diagram.vertProj, shadowPoint, PiLp.ext_iff] using h0)
      exact hv0 (congrArg Prod.fst this)
    · exact (isTransverseCrossing_iff ht).2 ⟨⟨hx, ht⟩, ⟨hy, ht⟩, hne, vertProj_eq_iff.1 hxy,
        h2 (x, t) ⟨⟨hx, ht⟩, rfl, hU⟩ (y, t) ⟨⟨hy, ht⟩, rfl, vertProj_eq_iff.1 hxy ▸ hU⟩
          (vertProj_eq_iff.1 hxy) fun h => hne (congrArg Prod.fst h)⟩
    · rintro x ⟨hx, rfl⟩ y ⟨hy, hxy⟩ z ⟨hz, hxz⟩
      have hxy := vertProj_eq_iff (t := t).1 hxy.symm
      have hxz := vertProj_eq_iff (t := t).1 hxz.symm
      simpa using h3 (x, t) ⟨⟨hx, ht⟩, rfl, hp⟩ (y, t) ⟨⟨hy, ht⟩, rfl, hxy ▸ hp⟩ (z, t)
        ⟨⟨hz, ht⟩, rfl, hxz ▸ hp⟩ hxy hxz
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨x, _⟩ ⟨hx, rfl, hU⟩
      refine ⟨fun hc => ?_, ?_⟩
      · obtain ⟨w, hw, hw2⟩ := h1 x hx.1 hU
        rw [tangentConeAt_carrier S hx] at hw
        exact hw2 (hc.2 w hw)
      · rintro ⟨v, _⟩ hv rfl h0
        by_contra hv0
        refine h2 x hx.1 hU v ((mem_sliceTangent_iff ht hx.1).2 hv)
          (fun h => hv0 (by rw [h]; rfl)) ?_
        simpa [Diagram.vertProj, shadowPoint, PiLp.ext_iff] using h0
    · rintro ⟨x, _⟩ ⟨hx, rfl, hU⟩ ⟨y, _⟩ ⟨hy, rfl, -⟩ hxy hne
      exact ((isTransverseCrossing_iff ht).1 (h3 x hx.1 y hy.1 (fun h => hne (by rw [h]))
        (vertProj_eq_iff.2 hxy) hU)).2.2.2.2
    · rintro ⟨x, _⟩ ⟨hx, rfl, hU⟩ ⟨y, _⟩ ⟨hy, rfl, -⟩ ⟨z, _⟩ ⟨hz, rfl, -⟩ hxy hxz
      simpa using encard_le_two_iff.1 (h4 (Diagram.vertProj x) hU) x ⟨hx.1, rfl⟩ y
        ⟨hy.1, (vertProj_eq_iff.2 hxy).symm⟩ z ⟨hz.1, (vertProj_eq_iff.2 hxz).symm⟩

end Published3.Links.RegularSlice
