/-
Polygons on a marked surface, in the proofs and in the library.
-/
import Canon.Lemmas.MarkedSurface.RegularPolygonFrontier
import Canon.Lemmas.TopManifold.DomainImage
import Canon.Lemmas.TopManifold.ModelWithCorners
import Canon.Other.Proofs.Lemmas.Manifold.IdealPolygon.Chords
import Canon.Skein.PPolygon
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Polygons on a marked surface

A polygon in the sense of the proofs (`Canon.PolygonChart`) is a continuous map of the closed disc
into the surface that embeds the open disc onto an open region without marked points and sends
finitely many points of the circle, the corners, to marked points.  The official notion is that of
a `P`-`n`-gon (`Skein.PointedSurface.IsPPolygon`), a smooth map of the regular `n`-gon.  A
`P`-`n`-gon without marked points inside is a polygon of the proofs, once the disc is identified
with the regular `n`-gon; the corners are then the vertices.

## Main results

* `Published2.Links.MarkedSurface.exists_polygonChart`
-/

open Metric Set Topology Skein
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSurface

variable {S : Canon.MarkedSurface} [SecondCountableTopology S.carrier]

/-- The closed disc is carried to the regular `n`-gon by a homeomorphism of the plane. -/
theorem exists_homeomorph_regularPolygon {n : ℕ} (hn : 3 ≤ n) : ∃ e : ℂ ≃ₜ ℂ,
    e '' ball 0 1 = interior (regularPolygon n) ∧ e '' closedBall 0 1 = regularPolygon n ∧
      e '' sphere 0 1 = frontier (regularPolygon n) := by
  have hc : IsCompact (regularPolygon n) := (finite_range _).isCompact_convexHull ℝ
  obtain ⟨e, h1, h2, h3⟩ := exists_homeomorph_image_eq (t := regularPolygon n)
    (convex_closedBall (0 : ℂ) 1)
    (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos)
    (NormedSpace.isVonNBounded_closedBall ℝ ℂ 1) (convex_convexHull ℝ _)
    ⟨0, zero_mem_interior_regularPolygon hn⟩
    (NormedSpace.isVonNBounded_of_isBounded ℝ hc.isBounded)
  rw [interior_closedBall _ one_ne_zero] at h1
  rw [isClosed_closedBall.closure_eq, hc.isClosed.closure_eq] at h2
  rw [frontier_closedBall _ one_ne_zero] at h3
  exact ⟨e, h1, h2, h3⟩

/-- On the frontier of the regular `n`-gon a `P`-`n`-gon sends exactly the vertices to marked
points. -/
theorem mem_marked_iff {P : PointedSurface S.carrier} {n : ℕ} {γ : ℂ → S.carrier}
    (h : P.IsPPolygon n γ) {z : ℂ} (hz : z ∈ frontier (regularPolygon n)) :
    γ z ∈ P.marked ↔ z ∈ range fun k : Fin n => regularPolygonVertex n k := by
  have hbot : ∀ k : Fin n, γ (regularPolygonVertex n k) ∈ P.marked := fun k => by
    rw [← regularPolygonEdge_bot]
    exact (h.2.2.2 k).2.2.2.2.2 ⊥ (by rw [boundary_Icc]; exact mem_insert _ _)
  refine ⟨fun hm => ?_, fun ⟨k, hk⟩ => hk ▸ hbot k⟩
  obtain ⟨k, hk, t, rfl⟩ := exists_eq_regularPolygonEdge h.1 hz
  have ht : t ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := by
    rw [← ModelWithCorners.compl_interior]
    exact fun h1 => (h.2.2.2 ⟨k, hk⟩).2.2.2.2.1 t h1 hm
  rw [boundary_Icc] at ht
  obtain rfl | rfl := ht
  · exact ⟨⟨k, hk⟩, (regularPolygonEdge_bot n k).symm⟩
  · have h1 : regularPolygonEdge n k ⊤ = regularPolygonVertex n (k + 1) := by
      simp [regularPolygonEdge]
    exact ⟨⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩,
      (regularPolygonVertex_mod (by omega) (k + 1)).trans h1.symm⟩

/-- **Polygons agree**: a `P`-`n`-gon without marked points inside is a polygon of the proofs.  The
homeomorphism `e` identifies the closed disc with the regular `n`-gon, and the corners are the
vertices. -/
theorem exists_polygonChart {P : PointedSurface S.carrier} (hP : P.marked = S.marked) {n : ℕ}
    {γ : ℂ → S.carrier} (h : P.IsPPolygon n γ)
    (hγ : Disjoint (γ '' interior (regularPolygon n)) S.marked) :
    ∃ (e : ℂ ≃ₜ ℂ) (χ : Canon.PolygonChart S), e '' closedBall 0 1 = regularPolygon n ∧
      χ.toFun = γ ∘ e ∧ χ.region = γ '' interior (regularPolygon n) ∧
      e '' χ.corners = range fun k : Fin n => regularPolygonVertex n k := by
  obtain ⟨e, he1, he2, he3⟩ := exists_homeomorph_regularPolygon h.1
  obtain ⟨g, -, hg⟩ := h.2.2.1
  have hcont : ContinuousOn γ (regularPolygon n) := h.2.1.continuousOn
  have hopen : ∀ U : Set ℂ, IsOpen U → U ⊆ interior (regularPolygon n) → IsOpen (γ '' U) := by
    intro U hU hUs
    let L := Complex.orthonormalBasisOneI.repr
    have h1 := (TopManifold.isOpen_image_and_exists_chart_of_injOn
      (TopManifold.isTopologicalManifold_of_model (𝓡∂ 2) S.carrier (n := 2) (by simp))
      (hU.preimage L.symm.continuous) (f := γ ∘ L.symm)
      (hcont.comp L.symm.continuous.continuousOn fun x hx => interior_subset (hUs hx))
      fun x hx y hy hxy => L.symm.injective (hg.injOn (hUs hx) (hUs hy) hxy)).1
    rwa [image_comp, image_preimage_eq _ L.symm.surjective] at h1
  -- the frontier of the polygon goes off the image of the interior
  have hoff : ∀ z ∈ frontier (regularPolygon n), γ z ∉ γ '' interior (regularPolygon n) := by
    rintro z hz ⟨w, hw, hwz⟩
    obtain ⟨U, V, hU, hV, hwU, hzV, hUV⟩ := t2_separation (show w ≠ z from fun h => hz.2 (h ▸ hw))
    have h1 := hopen (U ∩ interior (regularPolygon n)) (hU.inter isOpen_interior) inter_subset_right
    have hzσ : z ∈ regularPolygon n := he2 ▸ image_mono sphere_subset_closedBall (he3.symm ▸ hz)
    obtain ⟨W, hW, hWz⟩ := (continuousOn_iff'.1 hcont) _ h1
    have hzW : z ∈ W := (hWz.subset ⟨⟨w, ⟨hwU, hw⟩, hwz⟩, hzσ⟩).1
    have hzc : z ∈ closure (interior (regularPolygon n)) :=
      ((convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
        ⟨0, zero_mem_interior_regularPolygon h.1⟩).superset (subset_closure hzσ)
    obtain ⟨y, ⟨hyV, hyW⟩, hy⟩ := mem_closure_iff.1 hzc _ (hV.inter hW) ⟨hzV, hzW⟩
    obtain ⟨u, ⟨huU, hu⟩, huy⟩ := (hWz.superset ⟨hyW, interior_subset hy⟩).1
    exact disjoint_left.1 hUV huU (hg.injOn hu hy huy ▸ hyV)
  have hcorner : e '' {z ∈ sphere (0 : ℂ) 1 | (γ ∘ e) z ∈ S.marked} =
      range fun k : Fin n => regularPolygonVertex n k := by
    have h1 : (range fun k : Fin n => regularPolygonVertex n k) ⊆ frontier (regularPolygon n) := by
      rintro _ ⟨k, rfl⟩
      refine ⟨subset_closure (subset_convexHull ℝ _ ⟨k, rfl⟩), fun hk => ?_⟩
      have h2 := interior_mono (convexHull_min (by
        rintro _ ⟨j, rfl⟩
        exact mem_closedBall_zero_iff.2 (norm_regularPolygonVertex n j).le)
        (convex_closedBall (0 : ℂ) 1)) hk
      rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff, norm_regularPolygonVertex] at h2
      exact lt_irrefl _ h2
    ext z
    constructor
    · rintro ⟨w, ⟨hw, hm⟩, rfl⟩
      exact (mem_marked_iff h (he3 ▸ mem_image_of_mem e hw)).1 (hP ▸ hm)
    · intro hz
      obtain ⟨w, hw, rfl⟩ := he3.superset (h1 hz)
      exact ⟨w, ⟨hw, hP ▸ (mem_marked_iff h (h1 hz)).2 hz⟩, rfl⟩
  have him : (γ ∘ e) '' ball 0 1 = γ '' interior (regularPolygon n) := by rw [image_comp, he1]
  refine ⟨e,
    { toFun := γ ∘ e
      continuousOn := hcont.comp e.continuous.continuousOn fun z hz => he2 ▸ mem_image_of_mem e hz
      injOn := fun z hz w hw hzw => e.injective
        (hg.injOn (he1 ▸ mem_image_of_mem e hz) (he1 ▸ mem_image_of_mem e hw) hzw)
      isOpen_image := him ▸ hopen _ isOpen_interior subset_rfl
      sphere_notMem := fun z hz => him ▸ hoff _ (he3 ▸ mem_image_of_mem e hz)
      marked_notMem := fun p hp => him ▸ disjoint_right.1 hγ hp
      finite_corners := .of_finite_image (hcorner ▸ finite_range _) e.injective.injOn },
    he2, rfl, him, hcorner⟩

end Published2.Links.MarkedSurface
