/-
Lattice curves that represent a link of the 3-sphere: the notion of the proofs and the official one.
-/
import Canon.Bridge.Proofs.Knot.SphereUnknot
import Canon.Lemmas.Diagram.PolygonRoundingIsotopy
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.ReversedCurve
import Canon.Lemmas.Knot.StereoIsotopyProper
import Canon.Lemmas.Links2.Proofs.LatticeLink.Basic

/-!
# Lattice curves that represent a link

In the proofs a lattice curve represents a link of the 3-sphere if a smooth link near its polygons
is isotopic to the link.  Then the image of the link is ambient isotopic to the polygons, in the
3-sphere.  For knots the converse holds up to the direction.

## Main results

* `Published2.Links.LatticeLink.ambientIsotopic_of_isCurveOf`: the polygons of links.
* `Published2.Links.LatticeLink.ambientIsotopic_iff_isCurveOf_or_reverse`: the polygons of knots.
-/

open Grid.Cubical Set
open Metric (sphere)
open scoped Manifold

namespace Published2.Links.LatticeLink

variable {l : ℕ}

/-- Near the polygons of an embedded polygonal link there is a smooth link whose image is ambient
isotopic to the polygons. -/
theorem exists_isRoundedBy_ambientIsotopic {P : PolyLink l} (hne : ∀ i, P i ≠ [])
    (hnd : ∀ i, (P i).Nodup) (hP : P.Embedded) :
    ∃ L, Knot.IsRoundedBy P L ∧ Knot.AmbientIsotopic P.carrier L.carrier := by
  choose m hm using fun i => Nat.exists_eq_add_one_of_ne_zero (List.length_pos_iff.2 (hne i)).ne'
  obtain ⟨v, rfl⟩ : ∃ v : (i : Fin l) → Fin (m i + 1) → EuclideanSpace ℝ (Fin 3),
      P = fun i => List.ofFn (v i) :=
    ⟨fun i r => (P i).get (r.cast (hm i).symm), funext fun i =>
      List.ext_getElem (by simp [hm i]) fun r h₁ h₂ => by rw [List.getElem_ofFn]; rfl⟩
  have hv : ∀ i, Function.Injective (v i) := fun i => List.nodup_ofFn.1 (hnd i)
  have hpts := Knot.injOn_polygonPoint hv hP
  obtain ⟨ρ, hρ, ε, hε, H⟩ := Diagram.PD.exists_forall_isotopic_of_isNear_polygonLoop hpts
  obtain ⟨L, hL, hiso⟩ := Diagram.exists_isNear_ambientIsotopic_polygonCarrier hpts hρ hε
  refine ⟨L, Knot.isRoundedBy_ofFn hv ⟨ρ, hρ, ε, hε, fun L' hL' => H L' L hL' hL⟩, ?_⟩
  convert hiso using 1
  rw [Diagram.polygonCarrier_eq_iUnion]
  ext x
  simp only [Knot.image_polygonPath, mem_iUnion]
  constructor
  · rintro ⟨e, ⟨i, he⟩, hx⟩
    rw [Knot.edgeList_ofFn', List.mem_ofFn] at he
    obtain ⟨r, rfl⟩ := he
    exact ⟨i, r, hx⟩
  · rintro ⟨i, r, hx⟩
    exact ⟨_, ⟨i, Knot.ofFn_edge (v i) r⟩, hx⟩

variable {S : Finset Vertex} {next : Equiv.Perm Vertex} {P : Fin l → List Vertex}

/-- The polygons of lists that run through a lattice curve are the edges of the curve. -/
theorem carrier_latticeLink_eq_iUnion (hS : ∀ v, v ∈ S ↔ ∃ i, v ∈ P i)
    (hnext : ∀ i, ∀ e ∈ (P i).zip ((P i).rotate 1), next e.1 = e.2) :
    (latticeLink P).carrier =
      ⋃ v ∈ S, segment ℝ (latticePoint v) (latticePoint (next v)) := by
  ext x
  rw [mem_iUnion₂]
  constructor
  · rintro ⟨e, he, hx⟩
    obtain ⟨i, f, hf, rfl⟩ := exists_of_mem_edges_latticeLink he
    exact ⟨f.1, (hS _).2 ⟨i, (List.of_mem_zip hf).1⟩, hnext i f hf ▸ hx⟩
  · rintro ⟨v, hv, hx⟩
    obtain ⟨i, hi⟩ := (hS v).1 hv
    obtain ⟨w, hw⟩ : ∃ w, (v, w) ∈ (P i).zip ((P i).rotate 1) := by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hi
      exact ⟨((P i).rotate 1)[k]'(by rwa [List.length_rotate]),
        List.mem_iff_getElem.2 ⟨k, by simpa using hk, by simp⟩⟩
    obtain rfl : next v = w := hnext i _ hw
    refine ⟨(latticePoint v, latticePoint (next v)), ⟨i, ?_⟩, hx⟩
    rw [latticeLink, edgeList_map_latticePoint]
    exact List.mem_map_of_mem hw

/-- Near a lattice link there is a smooth link whose image is ambient isotopic to the official
polygonal link. -/
theorem exists_isRoundedBy_latticeLink (hP : Grid.Cubical.IsLatticeLink P) :
    ∃ L, Knot.IsRoundedBy (latticeLink P) L ∧
      Knot.AmbientIsotopic (Published2.LatticeLink.carrier (cycles P)) L.carrier := by
  rw [← carrier_latticeLink fun i => by have := hP.three_le i; omega]
  refine exists_isRoundedBy_ambientIsotopic (fun i h => ?_)
    (fun i => (hP.nodup i).map latticePoint_injective) hP.embedded
  have := hP.three_le i
  simp_all [latticeLink]

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}

/-- If a lattice curve represents a link of the 3-sphere in the sense of the proofs, the image of
the link is ambient isotopic to the official polygonal link of the curve, in the 3-sphere. -/
theorem ambientIsotopic_of_isCurveOf (hP : Grid.Cubical.IsLatticeLink P)
    (hS : ∀ v, v ∈ S ↔ ∃ i, v ∈ P i)
    (hnext : ∀ i, ∀ e ∈ (P i).zip ((P i).rotate 1), next e.1 = e.2)
    (h : FloerLinks.Lattice.IsCurveOf K S next) :
    Knot.AmbientIsotopic K.carrier
      (Knot.stereoInv '' Published2.LatticeLink.carrier (cycles P)) := by
  obtain ⟨L, hLK, P', hP', hS', hnext', hL⟩ := h
  obtain ⟨L', hL', hiso⟩ := exists_isRoundedBy_latticeLink hP'
  have h1 := (hiso.trans (hL'.isotopic hL hP'.embedded).ambientIsotopic_carrier).image_stereoInv
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [← carrier_latticeLink fun i => by have := hP'.three_le i; omega,
    carrier_latticeLink_eq_iUnion hS' hnext', ← carrier_latticeLink_eq_iUnion hS hnext,
    carrier_latticeLink fun i => by have := hP.three_le i; omega,
    ← Knot.Link.carrier_toSphere] at h1
  exact (h1.trans hLK.ambientIsotopic_carrier_sphere).symm

/-- **Lattice curves that represent a knot**: the image of a knot of the 3-sphere is ambient
isotopic to the official polygonal knot of a lattice knot exactly when the curve through its
vertices represents the knot or the reversed knot in the sense of the proofs. -/
theorem ambientIsotopic_iff_isCurveOf_or_reverse {P : Fin 1 → List Vertex}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hP : Grid.Cubical.IsLatticeLink P) (hS : ∀ v, v ∈ S ↔ ∃ i, v ∈ P i)
    (hnext : ∀ i, ∀ e ∈ (P i).zip ((P i).rotate 1), next e.1 = e.2) :
    Knot.AmbientIsotopic K.carrier
        (Knot.stereoInv '' Published2.LatticeLink.carrier (cycles P)) ↔
      FloerLinks.Lattice.IsCurveOf K S next ∨
        FloerLinks.Lattice.IsCurveOf K.reverse S next := by
  constructor
  · intro h
    obtain ⟨L, hL, hiso⟩ := exists_isRoundedBy_latticeLink hP
    have h1 : Knot.AmbientIsotopic L.toSphere.carrier K.carrier := by
      rw [Knot.Link.carrier_toSphere]
      exact (h.trans hiso.image_stereoInv).symm
    rcases Knot.Link.isotopicB_or_reverse_of_ambientIsotopic_carrier h1 with h2 | h2
    · exact .inl ⟨L, h2, P, hP, hS, hnext, hL⟩
    · exact .inr ⟨L, by simpa using h2.reverse, P, hP, hS, hnext, hL⟩
  · rintro (h | h)
    · exact ambientIsotopic_of_isCurveOf hP hS hnext h
    · simpa using ambientIsotopic_of_isCurveOf hP hS hnext h

end Published2.Links.LatticeLink
