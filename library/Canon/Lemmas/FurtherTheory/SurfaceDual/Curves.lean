import Canon.Lemmas.FurtherTheory.SurfaceDual.Bordisms
import Canon.Lemmas.Triangulation.CofaceBound
import Canon.Lemmas.Triangulation.FundamentalOrientation

/-!
# Triangulated closed curves

The signs of a triangulated closed manifold orient its simplices.  In a triangulated closed curve
two edges meet at each vertex, so the links are spheres.

## Main results

* `FurtherTheory.SurfaceDual.isOrientation_closed`: the orientation.
* `FurtherTheory.SurfaceDual.isSphere_link_curve`: the links.
-/

open Finset Function Pachner DefectTQFT
open scoped Manifold

namespace FurtherTheory.SurfaceDual

/-- The signs of a triangulated closed manifold orient it. -/
theorem isOrientation_closed {d : ℕ} {X : BordismB.ClosedOrientedManifold (d + 1)}
    (τ : OrderedTriangulation X) :
    IsOrientation (d + 1) {∅} (numberedFaces τ.toTriangulation Fin.val)
      (orderingSign τ.sign Fin.val) :=
  isOrientation_orderingSign Fin.val_strictMono τ.sign fun r _ =>
    faceCoefficient_eq_zero τ.isFundamentalCycle r (b := stdSimplex.barycenter)
      BoundarylessManifold.isInteriorPoint

/-- Two edges of a triangulated closed curve meet at each vertex. -/
theorem ncard_cofaces_curve {X : BordismB.ClosedOrientedManifold 1} (τ : OrderedTriangulation X)
    {x : ℕ} (hx : {x} ∈ numberedFaces τ.toTriangulation Fin.val) :
    (cofaces (numberedFaces τ.toTriangulation Fin.val) {x}).ncard = 2 := by
  set K := numberedFaces τ.toTriangulation Fin.val
  set K' := augment τ.toTriangulation.complex.toPreAbstractSimplicialComplex
  have hω := isOrientation_closed τ
  obtain ⟨v, hv, rfl⟩ := exists_vertex_of_rename (isFiniteComplex_augment (Set.toFinite _)) hx
  replace hv := hv.resolve_left (singleton_ne_empty v)
  obtain ⟨oT, hoT⟩ := τ.isOfClass.exists_orientation_isFundamental X.orientation
    finrank_euclideanSpace_fin
  have hle := oT.natCard_cofaces_le_two (oT.isFundamentalCycle_singularChain_iff.2 hoT)
    ⟨{v}, hv, card_singleton v⟩
  have e : cofaces K {(v : ℕ)} = Fin.val '' cofaces K' {v} := by
    rw [← cofaces_rename Fin.val_injective, image_singleton]
    rfl
  -- at most two edges
  have h2 : (cofaces K {(v : ℕ)}).ncard ≤ 2 := by
    rw [e, Set.ncard_image_of_injective _ Fin.val_injective]
    refine le_trans (Nat.card_le_card_of_injective (fun z => ⟨⟨insert z.1 {v},
      z.2.2.resolve_left (insert_ne_empty _ _), card_pair (by simpa using z.2.1)⟩,
      subset_insert _ _⟩) fun z z' h => Subtype.ext ?_) hle
    have h' : insert z.1 {v} = insert z'.1 {v} := congrArg (fun s => s.1.1) h
    exact (mem_insert.1 (h'.le (mem_insert_self _ _))).resolve_right z.2.1
  -- at least one
  have h0 : (cofaces K {(v : ℕ)}).Nonempty := by
    obtain ⟨r, hr, hc, hvr⟩ := τ.isOfClass.exists_top_containing hv
    rw [finrank_euclideanSpace_fin] at hc
    obtain ⟨w, hw, hne⟩ := exists_mem_ne (one_lt_two.trans_eq hc.symm) v
    refine e ▸ ⟨w, w, ⟨by simpa using hne, Or.inr ?_⟩, rfl⟩
    exact τ.toTriangulation.down_closed r hr _ (insert_subset hw hvr) (insert_nonempty _ _)
  -- not one, for their signs cancel
  have h1 : (cofaces K {(v : ℕ)}).ncard ≠ 1 := fun h => by
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.1 h
    have hmem : ∀ x : ℕ, Injective ![x, (v : ℕ)] ∧ univ.image ![x, (v : ℕ)] ∈ K ↔
        x ∈ cofaces K {(v : ℕ)} := fun x => by
      have h1 : univ.image ![x, (v : ℕ)] = insert x {(v : ℕ)} := by
        ext; simp [Fin.exists_fin_two, eq_comm]
      rw [h1]
      refine and_congr_left fun _ => (Fin.cons_injective_iff (x := ![(v : ℕ)])).trans ?_
      simp [injective_of_subsingleton]
    have hb := hω.boundary ![(v : ℕ)] (by simp)
    rw [finsum_eq_single _ z fun x hx => by_contra fun h => hx ?_] at hb
    · have := hω.natAbs_eq _ ((hmem z).2 (hz ▸ rfl)).1 ((hmem z).2 (hz ▸ rfl)).2
      exact absurd (hb ▸ this) (by simp)
    · have := (hmem x).1 (hω.mem_of_ne_zero _ h)
      rwa [hz] at this
  have := (Set.ncard_pos (e ▸ Set.toFinite _)).2 h0
  omega

/-- The links in a triangulated closed curve are spheres. -/
theorem isSphere_link_curve {X : BordismB.ClosedOrientedManifold 1} (τ : OrderedTriangulation X)
    {s : Finset ℕ} (hs : s ∈ numberedFaces τ.toTriangulation Fin.val) (hne : s.Nonempty) :
    IsSphere (2 - s.card) (link (numberedFaces τ.toTriangulation Fin.val) s) := by
  have hK := isFiniteComplex_numberedFaces τ.toTriangulation Fin.val
  have hcard : ∀ t ∈ numberedFaces τ.toTriangulation Fin.val, t.card ≤ 2 := by
    rintro _ ⟨t, rfl | ht, rfl⟩
    exacts [by simp, card_image_le.trans (τ.toTriangulation.card_le_of_chartedSpace (n := 1) ht)]
  obtain h | h : s.card = 1 ∨ s.card = 2 := by have := hne.card_pos; have := hcard s hs; omega
  · obtain ⟨x, rfl⟩ := card_eq_one.1 h
    obtain ⟨a, b, hab, e⟩ := Set.ncard_eq_two.1 (ncard_cofaces_curve τ hs)
    rw [link_eq_boundary hK hs (by simpa using hcard) hab e]
    exact isSphere_boundary (card_pair hab)
  · rw [link_eq_empty hK hs (by simpa [h] using hcard), h]
    exact isSphere_zero

end FurtherTheory.SurfaceDual
