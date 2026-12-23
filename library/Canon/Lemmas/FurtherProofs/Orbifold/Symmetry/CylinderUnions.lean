/-
Bordisms over orbifolds which consist of cylinders.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderModel
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.OpenPieces
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.PartForms

/-!
# Unions of cylinders

A bordism from slices to themselves may consist of the cylinders over these slices, with a two-form
which does not depend on the time.  Then so do its parts, and the ends may be numbered in another
way.

## Main definitions

* `FurtherProofs.Orbifold.Bordism.tube N`: the product of the line with `N`.
* `FurtherProofs.Orbifold.Bordism.AreTubes Y w a`: bordisms which consist of cylinders.

## Main results

* `FurtherProofs.Orbifold.Bordism.AreTubes.reindex`: other numberings.
* `FurtherProofs.Orbifold.Bordism.AreTubes.of_isPart`: parts.
-/

open scoped Manifold Quaternion
open Set Function

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

/-- The product of the line with a slice of Floer's theory. -/
abbrev tube (N : FloerSlice) : Bordism (fun _ : Unit => N) fun _ : Unit => N :=
  SliceType.line N N.isLocallyDouble.hasIndexStep

variable {ι : Type} {N : ι → FloerSlice} {S : ∀ i, (N i).Symmetry} {Y : Bordism N N}
  {w : Y.OrientingForm S S} {a : ∀ i, OpenPartialHomeomorph (tube (N i)).Space Y.Space}

/-- The bordism `Y` consists of the cylinders over its slices, by the maps `a`, and the two-form `w`
does not depend on the time. -/
structure AreTubes (Y : Bordism N N) (w : Y.OrientingForm S S)
    (a : ∀ i, OpenPartialHomeomorph (tube (N i)).Space Y.Space) : Prop where
  exists_isPiece (i : ι) : ∃ V, (tube (N i)).IsPiece Y (fun _ => Y.incoming i)
    (fun _ => Y.outgoing i) (a i) V
  disjoint : Pairwise (onFun Disjoint fun i => (a i).target)
  iUnion_eq : ⋃ i, (a i).target = univ
  isFormAt (i : ι) (p) : (S i).IsFormAt Y.frame (a i) w.toFun p

/-- The two-form on the bordism whose ends are numbered in another way. -/
def reindexForm {ι' : Type} (w : Y.OrientingForm S S) (e : ι' ≃ ι) :
    (Y.reindex e e).OrientingForm (fun i => S (e i)) fun i => S (e i) :=
  ⟨w.toFun, w.isOrientingForm, fun i => w.exists_incoming (e i), fun i => w.exists_outgoing (e i)⟩

namespace AreTubes

/-- The ends may be numbered in another way. -/
theorem reindex {ι' : Type} (h : AreTubes Y w a) (e : ι' ≃ ι) :
    AreTubes (Y.reindex e e) (reindexForm w e) fun i => a (e i) where
  exists_isPiece i := (h.exists_isPiece (e i)).imp fun _ hV => hV.reindex e e
  disjoint _ _ hij := h.disjoint (e.injective.ne hij)
  iUnion_eq := (e.surjective.iUnion_comp fun i => (a i).target).trans h.iUnion_eq
  isFormAt i := h.isFormAt (e i)

private theorem isClopen_target (h : AreTubes Y w a) (i : ι) : IsClopen (a i).target := by
  have h1 : (a i).targetᶜ = ⋃ j ≠ i, (a j).target := by
    ext x
    obtain ⟨j, hj⟩ := mem_iUnion.1 (h.iUnion_eq.ge (mem_univ x))
    refine ⟨fun hx => mem_biUnion (fun hji => hx (hji ▸ hj)) hj, fun hx => ?_⟩
    obtain ⟨k, hk, hx⟩ := mem_iUnion₂.1 hx
    exact (h.disjoint hk).notMem_of_mem_left hx
  exact ⟨isOpen_compl_iff.1 (h1 ▸ isOpen_biUnion fun j _ => (a j).open_target), (a i).open_target⟩

/-- The ends of a cylinder belong to it. -/
theorem target_subset (h : AreTubes Y w a) (i : ι) :
    (Y.incoming i).target ⊆ (a i).target ∧ (Y.outgoing i).target ⊆ (a i).target := by
  obtain ⟨V, hV⟩ := h.exists_isPiece i
  have : ConnectedSpace (SliceType.datum (N i)).Slice :=
    inferInstanceAs (ConnectedSpace (N i).Space)
  exact ⟨hV.target_incoming_subset (h.isClopen_target i) () (Y.source_incoming i),
    hV.target_outgoing_subset (h.isClopen_target i) () (Y.source_outgoing i)⟩

variable {κ : Type} {f : κ → ι}
  {L : Bordism (Sum.elim (fun k => N (f k)) noSlice) (Sum.elim (fun k => N (f k)) noSlice)}
  {b : OpenPartialHomeomorph L.Space Y.Space} {R : L.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {S' : ∀ i, (noSlice i : FloerSlice).Symmetry}
  {v : L.OrientingForm (Sum.rec (fun k => S (f k)) S') (Sum.rec (fun k => S (f k)) S')}

/-- **Parts** which consist of some of the cylinders. -/
theorem of_isPart (h : AreTubes Y w a) (hf : Injective f)
    (hL : L.IsPart Y.bundle (⋃ k, (a (f k)).target)
      (Sum.rec (fun k => Y.incoming (f k)) fun k => k.elim)
      (Sum.rec (fun k => Y.outgoing (f k)) fun k => k.elim)
      (fun _ _ => .refl ℝ ℍ[ℝ]) (fun _ _ => .refl ℝ ℍ[ℝ]) b R) (hv : v.IsFrom Y.frame b w.toFun) :
    AreTubes L v (Sum.rec (fun k => (a (f k)).trans b.symm) fun k => k.elim) where
  exists_isPiece := by
    rintro (k | k)
    · obtain ⟨V, hV⟩ := h.exists_isPiece (f k)
      exact hV.exists_isPiece hL (subset_iUnion (fun k => (a (f k)).target) k)
        (fun _ => L.agreesAlong_incoming (.inl k)) (fun _ => L.agreesAlong_outgoing (.inl k))
        (fun _ => L.source_incoming (.inl k)) (fun _ => L.source_outgoing (.inl k))
        (fun _ => hL.incoming (.inl k)) (fun _ => hL.outgoing (.inl k))
        (fun _ => hL.eqOn_incoming (.inl k)) fun _ => hL.eqOn_outgoing (.inl k)
    · exact k.elim
  disjoint := by
    rintro (k | k) (k' | k') hk
    · exact ((h.disjoint (hf.ne (ne_of_apply_ne Sum.inl hk))).preimage b).mono inter_subset_right
        inter_subset_right
    · exact k'.elim
    · exact k.elim
    · exact k.elim
  iUnion_eq := by
    refine eq_univ_of_forall fun x => ?_
    have h1 := hL.target_eq.le (b.map_source (hL.source_eq.ge (mem_univ x)))
    obtain ⟨k, hk⟩ := mem_iUnion.1 h1
    exact mem_iUnion.2 ⟨.inl k, hL.source_eq.ge (mem_univ x), hk⟩
  isFormAt := by
    rintro (k | k) p
    · obtain ⟨V, hV⟩ := h.exists_isPiece (f k)
      obtain ⟨c, hc, h1⟩ := h.isFormAt (f k) p
      have h2 (q) : q ∈ ((a (f k)).trans b.symm).source := ⟨hV.source_eq.ge trivial,
        hL.target_eq.ge (mem_iUnion.2 ⟨k, (a (f k)).map_source (hV.source_eq.ge trivial)⟩)⟩
      refine ⟨c, (hc.congr (j' := ((a (f k)).trans b.symm).trans b) ⟨h2 p, hL.source_eq.ge trivial⟩
        (.of_forall fun q => b.right_inv (h2 q).2)).of_trans (hv _ (hL.source_eq.ge trivial)) (h2 p)
          (hV.isPositive.trans hL.isPositive.symm) hL.isPositive w.isOrientingForm, h1⟩
    · exact k.elim

end AreTubes

end FurtherProofs.Orbifold.Bordism
