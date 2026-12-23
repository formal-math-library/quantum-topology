/-
Normal surfaces in a triangulated space: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.Triangulation.ElementaryDisc

/-!
# Normal surfaces

A normal surface of the proofs is a properly embedded, locally bicollared surface in a 3-manifold
that meets each tetrahedron in disjoint elementary discs, which are counted by its normal
coordinates.  An official one is a compact properly embedded surface whose components in each
tetrahedron are elementary discs, finitely many in each.

## Main results

* `Published2.Links.Triangulation.isNormalSurfaceWithCoordinates_normalCoord`: the discs of an
  official normal surface, counted by its normal coordinates.
* `Published2.Links.Triangulation.isNormalSurface_iff`: the two notions agree.
-/

open Set AbstractSimplicialComplex TriangulationB

namespace Published2.Links.Triangulation

variable {M : Type*} [TopologicalSpace M] {T : Canon.Triangulation M} {S : Set M}

/-- In a 3-manifold a compact properly embedded surface that is locally bicollared is a properly
embedded surface of the proofs. -/
theorem isProperlyEmbeddedSurface_of_isProperSurface
    (hM : Canon.IsTopologicalManifoldWithBoundary 3 M) (hS : Manifold3.IsProperSurface S)
    (hb : Canon.IsLocallyBicollared S) : Canon.IsProperlyEmbeddedSurface S := by
  have := hM.t2Space
  have := (TopManifold.IsTopologicalManifold.ofOther hM).secondCountableTopology
  obtain ⟨hc, -, hch, hbd⟩ := hS
  have hsurf : Canon.IsTopologicalManifoldWithBoundary 2 S := ⟨inferInstance, inferInstance, hch⟩
  refine ⟨hc.isClosed, hsurf, ?_, hb⟩
  rw [← TopManifold.boundary_eq_other_of_other hsurf, ← hbd,
    TopManifold.boundary_eq_other_of_other hM, Subtype.image_preimage_coe]

/-- The components of a set are disjoint. -/
private theorem disjoint_of_mem_pieces {A δ δ' : Set M} (h : δ ∈ pieces A) (h' : δ' ∈ pieces A)
    (hne : δ ≠ δ') : Disjoint δ δ' := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨y, hy, rfl⟩ := h'
  by_contra hd
  obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.1 hd
  exact hne ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm)

/-- In each tetrahedron an official normal surface is the union of disjoint elementary discs of the
proofs, as many of each type as its normal coordinates say. -/
theorem exists_discs_of_isNormalSurface (hS : (equiv T).IsNormalSurface S)
    (s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}) :
    ∃ E : (Σ d : {d : T.NormalDiscType // d.tetrahedron = s.1},
        Fin ((equiv T).normalCoord S ((discType T).symm d.1))) → Set (Fin T.numVertices → ℝ),
      (∀ i, T.IsElementaryDisc i.1.1 (E i)) ∧ Pairwise (fun i j => Disjoint (E i) (E j)) ∧
      ⋃ i, E i = Subtype.val '' (T.homeo ⁻¹' S) ∩ Canon.closedSimplex s.1 := by
  classical
  obtain ⟨hfin, hdisc⟩ := hS.2.2 s
  let P : Fin 7 → Set (Set M) := fun k =>
    {δ | δ ∈ pieces (S ∩ (equiv T).simplex s.1) ∧ (equiv T).IsElementaryDisc s k δ}
  have hPfin : ∀ k, (P k).Finite := fun k => hfin.subset fun δ hδ => hδ.1
  have hnum : ∀ d : {d : T.NormalDiscType // d.tetrahedron = s.1},
      ∃ k, (discType T).symm d.1 = (s, k) := by
    rintro ⟨d, hd⟩
    obtain ⟨⟨s', k⟩, rfl⟩ := (discType T).surjective d
    obtain rfl : s' = s := Subtype.ext hd
    exact ⟨k, (discType T).symm_apply_apply _⟩
  choose num hnum using hnum
  have hcard : ∀ d, (equiv T).normalCoord S ((discType T).symm d.1) = Nat.card (P (num d)) :=
    fun d => by rw [hnum]; rfl
  have he : ∀ d, Nonempty (Fin ((equiv T).normalCoord S ((discType T).symm d.1)) ≃ P (num d)) :=
    fun d => by
      have := (hPfin (num d)).to_subtype
      exact ⟨(finCongr (hcard d)).trans (Finite.equivFin _).symm⟩
  let e := fun d => (he d).some
  -- the pieces in the tetrahedron, in barycentric coordinates
  let C : Set M → Set (Fin T.numVertices → ℝ) := fun δ => Subtype.val '' (T.homeo ⁻¹' δ)
  have hCδ : ∀ δ : Set M, T.homeo '' (Subtype.val ⁻¹' C δ) = δ := fun δ => by
    rw [preimage_image_eq _ Subtype.val_injective, T.homeo.image_preimage]
  have hCs : ∀ δ ∈ pieces (S ∩ (equiv T).simplex s.1), C δ ⊆ Canon.closedSimplex s.1 := by
    rintro _ ⟨x, -, rfl⟩ _ ⟨q, hq, rfl⟩
    obtain ⟨p, hp, hpq⟩ := (connectedComponentIn_subset _ _ hq).2
    rw [← T.homeo.injective hpq]
    exact hp
  have hCd : ∀ δ δ', Disjoint δ δ' → Disjoint (C δ) (C δ') := fun δ δ' h =>
    (disjoint_image_iff Subtype.val_injective).2 (h.preimage _)
  refine ⟨fun i => C (e i.1 i.2), fun i => ?_, fun i j hij => ?_, ?_⟩
  · obtain ⟨d, j⟩ := i
    have h := (e d j).2
    have hd : d.1 = discType T (s, num d) := by rw [← hnum, Equiv.apply_symm_apply]
    rw [hd, isElementaryDisc_iff T (s, num d) (hCs _ h.1), hCδ]
    exact h.2
  · obtain ⟨d, a⟩ := i
    obtain ⟨d', b⟩ := j
    refine hCd _ _ (disjoint_of_mem_pieces (e d a).2.1 (e d' b).2.1 fun h => hij ?_)
    have hk : num d = num d' := (e d a).2.2.type_eq (h ▸ (e d' b).2.2)
    obtain rfl : d = d' := Subtype.ext ((discType T).symm.injective (by rw [hnum, hnum, hk]))
    exact congrArg (Sigma.mk d) ((e d).injective (Subtype.ext h))
  · refine Subset.antisymm (iUnion_subset fun i => ?_) ?_
    · have h := (e i.1 i.2).2.1
      refine subset_inter (image_mono (preimage_mono ?_)) (hCs _ h)
      obtain ⟨x, -, hx⟩ := h
      rw [hx]
      exact (connectedComponentIn_subset _ _).trans inter_subset_left
    · rintro _ ⟨⟨q, hq, rfl⟩, hqs⟩
      have hx : T.homeo q ∈ S ∩ (equiv T).simplex s.1 := ⟨hq, mem_image_of_mem _ hqs⟩
      have hδ : connectedComponentIn (S ∩ (equiv T).simplex s.1) (T.homeo q) ∈
          pieces (S ∩ (equiv T).simplex s.1) := ⟨_, hx, rfl⟩
      obtain ⟨k, hk⟩ := hdisc _ hδ
      let d : {d : T.NormalDiscType // d.tetrahedron = s.1} := ⟨discType T (s, k), rfl⟩
      have hd : num d = k := congrArg Prod.snd
        ((hnum d).symm.trans ((discType T).symm_apply_apply (s, k)))
      obtain ⟨a, ha⟩ := (e d).surjective ⟨_, hδ, hd.symm ▸ hk⟩
      refine mem_iUnion.2 ⟨⟨d, a⟩, ?_⟩
      show q.1 ∈ C (e d a)
      rw [ha]
      exact mem_image_of_mem _ (mem_connectedComponentIn hx)

/-- An official normal surface in a 3-manifold is, when it is locally bicollared, a normal surface
of the proofs, with the same normal coordinates. -/
theorem isNormalSurfaceWithCoordinates_normalCoord
    (hM : Canon.IsTopologicalManifoldWithBoundary 3 M) (hb : Canon.IsLocallyBicollared S)
    (hS : (equiv T).IsNormalSurface S) :
    T.IsNormalSurfaceWithCoordinates S fun d => (equiv T).normalCoord S ((discType T).symm d) :=
  ⟨⟨hM, isProperlyEmbeddedSurface_of_isProperSurface hM hS.1 hb⟩, fun s hs =>
    exists_discs_of_isNormalSurface hS
      ⟨s, (mem_simplicesOfDim_toOther (equiv T) (Homeomorph.refl M)).1 hs⟩⟩

/-- **Normal surfaces.**  A subset of a triangulated space is a normal surface of the proofs exactly
when the space is a 3-manifold with boundary and the subset is an official normal surface that is
locally bicollared. -/
theorem isNormalSurface_iff :
    T.IsNormalSurface S ↔ Canon.IsTopologicalManifoldWithBoundary 3 M ∧
      Canon.IsLocallyBicollared S ∧ (equiv T).IsNormalSurface S := by
  refine ⟨fun ⟨v, hv⟩ => ?_, fun ⟨hM, hb, hS⟩ =>
    ⟨_, isNormalSurfaceWithCoordinates_normalCoord hM hb hS⟩⟩
  have : CompactSpace (Canon.geometricRealization T.complex) := isCompact_iff_compactSpace.1
    ((Set.toFinite T.complex.faces).isCompact_biUnion fun s _ => isCompact_closedFace s)
  have : CompactSpace M := T.homeo.compactSpace
  exact ⟨hv.properlyEmbedded.1, hv.properlyEmbedded.2.isLocallyBicollared,
    isNormalSurface_of_toOther (T := equiv T) (e := Homeomorph.refl M) hv
      hv.properlyEmbedded.2.isClosed.isCompact⟩

end Published2.Links.Triangulation
