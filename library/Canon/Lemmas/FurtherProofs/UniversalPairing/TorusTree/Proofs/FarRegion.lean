/-
The second part of a closed three-manifold which is cut along tori of its first part.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.PartModel
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.BoundaryVertex
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.SurfaceVertices
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.UnionRegions

/-!
# The second part of a union

Let a closed three-manifold be the union of two manifolds `A` and `B` with the same boundary, and
cut it along tori in `A` and along the tori of the boundary.  Every lift of `B` lies in one lifted
piece.  At a component of the boundary this is the piece of the vertex of this component in the tree
of tori of `A`.

## Main results

* `UniversalPairing.exists_region_of_homotopy`: the pieces that contain the lifts of a part.
* `UniversalPairing.exists_farRegion`: the pieces that contain the lifts of `B`.
* `UniversalPairing.region_boundaryVertex`: the pieces at the boundary.
-/

noncomputable section

open BordismB Function Set Topology FieldTheoryResults.UniversalPairing
open Canon (Piece TwoSidedCut)
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk
open scoped Manifold unitInterval

namespace UniversalPairing

/-- **The pieces that contain the lifts of a part.**  A part of a space is pushed off a set.  Then
each of its lifts lies in one lifted piece of the complement. -/
theorem exists_region_of_homotopy {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {j : C(Y, X)} (hj : IsEmbedding j) {f : C(Y, Y)} (H : (ContinuousMap.id Y).Homotopy f)
    {N : Set X} (hH : ∀ t, t ≠ 0 → ∀ z, j (H (t, z)) ∈ Nᶜ) (x₀ : X) :
    ∃ ρ : Piece x₀ (range j) → Piece x₀ Nᶜ,
      (∀ (g : FundamentalGroup X x₀) v, ρ (g • v) = g • ρ v) ∧
        ∀ {x} (hx : x ∈ range j) (hx' : x ∈ Nᶜ) (q : Quotient x₀ x),
          ρ (Piece.of hx q) = Piece.of hx' q := by
  let e (z : Y) : Path z (f z) := H.evalAt z
  have he : ∀ {z}, j z ∈ Nᶜ → ∀ t, j (e z t) ∈ range j ∩ Nᶜ := fun {z} hz t => by
    refine ⟨mem_range_self _, ?_⟩
    obtain rfl | ht := eq_or_ne t 0
    · rwa [Path.source]
    · exact hH t ht z
  have hf : ∀ z, j (f z) ∈ range j ∩ Nᶜ := fun z =>
    ⟨mem_range_self _, H.apply_one z ▸ hH 1 one_ne_zero z⟩
  have key : ∀ {z} (hz : j z ∈ range j ∩ Nᶜ) (p : Quotient x₀ (j z)),
      Piece.of (hf z) (p.trans (qmk ((e z).map j.continuous))) = Piece.of hz p := fun {z} hz p =>
    Piece.of_trans hz (hf z) p ((e z).map j.continuous) (he hz.2)
  have hκ : Bijective (Piece.ofSubset inter_subset_left : Piece x₀ (range j ∩ Nᶜ) → _) := by
    constructor
    · intro v w h
      obtain ⟨_, ⟨⟨x, rfl⟩, hx⟩, p, rfl⟩ := v.exists_of
      obtain ⟨_, ⟨⟨y, rfl⟩, hy⟩, q, rfl⟩ := w.exists_of
      obtain ⟨η, hη, h2⟩ := Piece.of_eq_of_iff.1 h
      obtain ⟨η, rfl⟩ := exists_map_path_eq hj η hη
      replace h2 : q = p.trans (qmk (η.map j.continuous)) := h2
      have h3 := congrArg (fun r => r.map j) (Canon.evalAt_trans_map H (qmk η) :
        (qmk (e x)).trans (qmk (η.map f.continuous)) = (qmk η).trans (qmk (e y)))
      simp only [Canon.quotient_map_trans] at h3
      refine (key ⟨⟨x, rfl⟩, hx⟩ p).symm.trans (Eq.trans ?_ (key ⟨⟨y, rfl⟩, hy⟩ q))
      rw [← Piece.of_trans (hf x) (hf y) _ ((η.map f.continuous).map j.continuous) fun t => hf _,
        h2, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc]
      exact congrArg (fun r => Piece.of (hf y) (p.trans r)) h3
    · intro v
      obtain ⟨_, ⟨x, rfl⟩, p, rfl⟩ := v.exists_of
      exact ⟨Piece.of (hf x) (p.trans (qmk ((e x).map j.continuous))),
        Piece.of_trans _ _ _ _ fun t => mem_range_self _⟩
  let κ := Equiv.ofBijective _ hκ
  refine ⟨Piece.ofSubset inter_subset_right ∘ κ.symm, fun g v => ?_, fun {x} hx hx' q => ?_⟩
  · obtain ⟨v, rfl⟩ := κ.surjective v
    have h : g • κ v = κ (g • v) := (Piece.ofSubset_smul inter_subset_left g v).symm
    rw [h, comp_apply, comp_apply, κ.symm_apply_apply, κ.symm_apply_apply, Piece.ofSubset_smul]
  · have h : Piece.of hx q = κ (Piece.of ⟨hx, hx'⟩ q) := rfl
    rw [h, comp_apply, κ.symm_apply_apply]
    rfl

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S}
  {α : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {β : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold 3}
  {i : A.carrier → X.carrier} {j : B.carrier → X.carrier} (h : A.IsUnionAlong B α β X i j)

include h in
/-- **The pieces that contain the lifts of the second part** of a union, which is cut along a set in
the first part. -/
theorem exists_farRegion {N : Set X.carrier} (hN : N ⊆ range i) (x₀ : X.carrier) :
    ∃ ρ : Piece x₀ (range j) → Piece x₀ Nᶜ,
      (∀ (g : FundamentalGroup X.carrier x₀) v, ρ (g • v) = g • ρ v) ∧
        ∀ {x} (hx : x ∈ range j) (hx' : x ∈ Nᶜ) (q : Quotient x₀ x),
          ρ (Piece.of hx q) = Piece.of hx' q := by
  obtain ⟨-, -, -, -, -, hjj, -, hmeet, -⟩ := id h
  obtain ⟨f, H, -, hH⟩ := exists_boundaryPush (A := B) isClosed_empty fun s => id
  refine exists_region_of_homotopy (j := unionRight h)
    ((unionRight h).continuous.isClosedEmbedding hjj).isEmbedding H (fun t ht z hz => ?_) x₀
  obtain ⟨p, hp⟩ := hN hz
  obtain ⟨s, -, hs⟩ := (hmeet _ _).1 hp
  exact hH t ht z s hs

include h in
/-- A path from the boundary of a part of a union that leaves it at once lies in one part. -/
theorem mem_range_or_of_seam {s : S.carrier} {z : X.carrier}
    (ξ : Path (i (boundaryInclusion A s)) z)
    (hξ : ∀ t, t ≠ 0 → ∀ s, ξ t ≠ i (boundaryInclusion A s)) :
    (∀ t, ξ t ∈ range i) ∨ ∀ t, ξ t ∈ range j := by
  obtain ⟨-, -, -, -, -, -, hcov, hmeet, -⟩ := id h
  have hi : IsOpen (range i)ᶜ := (isCompact_range (unionLeft h).continuous).isClosed.isOpen_compl
  have hj : IsOpen (range j)ᶜ := (isCompact_range (unionRight h).continuous).isClosed.isOpen_compl
  have hcov' : ∀ x, x ∈ range i ∨ x ∈ range j := fun x => hcov.superset (mem_univ x)
  have key {P : X.carrier → Prop} (h0 : P (i (boundaryInclusion A s)))
      (h1 : ∀ t ∈ Ioc 0 1, P (ξ t)) (t : I) : P (ξ t) := by
    obtain rfl | ht := eq_or_ne t 0
    · rwa [ξ.source]
    · exact h1 t ⟨bot_lt_iff_ne_bot.2 ht, le_top⟩
  refine ((isPreconnected_Ioc.image ξ ξ.continuous.continuousOn).subset_or_subset hj hi
    (disjoint_left.2 fun x hx hx' => (hcov' x).elim hx' hx) ?_).imp
      (fun h2 => key ⟨_, rfl⟩ fun t ht => (hcov' _).resolve_right (h2 ⟨t, ht, rfl⟩))
      fun h2 => key ⟨_, ((hmeet _ _).2 ⟨s, rfl, rfl⟩).symm⟩ fun t ht =>
        (hcov' _).resolve_left (h2 ⟨t, ht, rfl⟩)
  rintro _ ⟨t, ht, rfl⟩
  by_contra hn
  rw [mem_union, not_or, notMem_compl_iff, notMem_compl_iff] at hn
  obtain ⟨⟨q, hq⟩, p, hp⟩ := hn
  obtain ⟨s', rfl, -⟩ := (hmeet p q).1 (hp.trans hq.symm)
  exact hξ t ht.1.ne' s' hp.symm

include h in
/-- **The pieces at the boundary.**  The vertex of a component of the boundary in the tree of tori
of the first part goes to the piece that contains the second part behind this component. -/
theorem region_boundaryVertex [ConnectedSpace X.carrier] {a : A.carrier}
    {C : TwoSidedCut A.carrier} {E : TwoSidedCut X.carrier}
    (hE : E.surface = i '' (C.surface ∪ torusBoundary A.carrier))
    (hB : torusBoundary A.carrier ⊆ C.surfaceᶜ)
    (hT : MapsTo (unionLeft h) (torusBoundary A.carrier) E.surface)
    {r : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier) →
      Piece (unionLeft h a) E.surfaceᶜ}
    (hb : ∀ b, s(r (.inl (leafVertex a hB b)), r (.inr b)) =
      s(E.minus (Piece.map (unionLeft h) hT b), E.plus (Piece.map (unionLeft h) hT b)))
    (hr : ∀ {x} (hx : x ∈ C.surfaceᶜ) (hx' : unionLeft h x ∈ E.surfaceᶜ) (p : Quotient a x),
      r (.inl (Piece.of hx p)) = Piece.of hx' (p.map (unionLeft h)))
    {ρ : Piece (unionLeft h a) (range j) → Piece (unionLeft h a) E.surfaceᶜ}
    (hρ : ∀ {x} (hx : x ∈ range j) (hx' : x ∈ E.surfaceᶜ) (q : Quotient (unionLeft h a) x),
      ρ (Piece.of hx q) = Piece.of hx' q)
    {s : S.carrier} (hs : boundaryInclusion A s ∈ C.surfaceᶜ)
    (hj : unionLeft h (boundaryInclusion A s) ∈ range j) (d : Path a (boundaryInclusion A s)) :
    r (boundaryVertex hs d) = ρ (Piece.of hj ((qmk d).map (unionLeft h))) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc := Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡 3) (M := X.carrier)
  have hemb := isClosedEmbedding_unionLeft h
  by_cases hst : boundaryInclusion A s ∈ torusBoundary A.carrier
  swap
  · have hs' : unionLeft h (boundaryInclusion A s) ∈ E.surfaceᶜ := fun h' =>
      (hemb.injective.mem_set_image.1 (hE.subset h')).elim hs hst
    rw [boundaryVertex_of_notMem hs hst, hr hs hs', hρ hj hs']
  have hc := boundaryInclusion_mem_torusBoundary_iff.1 hst
  let f : C(S.carrier, X.carrier) := (unionLeft h).comp (boundaryInclusion A)
  have hf : Injective f := hemb.injective.comp A.isBoundary_boundaryMap.2.1.injective
  have hU : IsClosed (f '' (connectedComponent s)ᶜ) :=
    (isOpen_connectedComponent.isClosed_compl.isCompact.image f.continuous).isClosed
  have key {c : ℝ} (hc : c ≠ 0) : E.side hc (Piece.of (hT hst) ((qmk d).map (unionLeft h))) ∈
      s(r (.inl (Piece.of hs (qmk d))), ρ (Piece.of hj ((qmk d).map (unionLeft h)))) := by
    obtain ⟨z, hz, ξ, hξ, hξE, hc⟩ := exists_short_fibre (x₀ := unionLeft h a) E (hT hst) hc
      (hU.isOpen_compl.mem_nhds fun h' => hf.mem_set_image.1 h' mem_connectedComponent)
    have hξ' : ∀ t, t ≠ 0 → ∀ s', ξ t ≠ i (boundaryInclusion A s') := fun t ht s' h' => by
      by_cases hs' : s' ∈ connectedComponent s
      · refine hξE t ht (h' ▸ hT (boundaryInclusion_mem_torusBoundary_iff.2 ?_))
        rwa [← connectedComponent_eq hs']
      · exact hξ t ⟨s', hs', h'.symm⟩
    rw [hc]
    refine Sym2.mem_iff.2 ((mem_range_or_of_seam h ξ hξ').imp (fun h1 => ?_) fun h1 => ?_)
    · obtain ⟨z, rfl⟩ : z ∈ range i := ξ.target ▸ h1 1
      obtain ⟨ζ, rfl⟩ := exists_map_path_eq (f := unionLeft h) hemb.isEmbedding ξ h1
      have hζ : ∀ t, ζ t ∈ C.surfaceᶜ := fun t h' => by
        obtain rfl | ht := eq_or_ne t 0
        · exact hs (ζ.source ▸ h')
        · exact hξE t ht (hE.superset ⟨_, .inl h', rfl⟩)
      rw [← Piece.of_trans hs (ζ.target ▸ hζ 1) _ ζ hζ, hr _ hz, Canon.quotient_map_trans]
      rfl
    · rw [← Piece.of_trans hj (ξ.target ▸ h1 1) _ ξ h1, hρ _ hz]
  rw [boundaryVertex_of_mem hs hst]
  exact Sym2.congr_right.1 ((hb _).trans ((Sym2.mem_and_mem_iff (E.minus_ne_plus_self hloc _)).1
    ⟨key _, key _⟩).symm)

end UniversalPairing
