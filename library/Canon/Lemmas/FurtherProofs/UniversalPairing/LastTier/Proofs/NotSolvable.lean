/-
The fundamental groups of unions along surfaces of infinite index are not solvable.
-/
import Canon.Lemmas.LowDimensionalTopology.Mirror.FreeReflections
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.SeamBranch
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.SeamUnion

/-!
# Unions with groups that are not solvable

A group that acts on a tree contains a free group of rank two if the stabilisers of both ends of an
edge move the other end to infinitely many places.  So the fundamental group of a union of two
three-manifolds is not solvable, if a component of the surface has infinite index on both sides.

## Main results

* `UniversalPairing.not_isSolvable_of_infinite_orbits`: groups that act on trees.
* `UniversalPairing.seam_ends_injective`: an edge of the tree of a seam is known from its ends.
* `UniversalPairing.not_isSolvable_union`: unions.
-/

open BordismB Function MulAction Set FieldTheoryResults.UniversalPairing
open Canon (Piece TwoSidedCut)
open Canon.TreeSplitting (PreservesAdj)
open Path.Homotopic.Quotient renaming mk → qmk

open scoped Manifold Topology

noncomputable section

namespace UniversalPairing

/-- **A group that acts on a tree is not solvable** if the stabilisers of both ends of an edge move
the other end to infinitely many places. -/
theorem not_isSolvable_of_infinite_orbits {G : Type} {V : Type*} [Group G] [MulAction G V]
    {T : SimpleGraph V} (hT : T.IsTree) (hadj : PreservesAdj G T) {v w : V} (hvw : T.Adj v w)
    (hv : (orbit (stabilizer G v) w).Infinite) (hw : (orbit (stabilizer G w) v).Infinite) :
    ¬ Group.IsSolvable G := by
  have key : ∀ {v w : V}, (orbit (stabilizer G v) w).Infinite → ∃ g : Fin 2 → G,
      (∀ i, g i • v = v) ∧ (∀ i, g i • w ≠ w) ∧ g 0 • w ≠ g 1 • w := fun {v w} h => by
    obtain ⟨_, ⟨g, rfl⟩, hg⟩ := h.exists_notMem_finite (finite_singleton w)
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := h.exists_notMem_finite (toFinite {w, (g : G) • w})
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hg hk
    refine ⟨![g, k], fun i => ?_, fun i => ?_, fun e => hk.2 e.symm⟩
    · fin_cases i
      exacts [g.2, k.2]
    · fin_cases i
      exacts [hg, hk.1]
  obtain ⟨g, hg, hgw, hgne⟩ := key hv
  obtain ⟨k, hk, hkv, hkne⟩ := key hw
  have hkg : ∀ i, (k i * (g i)⁻¹) • v = k i • v := fun i => by
    rw [mul_smul, inv_smul_eq_iff.2 (hg i).symm]
  have h := injective_lift_of_branches hT hadj hvw (a := fun i => k i * (g i)⁻¹)
    (u := fun i => g i • w) (fun i => by simpa only [hg] using hadj (g i) hvw) hgw hgne
    (fun i => by rw [mul_smul, inv_smul_smul, hk]) (fun i => by rw [hkg]; exact hkv i)
    (by rw [hkg, hkg]; exact hkne)
  exact LowDimensionalTopology.MirrorGroup.not_isSolvable_of_injective_freeGroup
    (f := (FreeGroup.lift fun i => k i * (g i)⁻¹).comp
      (FreeGroup.freeGroupCongr finTwoEquiv.symm).toMonoidHom)
    (h.comp (FreeGroup.freeGroupCongr finTwoEquiv.symm).injective)

section Seam

variable {M : Type*} [TopologicalSpace M] {K L : Set M}

/-- **An edge of the tree of a seam is known from its ends.** -/
theorem seam_ends_injective [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a)) (C : TwoSidedCut M) (hC : C.surface = K ∩ L)
    (hK : ∀ s t, C.collar (s, t) ∈ K ↔ 0 ≤ t) (hL : ∀ s t, C.collar (s, t) ∈ L ↔ t ≤ 0) {x₀ : M}
    {e e' : Piece x₀ (K ∩ L)}
    (h1 : Piece.ofSubset inter_subset_left e = Piece.ofSubset inter_subset_left e')
    (h2 : Piece.ofSubset inter_subset_right e = Piece.ofSubset inter_subset_right e') : e = e' := by
  -- pieces of the surface that are joined on one side have the same end there
  have key : ∀ {a : ℝ} (ha : a ≠ 0) {P : Set M}, (∀ {x y : M}, x ∈ C.surfaceᶜ → y ∈ C.surfaceᶜ →
      ∀ η : Path x y, (∀ t, η t ∈ P) → ∃ η' : Path x y, (∀ t, η' t ∈ C.surfaceᶜ) ∧
        η'.Homotopic η) → (∀ s t, 0 ≤ a * t → C.collar (s, t) ∈ P) → ∀ {x y : M}
      (hx : x ∈ C.surface) (hy : y ∈ C.surface) (p : Path.Homotopic.Quotient x₀ x) (η : Path x y),
      (∀ t, η t ∈ P) → C.side ha (Piece.of hx p) = C.side ha (Piece.of hy (p.trans (qmk η))) := by
    intro a ha P hpush hP x y hx hy p η hη
    let o : ∀ {x : M} (hx : x ∈ C.surface), Path x (C.collar (⟨x, hx⟩, a)) := fun {x} hx =>
      (C.fibrePath ⟨x, hx⟩ 0 a).cast (C.collar_zero ⟨x, hx⟩).symm rfl
    have ho : ∀ {x : M} (hx : x ∈ C.surface) t, o hx t ∈ P := fun hx t => hP _ _ (by
      rw [Path.segment_apply, AffineMap.lineMap_apply_ring', sub_zero, add_zero]
      nlinarith [t.2.1, mul_self_nonneg a])
    obtain ⟨η', hη', h⟩ := hpush (fun h => ha (C.collar_mem_surface_iff.1 h))
      (fun h => ha (C.collar_mem_surface_iff.1 h)) (((o hx).symm.trans η).trans (o hy)) fun t => by
        have h := mem_range_self (f := ⇑(((o hx).symm.trans η).trans (o hy))) t
        rw [Path.trans_range, Path.trans_range, Path.symm_range] at h
        rcases h with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩
        exacts [hs ▸ ho hx s, hs ▸ hη s, hs ▸ ho hy s]
    refine Piece.of_eq_of_iff.2 ⟨η', hη', ?_⟩
    rw [Path.Homotopic.Quotient.eq.2 h, C.out_eq, C.out_eq, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (qmk (o hx)), Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  obtain ⟨x, hx, p, rfl⟩ := e.exists_of
  obtain ⟨y, hy, q, rfl⟩ := e'.exists_of
  obtain ⟨η, hη, hηq⟩ := Piece.of_eq_of_iff.1 h1
  obtain ⟨θ, hθ, hθq⟩ := Piece.of_eq_of_iff.1 h2
  have hx' : x ∈ C.surface := hC ▸ hx
  have hy' : y ∈ C.surface := hC ▸ hy
  have hplus := key one_ne_zero (exists_path_push C hK)
    (fun s t ht => (hK s t).2 (by linarith)) hx' hy' p η hη
  have hminus := key (neg_ne_zero.2 one_ne_zero) (exists_path_push
    { C with
      collar := fun p => C.collar (p.1, -p.2)
      isOpenEmbedding := C.isOpenEmbedding.comp
        ((Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding
      collar_zero := fun s => by rw [neg_zero, C.collar_zero] }
    fun s t => (hL s (-t)).trans neg_nonpos) (fun s t ht => (hL s t).2 (by linarith)) hx' hy' p θ hθ
  rw [← hθq] at hminus
  rw [← hηq] at hplus
  obtain ⟨ζ, hζ, e⟩ := Piece.of_eq_of_iff.1 (C.ends_injective hloc hminus hplus)
  exact Piece.of_eq_of_iff.2 ⟨ζ, fun t => hC ▸ hζ t, e⟩

/-- **Infinitely many edges at a vertex.**  The surface has infinite index in the group of a
side. -/
theorem infinite_orbit_of_not_finiteIndex {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(Y, M)} {d : C(Z, Y)} {z : Z} (hf : Injective (FundamentalGroup.map f (d z)))
    (hfK : ∀ y, f y ∈ K) (hd : Topology.IsEmbedding (f.comp d)) (hKL : K ∩ L ⊆ range (f.comp d))
    (hz : ¬ (FundamentalGroup.map d z).range.FiniteIndex) {x₀ : M} (hx₀ : f (d z) = x₀)
    (hx : x₀ ∈ K ∩ L)
    (hends : ∀ g : FundamentalGroup M x₀,
      g • Piece.of hx.1 (.refl x₀) = Piece.of hx.1 (.refl x₀) →
      g • Piece.of hx.2 (.refl x₀) = Piece.of hx.2 (.refl x₀) →
      g • Piece.of hx (.refl x₀) = Piece.of hx (.refl x₀)) :
    (orbit (stabilizer (FundamentalGroup M x₀) (Piece.of hx.1 (.refl x₀)))
      (Piece.of hx.2 (.refl x₀))).Infinite := by
  subst hx₀
  intro hfin
  set G := FundamentalGroup M (f (d z))
  -- loops in the side fix its piece
  have hfix : ∀ l : FundamentalGroup Y (d z), FundamentalGroup.map f (d z) l •
      Piece.of hx.1 (.refl _) = Piece.of hx.1 (.refl _) := fun l => by
    induction l using Path.Homotopic.Quotient.ind with | mk l =>
    refine (Piece.of_eq_of_iff.2 ⟨(l.map f.continuous).symm, fun t => hfK _, ?_⟩).symm
    exact (Path.Homotopic.Quotient.trans_refl _).trans (Path.Homotopic.Quotient.refl_trans _).symm
  let φ : FundamentalGroup Y (d z) →* stabilizer G (Piece.of hx.1 (.refl (f (d z)))) :=
    (FundamentalGroup.map f (d z)).codRestrict _ hfix
  let N := stabilizer (stabilizer G (Piece.of hx.1 (.refl (f (d z)))))
    (Piece.of hx.2 (.refl (f (d z))))
  have : N.FiniteIndex :=
    ⟨by rw [index_stabilizer]; exact ncard_ne_zero_of_mem (mem_orbit_self _) hfin⟩
  have : (N.comap φ).FiniteIndex := ⟨by
    rw [Subgroup.index_comap]
    exact Subgroup.FiniteIndex.index_ne_zero (H := N.subgroupOf φ.range)⟩
  refine hz (Subgroup.finiteIndex_of_le (H := N.comap φ) fun l hl => ?_)
  -- the loop of an element that fixes both pieces lies in the surface
  obtain ⟨η, hη, h⟩ := Piece.of_eq_of_iff.1 (hends _ (hfix l) hl).symm
  let e := hd.toHomeomorph
  let ζ : Path z z := ⟨⟨fun t => e.symm ⟨η t, hKL (hη t)⟩, by fun_prop⟩,
    e.symm_apply_eq.2 (Subtype.ext η.source), e.symm_apply_eq.2 (Subtype.ext η.target)⟩
  have hζ : ζ.map (f.comp d).continuous = η :=
    Path.ext (funext fun t => congrArg Subtype.val (e.apply_symm_apply _))
  refine ⟨(FundamentalGroup.fromPath (qmk ζ))⁻¹, hf ?_⟩
  rw [map_inv, map_inv, inv_eq_iff_eq_inv]
  exact (congrArg qmk hζ).trans ((Path.Homotopic.Quotient.refl_trans _).symm.trans
    (h.symm.trans (Path.Homotopic.Quotient.trans_refl _)))

end Seam

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S}
  {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold 3}
  {i : A.carrier → X.carrier} {j : B.carrier → X.carrier}

/-- **The fundamental group of a union is not solvable**, if a component of the surface has infinite
index in the groups of both parts. -/
theorem not_isSolvable_union [ConnectedSpace X.carrier] (h : A.IsUnionAlong B a b X i j)
    (hSA : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion A) p))
    (hSB : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion B) p)) {s : S.carrier}
    (hA : ¬ (FundamentalGroup.map (boundaryInclusion A) s).range.FiniteIndex)
    (hB : ¬ (FundamentalGroup.map (boundaryInclusion B) s).range.FiniteIndex) (x : X.carrier) :
    ¬ Group.IsSolvable (FundamentalGroup X.carrier x) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨hAX, hBX⟩ := injective_map_union h hSA hSB
  let x₀ : X.carrier := i (boundaryInclusion A s)
  have hx : x₀ ∈ range i ∩ range j := (seamHomeomorph h s).2
  have hj : unionRight h (boundaryInclusion B s) = x₀ :=
    ((h.2.2.2.2.2.2.2.1 _ _).2 ⟨s, rfl, rfl⟩).symm
  have hends : ∀ g : FundamentalGroup X.carrier x₀,
      g • Piece.of hx.1 (.refl x₀) = Piece.of hx.1 (.refl x₀) →
      g • Piece.of hx.2 (.refl x₀) = Piece.of hx.2 (.refl x₀) →
      g • Piece.of hx (.refl x₀) = Piece.of hx (.refl x₀) := fun g h1 h2 =>
    seam_ends_injective (Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡 3) (M := X.carrier))
      (seamCut h) rfl (fun s t => (unionBicollar_mem_range_left h).trans neg_nonpos)
      (fun s t => (unionBicollar_mem_range_right h).trans neg_nonneg)
      ((Piece.ofSubset_smul _ g _).trans h1) ((Piece.ofSubset_smul _ g _).trans h2)
  have hmeet := fun p q => (h.2.2.2.2.2.2.2.1 p q).1
  have h1 := infinite_orbit_of_not_finiteIndex (K := range i) (L := range j) (f := unionLeft h)
    (hAX _) mem_range_self
    (((unionLeft h).continuous.isClosedEmbedding h.2.2.2.2.1).isEmbedding.comp
      A.isBoundary_boundaryMap.2.1)
    (by
      rintro _ ⟨⟨p, rfl⟩, q, hq⟩
      obtain ⟨s, rfl, -⟩ := hmeet p q hq.symm
      exact ⟨s, rfl⟩) hA rfl hx hends
  have h2 := infinite_orbit_of_not_finiteIndex (K := range j) (L := range i) (f := unionRight h)
    (hBX _) mem_range_self
    (((unionRight h).continuous.isClosedEmbedding h.2.2.2.2.2.1).isEmbedding.comp
      B.isBoundary_boundaryMap.2.1)
    (by
      rintro _ ⟨⟨q, rfl⟩, p, hp⟩
      obtain ⟨s, -, rfl⟩ := hmeet p q hp
      exact ⟨s, rfl⟩) hB hj hx.symm fun g h1 h2 => by
        obtain ⟨η, hη, e⟩ := Piece.of_eq_of_iff.1 (hends g h2 h1)
        exact Piece.of_eq_of_iff.2 ⟨η, fun t => (hη t).symm, e⟩
  have key := not_isSolvable_of_infinite_orbits (isTree_union h x₀)
    (preservesAdj_seamGraph (range i) (range j) x₀)
    (seamGraph_adj_inl_inr.2 ⟨Piece.of hx (.refl x₀), rfl, rfl⟩)
    ((h1.image Sum.inr_injective.injOn).mono (by
      rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨⟨g.1, congrArg Sum.inl g.2⟩, rfl⟩))
    ((h2.image Sum.inl_injective.injOn).mono (by
      rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨⟨g.1, congrArg Sum.inr g.2⟩, rfl⟩))
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x x₀)
  exact fun _ => key (Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective)

end UniversalPairing
