/-
A taut piece whose germs are onto is a product.
-/
import Canon.Bridge.Proofs.Hyperbolic.Endgame.TruncationHaken
import Canon.Bridge.Proofs.Sutured.PieceBridge.OfSideBalanced
import Canon.Bridge.Proofs.Sutured.Product.Sides
import Canon.Bridge.Proofs.TorusTheorem.Surface.SurfaceGroup
import Canon.Manifold3.Fibration.Proofs.ClosedProduct
import Canon.Manifold3.Hierarchy.Proofs.CutCore
import Canon.Sutured.Floer.Proofs.Product.RootProduct

/-!
# The product structure of a taut piece with onto germs

Let the germs along both parts of the edge of a taut piece be onto.  Then every copy of the piece
by a sutured manifold has a product structure, whether or not the edge has sutures.

Route: both parts of the edge are incompressible by tautness and onto by the germs, so they carry
the fundamental group, and a compact irreducible 3-manifold between two such surfaces is a product.

## Main results

* `FurtherTheorems.ZeroSurgery.hasProductStructure_of_isGermOnto`
-/

noncomputable section

open Set Function Topology
open Canon Canon.Sutured FarFloer.FibredDetection FarFloer.Sutured
open scoped Manifold ContDiff unitInterval

namespace FurtherTheorems.ZeroSurgery

section Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N}

/-- A connected part `R₊` of the edge of a taut piece is incompressible if `R₋` is not empty. -/
theorem discsRetreat_rPlus (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (hc : IsConnected P.rPlus) (hm : P.rMinus.Nonempty) :
    Chartwise.DiscsRetreat P.side P.rPlus := by
  by_cases hne : P.sutures.Nonempty
  · let P' : Piece N :=
      { P with
        filled := ∅
        filled_subset := empty_subset _
        filled_components := fun _ h => h.elim }
    have hP' : P'.IsTaut := ⟨hP.spheresBoundBalls, hP.balanced, fun g hg =>
      hP.chi_le g ⟨hg.contMDiff, hg.regular, hg.transverse, hg.zero_iff, hg.pos_iff,
        hg.not_sphere⟩⟩
    have h := hP'.discsRetreat_rPlus_diff_filled hN hne
    rwa [show P'.filled = ∅ from rfl, sdiff_empty] at h
  · obtain ⟨x, hx⟩ := hc.nonempty
    have hcx : connectedComponentIn P.rPlus x = P.rPlus :=
      hc.isPreconnected.connectedComponentIn hx
    have h := hP.discsRetreat_of_closed_component hN hx
      (by rw [not_nonempty_iff_eq_empty.1 hne]; exact disjoint_empty _) (by
        rw [hcx]
        intro he
        obtain ⟨y, hy⟩ := hm
        have hy' : y ∈ P.rPlus := he.ge hy.1
        exact hne ⟨y, hy.1, le_antisymm hy.2 hy'.2⟩)
    rwa [hcx] at h

/-- A connected part `R₋` of the edge of a taut piece is incompressible if `R₊` is not empty. -/
theorem discsRetreat_rMinus (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (hc : IsConnected P.rMinus) (hp : P.rPlus.Nonempty) :
    Chartwise.DiscsRetreat P.side P.rMinus := by
  obtain ⟨Q, hQ, hQh, hQs⟩ := hP.exists_reverse
  have hside : Q.side = P.side := by simp only [Piece.side, hQh]
  have h1 : Q.rPlus = P.rMinus := by
    ext y
    simp [Piece.rPlus, Piece.rMinus, hQh, hQs]
  have h2 : Q.rMinus = P.rPlus := by
    ext y
    simp [Piece.rPlus, Piece.rMinus, hQh, hQs]
  have h := discsRetreat_rPlus hN hQ (h1 ▸ hc) (h2 ▸ hp)
  rwa [hside, h1] at h

/-- A connected part `R₊` of the edge without sutures is a closed orientable surface. -/
theorem isClosedTopologicalManifold_rPlus (hN : IsOrientableManifold 3 N)
    (hc : IsConnected P.rPlus) (hs : P.sutures = ∅) :
    IsClosedTopologicalManifold 2 P.rPlus ∧ IsOrientableManifold 2 P.rPlus := by
  obtain ⟨x, hx⟩ := hc.nonempty
  have hcx : connectedComponentIn P.rPlus x = P.rPlus := hc.isPreconnected.connectedComponentIn hx
  have hor : IsOrientableManifold 2 P.rPlus := by
    have h := P.isCompactSide.isOrientableManifold_edgeComponent hN hx.1
    rwa [show {y | P.height y = 0} = P.edge from rfl,
      Piece.connectedComponentIn_edge_eq hx (by rw [hs]; exact disjoint_empty _), hcx] at h
  refine ⟨⟨isCompact_iff_compactSpace.1 ?_, hor.1.t2Space, hor.1.secondCountable,
    manifoldBoundary_eq_empty_iff.1 ?_⟩, hor⟩
  · exact P.isCompact_edge.inter_right (isClosed_le continuous_const P.continuous_sign)
  · rw [(Piece.isTopologicalManifoldWithBoundary_rPlus P).2, hs]
    rfl

/-- A connected part `R₋` of the edge of a taut piece without sutures is a closed orientable
surface. -/
theorem isClosedTopologicalManifold_rMinus (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (hc : IsConnected P.rMinus) (hs : P.sutures = ∅) :
    IsClosedTopologicalManifold 2 P.rMinus ∧ IsOrientableManifold 2 P.rMinus := by
  obtain ⟨Q, -, hQh, hQs⟩ := hP.exists_reverse
  have h1 : Q.rPlus = P.rMinus := by
    ext y
    simp [Piece.rPlus, Piece.rMinus, hQh, hQs]
  rw [← h1] at hc ⊢
  refine isClosedTopologicalManifold_rPlus hN hc (Eq.trans ?_ hs)
  ext y
  simp [Piece.sutures, hQh, hQs]

end Piece

/-- The group of a closed orientable surface is not of order two. -/
theorem isEmpty_mulEquiv_zmod_two {S : Type} [TopologicalSpace S] [ConnectedSpace S]
    (hS : IsClosedTopologicalManifold 2 S) (hor : IsOrientableManifold 2 S) (x : S) :
    IsEmpty (FundamentalGroup S x ≃* Multiplicative (ZMod 2)) := by
  have := hS.compactSpace
  refine ⟨fun d => ?_⟩
  obtain ⟨g, -, hπ⟩ := hor.exists_surfaceGroup hS.interior_eq_univ
  obtain ⟨k⟩ := hπ x
  obtain ⟨f, hf⟩ := SurfaceWord.exists_hom_freeGroup_orientableWord g
    (w := k (d.symm (.ofAdd 1))) fun h => by
      rw [map_eq_one_iff _ k.injective, map_eq_one_iff _ d.symm.injective] at h
      exact absurd h (by decide)
  refine hf ((pow_eq_one_iff_left two_ne_zero).1 ?_)
  rw [← map_pow, ← map_pow, ← map_pow,
    show Multiplicative.ofAdd (1 : ZMod 2) ^ 2 = 1 by decide, map_one, map_one, map_one]

section Copy

open _root_.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o₀ : Manifold.Orientation (𝓡 3) N} {P : Piece N} {c : ℝ} {e : M → N}

/-- A side of the sutures of a copy of a piece is a side of the piece. -/
theorem isSideOfPiece (hc : γ.IsSideCopy o₀ P.height (fun x => c * P.sign x) e) (hc0 : 0 < c)
    {R : Set M} {a : ℝ} (hR : a = 1 ∧ R = γ.rPlus ∨ a = -1 ∧ R = γ.rMinus) :
    γ.IsSideOfPiece P e R a := by
  obtain ⟨δ, hδ, -, hp, hm⟩ := hc.exists_width
  have hoff : ∀ x ∈ (𝓡∂ 3).boundary M, (∀ i, x ∉ range (γ.collar i)) →
      (x ∈ γ.rPlus ∧ x ∉ γ.rMinus ∧ 0 < P.sign (e x)) ∨
        (x ∈ γ.rMinus ∧ x ∉ γ.rPlus ∧ P.sign (e x) < 0) := by
    intro x hx h
    have hb := γ.boundary_eq.subset hx
    rw [hc.tori_eq, union_empty] at hb
    rcases hb with (hb | hb) | hb
    · exact .inl ⟨hb, disjoint_left.1 γ.disjoint_rPlus_rMinus hb,
        (mul_pos_iff_of_pos_left hc0).1 (hδ.1.trans_le (hp x hb))⟩
    · exact .inr ⟨hb, disjoint_right.1 γ.disjoint_rPlus_rMinus hb,
        neg_of_mul_neg_right ((hm x hb).trans_lt (neg_lt_zero.2 hδ.1)) hc0.le⟩
    · obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hb
      exact absurd ⟨p, hp⟩ (h i)
  rcases hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact
      { abs_eq := abs_one
        isClosed := γ.isClosed_rPlus
        subset_boundary := fun x hx => γ.boundary_eq.superset (.inl (.inl (.inl hx)))
        subset_surfaceR := subset_union_left
        mem_collar := fun i p => by rw [one_mul, γ.mem_rPlus_iff]
        mem_off := fun x hx h => by
          rw [one_mul]
          rcases hoff x hx h with ⟨h1, -, h3⟩ | ⟨-, h2, h3⟩
          exacts [iff_of_true h1 h3.le, iff_of_false h2 h3.not_ge] }
  · exact
      { abs_eq := by norm_num
        isClosed := γ.isClosed_rMinus
        subset_boundary := fun x hx => γ.boundary_eq.superset (.inl (.inl (.inr hx)))
        subset_surfaceR := subset_union_right
        mem_collar := fun i p => by rw [γ.mem_rMinus_iff, neg_one_mul, le_neg]
        mem_off := fun x hx h => by
          rw [neg_one_mul, neg_nonneg]
          rcases hoff x hx h with ⟨-, h2, h3⟩ | ⟨h1, -, h3⟩
          exacts [iff_of_false h2 h3.not_ge, iff_of_true h1 h3.le] }

variable [T2Space N] [SigmaCompactSpace N]

/-- A copy of a piece in which spheres bound balls is irreducible. -/
theorem isIrreducible_of_sideCopy (hc : γ.IsSideCopy o₀ P.height (fun x => c * P.sign x) e)
    (hP : Chartwise.SpheresBoundBalls {x | 0 < P.height x}) : Manifold3.IsIrreducible M := by
  have hM : Canon.IsTopologicalManifoldWithBoundary 3 M :=
    have : SecondCountableTopology (EuclideanHalfSpace 3) :=
      TopologicalSpace.Subtype.secondCountableTopology _
    have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
  refine (Canon.isIrreducible_of_manifoldInterior hM ?_).toManifold3
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have him : e '' Canon.manifoldInterior 3 M = {n | 0 < P.height n} := by
    rw [show Canon.manifoldInterior 3 M = ((𝓡∂ 3).boundary M)ᶜ by
        rw [← Canon.manifoldBoundary_eq_boundary]; exact (compl_compl _).symm,
      image_compl_eq_range_sdiff_image hc.isEmbedding.injective, hc.range_eq, hc.image_boundary]
    ext n
    exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2),
      fun h => ⟨show 0 ≤ P.height n from le_of_lt h, show P.height n ≠ 0 from ne_of_gt h⟩⟩
  exact (Chartwise.SpheresBoundBalls.isIrreducible o₀.toOther P.isCompactSide.isOpen_pos hP
    ).of_homeomorph ((hc.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr him)).symm

/-- **A taut piece with onto germs is a product.**  If the germs along both parts of the edge of a
taut piece are onto, every copy of the piece has a product structure. -/
theorem hasProductStructure_of_isGermOnto
    (hc : γ.IsSideCopy o₀ P.height (fun x => c * P.sign x) e) (hc0 : 0 < c) (hP : P.IsTaut)
    (hg : IsGermOnto P.height P.sign) : γ.HasProductStructure := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hN : IsOrientableManifold 3 N := isOrientableManifold_of_manifoldOrientation o₀.toOther
  obtain ⟨h1, h2⟩ := isGroupoidOnto_parts_of_isGermOnto P hg
  have hside := isPathConnected_side P
  have hp := h2.isPathConnected hside
  have hm := h1.isPathConnected hside
  have hrp := discsRetreat_rPlus hN hP hp.isConnected hm.nonempty
  have hrm := discsRetreat_rMinus hN hP hm.isConnected hp.nonempty
  have hbp : ∀ (h : P.rPlus ⊆ P.side) (x : P.rPlus),
      Bijective (FundamentalGroup.map (ContinuousMap.inclusion h) x) := fun h x =>
    ⟨injective_map_inclusion_of_discsRetreat hrp h x, h2.surjective_map x⟩
  have hbm : ∀ (h : P.rMinus ⊆ P.side) (x : P.rMinus),
      Bijective (FundamentalGroup.map (ContinuousMap.inclusion h) x) := fun h x =>
    ⟨injective_map_inclusion_of_discsRetreat hrm h x, h1.surjective_map x⟩
  let E : M ≃ₜ ↥P.side := hc.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hc.range_eq)
  have : ConnectedSpace ↥P.side := isConnected_iff_connectedSpace.1 P.isConnected
  have : ConnectedSpace M := E.symm.surjective.connectedSpace E.symm.continuous
  have hneg : ∀ s : ℝ, c * s ≤ 0 ↔ s ≤ 0 := fun s => by
    rw [← not_lt, ← not_lt, mul_pos_iff_of_pos_left hc0]
  obtain ⟨hcP, hπP⟩ := bijective_map_of_part hc.isEmbedding hc.range_eq hc.image_boundary
    (isSideOfPiece hc hc0 (.inl ⟨rfl, rfl⟩)) (fun i p => by
      rw [one_mul, one_mul, ← (hc.sign_collar_iff i p.1 p.2).1, mul_nonneg_iff_of_pos_left hc0])
    (S := P.rPlus) (by simp [Piece.rPlus]) hp hbp
  obtain ⟨hcM, hπM⟩ := bijective_map_of_part hc.isEmbedding hc.range_eq hc.image_boundary
    (isSideOfPiece hc hc0 (.inr ⟨rfl, rfl⟩)) (fun i p => by
      rw [neg_one_mul, neg_one_mul, neg_nonneg, neg_nonneg, ← (hc.sign_collar_iff i p.1 p.2).2,
        hneg])
    (S := P.rMinus) (by simp [Piece.rMinus]) hm hbm
  have hirr := isIrreducible_of_sideCopy hc hP.spheresBoundBalls
  rcases P.sutures.eq_empty_or_nonempty with hs | ⟨z, hz⟩
  · -- the two ends are homeomorphic closed surfaces
    obtain ⟨hPc, hPo⟩ := isClosedTopologicalManifold_rPlus hN hp.isConnected hs
    obtain ⟨hMc, hMo⟩ := isClosedTopologicalManifold_rMinus hN hP hm.isConnected hs
    have hA : γ.annuli = ∅ := eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨i, -, -, -⟩ := mem_iUnion.1 hx
      have h0 := hc.sign_collar_iff i 1 0
      have h1 : e (γ.collar i (1, 0)) ∈ P.sutures :=
        ⟨hc.image_boundary.subset (mem_image_of_mem e (γ.collar_subset i (mem_range_self _))),
          le_antisymm ((hneg _).1 (h0.2.2 le_rfl))
            ((mul_nonneg_iff_of_pos_left hc0).1 (h0.1.2 le_rfl))⟩
      exact (hs.subset h1).elim
    obtain ⟨S, _, _, _, _, _, g, hgb⟩ := exists_surfaceModel γ hc.tori_eq (R := γ.rPlus)
      (.inl ⟨rfl, rfl⟩)
    have hSb : (𝓡∂ 2).boundary S = ∅ := eq_empty_of_forall_notMem fun p hp =>
      (hA.subset ((hgb p).1 hp)).elim
    obtain ⟨φ⟩ := hc.nonempty_partHomeomorph (.inl ⟨rfl, rfl⟩)
    obtain ⟨ψ⟩ := hc.nonempty_partHomeomorph (.inr ⟨rfl, rfl⟩)
    let κ : S ≃ₜ P.rPlus := g.trans (φ.trans (Homeomorph.setCongr (Set.ext fun y =>
      and_congr_right' (by rw [one_mul, mul_nonneg_iff_of_pos_left hc0]))))
    let κ' : γ.rMinus ≃ₜ P.rMinus := ψ.trans (Homeomorph.setCongr (Set.ext fun y =>
      and_congr_right' (by rw [neg_one_mul, neg_nonneg, hneg])))
    have : ConnectedSpace γ.rPlus := isConnected_iff_connectedSpace.1 hcP
    have : ConnectedSpace S := g.symm.surjective.connectedSpace g.symm.continuous
    have : ConnectedSpace P.rPlus := isConnected_iff_connectedSpace.1 hp.isConnected
    have : ConnectedSpace P.rMinus := isConnected_iff_connectedSpace.1 hm.isConnected
    let k : ∀ p : S, FundamentalGroup S p ≃* FundamentalGroup P.rPlus (κ p) := fun p =>
      MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective κ p)
    have hS2 : ∀ p : S, IsEmpty (FundamentalGroup S p ≃* Multiplicative (ZMod 2)) := fun p =>
      ⟨fun d => (isEmpty_mulEquiv_zmod_two hPc hPo (κ p)).false ((k p).symm.trans d)⟩
    obtain ⟨p₀⟩ := (inferInstance : Nonempty S)
    have hsph : IsEmpty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨fun d =>
      (hP.sphereFree_rPlus (κ p₀) (κ p₀).2).false ((Homeomorph.setCongr
        (hp.isConnected.isPreconnected.connectedComponentIn (κ p₀).2)).trans (κ.symm.trans d))⟩
    obtain ⟨χ, hχ⟩ := Manifold3.exists_hom_of_closed_surface hSb hsph hS2 p₀
    have : Nontrivial (FundamentalGroup S p₀) := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      exact hχ (Subsingleton.elim _ _)
    have : Nontrivial (FundamentalGroup P.rPlus (κ p₀)) := (k p₀).symm.toEquiv.nontrivial
    have : PathConnectedSpace ↥P.side := isPathConnected_iff_pathConnectedSpace.1 hside
    obtain ⟨y₀⟩ := (inferInstance : Nonempty P.rMinus)
    obtain ⟨G, -, -⟩ := exists_homeomorph_inducing hPc hMc hPo hMo
      ((MulEquiv.ofBijective _ (hbp h2.subset (κ p₀))).trans
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath _ _)).trans
          (MulEquiv.ofBijective _ (hbm h1.subset y₀)).symm))
    let j : S ≃ₜ γ.rMinus := κ.trans (G.trans κ'.symm)
    let i₀ : C(S, M) :=
      (⟨Subtype.val, continuous_subtype_val⟩ : C(γ.rPlus, M)).comp (g : C(S, γ.rPlus))
    let i₁ : C(S, M) :=
      (⟨Subtype.val, continuous_subtype_val⟩ : C(γ.rMinus, M)).comp (j : C(S, γ.rMinus))
    have hr₀ : range i₀ = γ.rPlus := by
      show range (Subtype.val ∘ g) = _
      rw [g.surjective.range_comp, Subtype.range_coe]
    have hr₁ : range i₁ = γ.rMinus := by
      show range (Subtype.val ∘ j) = _
      rw [j.surjective.range_comp, Subtype.range_coe]
    obtain ⟨H, hH0, hH1⟩ := Manifold3.exists_homeomorph_prod_of_boundaryless hirr hSb hsph hS2
      i₀ i₁ (IsEmbedding.subtypeVal.comp g.isEmbedding) (IsEmbedding.subtypeVal.comp j.isEmbedding)
      (hr₀ ▸ hr₁ ▸ γ.disjoint_rPlus_rMinus) (by
        rw [hr₀, hr₁, γ.boundary_eq, hc.tori_eq, union_empty, union_eq_left]
        intro x hx
        obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
        exact (hA.subset (mem_iUnion.2 ⟨i, p, Ioo_subset_Icc_self hp, rfl⟩)).elim)
      (fun p => by
        rw [funext fun v => FundamentalGroup.map_comp_apply
          (⟨Subtype.val, continuous_subtype_val⟩ : C(γ.rPlus, M)) (g : C(S, γ.rPlus)) p v]
        exact (hπP _).comp (FundamentalGroup.map_homeomorph_bijective g p))
      (fun p => by
        rw [funext fun v => FundamentalGroup.map_comp_apply
          (⟨Subtype.val, continuous_subtype_val⟩ : C(γ.rMinus, M)) (j : C(S, γ.rMinus)) p v]
        exact (hπM _).comp (FundamentalGroup.map_homeomorph_bijective j p))
    let a : Icc (-1 : ℝ) 1 ≃ₜ I :=
      (iccHomeoI (-1 : ℝ) 1 (by norm_num)).trans unitInterval.symmHomeomorph
    have ha : ∀ t : Icc (-1 : ℝ) 1, (a t : ℝ) = (1 - t) / 2 := fun t => by
      show 1 - ((iccHomeoI (-1 : ℝ) 1 _ t : I) : ℝ) = _
      rw [iccHomeoI_apply_coe]
      ring
    refine ⟨hc.tori_eq, (g.symm.prodCongr a).trans H, fun x => ?_, ?_, ?_⟩
    · show H (g.symm x, a ⟨1, _⟩) = _
      rw [show a ⟨1, by norm_num⟩ = 0 from Subtype.ext (by rw [ha]; norm_num), hH0]
      exact congrArg Subtype.val (g.apply_symm_apply x)
    · rw [← hr₁, ← hH1]
      ext y
      constructor
      · rintro ⟨⟨x, t⟩, ht, rfl⟩
        exact ⟨g.symm x, congrArg (fun s => H (g.symm x, s)) (Subtype.ext (by
          rw [ha, show (t : ℝ) = -1 from ht]
          norm_num) : a t = 1).symm⟩
      · rintro ⟨p, rfl⟩
        refine ⟨(g p, ⟨-1, by norm_num⟩), rfl, ?_⟩
        show H (g.symm (g p), a ⟨-1, _⟩) = _
        rw [g.symm_apply_apply, show a ⟨-1, by norm_num⟩ = 1 from
          Subtype.ext (by rw [ha]; norm_num)]
    · simp [hA]
  · have hedge : IsConnected P.edge := by
      have h := IsConnected.union ⟨z, (⟨hz.1, hz.2.ge⟩ : z ∈ P.rPlus),
        (⟨hz.1, hz.2.le⟩ : z ∈ P.rMinus)⟩ hp.isConnected hm.isConnected
      rwa [show P.rPlus ∪ P.rMinus = P.edge from Set.ext fun x =>
        ⟨fun h => h.elim And.left And.left, fun h => (le_total 0 (P.sign x)).imp (.intro h)
          (.intro h)⟩] at h
    refine (isProduct_of_bijective_map γ (hc.isBalanced (fun y hy => ?_) (fun y hy => ?_) ?_) hirr
      hcP hcM hπP hπM).hasProductStructure
    · rw [P.isConnected.isPreconnected.connectedComponentIn hy]
      exact ⟨z, hz.1.ge, hz.1⟩
    · rw [show connectedComponentIn {x | P.height x = 0} y = P.edge from
        hedge.isPreconnected.connectedComponentIn hy]
      exact ⟨z, hz.1, show c * P.sign z = 0 by rw [hz.2, mul_zero]⟩
    · rw [show {y | P.height y = 0 ∧ 0 ≤ c * P.sign y} = P.rPlus from Set.ext fun y =>
          and_congr_right' (mul_nonneg_iff_of_pos_left hc0),
        show {y | P.height y = 0 ∧ c * P.sign y ≤ 0} = P.rMinus from Set.ext fun y =>
          and_congr_right' (hneg _)]
      exact hP.balanced

end Copy

end FurtherTheorems.ZeroSurgery
