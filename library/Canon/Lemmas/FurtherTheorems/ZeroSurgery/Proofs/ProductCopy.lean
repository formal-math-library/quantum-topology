/-
A taut piece with onto germs is a product.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.SutureWinding
import Canon.Bridge.Proofs.Sutured.PieceBridge.OfSide
import Canon.Bridge.Proofs.Sutured.PieceBridge.OfSideBalanced
import Canon.Bridge.Proofs.Sutured.Product.Sides
import Canon.KnotFloer.Proofs.Fibred.ChildGerms
import Canon.Lemmas.FurtherTheory.OddTheory.SurfaceHomology
import Canon.Lemmas.Manifold3.IrreducibleSubset
import Canon.Lemmas.RegularNeighbourhood.HigherGenus
import Canon.Manifold3.Fibration.Proofs.ClosedProduct
import Canon.Manifold3.Hierarchy.Proofs.CutCore
import Canon.Sutured.Floer.Proofs.Product.GermParts
import Canon.Sutured.Floer.Proofs.Product.Recognition
import Canon.Sutured.Floer.Proofs.Product.SideGroup

/-!
# Pieces that are products

When the germs along the edge of a taut piece are onto and there is nothing to fill, both parts of
the edge carry the fundamental group of the piece.  So the copy of the piece as a sutured manifold
is a product: with sutures by the recognition of products between bordered surfaces, without
sutures by that between closed surfaces, which needs a class on the upper part to exclude spheres.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_productCopy`
-/

noncomputable section

open Set Filter Function Topology Sutured Sutured.SuturedManifold Canon.Sutured
open FarFloer.FibredDetection FarFloer.Sutured
open scoped Manifold ContDiff unitInterval

namespace FurtherTheorems.ZeroSurgery

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {Q : Piece M}

/-- In a taut piece without sutures a connected part `R₊` that is not the whole edge is a component
of the edge, and its loops that bound discs in the piece bound discs there. -/
private theorem discsRetreat_rPlus_of_sutures_eq_empty (hN : Canon.IsOrientableManifold 3 M)
    (hQ : Q.IsTaut) (hs : Q.sutures = ∅) (hc : IsConnected Q.rPlus) (hm : Q.rMinus.Nonempty) :
    Canon.Chartwise.DiscsRetreat Q.side Q.rPlus ∧
      ∀ x ∈ Q.rPlus, connectedComponentIn Q.edge x = Q.rPlus := by
  obtain ⟨x, hx⟩ := hc.nonempty
  have hC : ∀ x ∈ Q.rPlus, connectedComponentIn Q.rPlus x = Q.rPlus := fun x hx =>
    hc.isPreconnected.connectedComponentIn hx
  have hd : ∀ x, Disjoint (connectedComponentIn Q.rPlus x) Q.sutures := fun x => by
    rw [hs]
    exact disjoint_empty _
  refine ⟨?_, fun y hy => (Piece.connectedComponentIn_edge_eq hy (hd y)).trans (hC y hy)⟩
  have h := hQ.discsRetreat_of_closed_component hN hx (hd x) ?_
  · rwa [hC x hx] at h
  · rw [hC x hx]
    intro he
    obtain ⟨y, hy⟩ := hm
    have hy' : y ∈ Q.rPlus := he ▸ hy.1
    exact (hs ▸ (⟨hy.1, le_antisymm hy.2 hy'.2⟩ : y ∈ Q.sutures) : y ∈ (∅ : Set M))

/-- Both parts of the edge of a taut piece with onto germs and nothing to fill are connected and
carry the fundamental group of the piece. -/
private theorem bijective_map_parts (hN : Canon.IsOrientableManifold 3 M) (hQ : Q.IsTaut)
    (hf : Q.filled = ∅) (hG : IsGermOnto Q.height Q.sign) :
    (IsPathConnected Q.rPlus ∧ ∀ (h : Q.rPlus ⊆ Q.side) (x : Q.rPlus),
      Bijective (FundamentalGroup.map (ContinuousMap.inclusion h) x)) ∧
    (IsPathConnected Q.rMinus ∧ ∀ (h : Q.rMinus ⊆ Q.side) (x : Q.rMinus),
      Bijective (FundamentalGroup.map (ContinuousMap.inclusion h) x)) ∧
    (Q.sutures = ∅ → (∀ x ∈ Q.rPlus, connectedComponentIn Q.edge x = Q.rPlus) ∧
      ∀ x ∈ Q.rMinus, connectedComponentIn Q.edge x = Q.rMinus) := by
  obtain ⟨h1, h2⟩ := isGroupoidOnto_parts_of_isGermOnto Q hG
  have hside := isPathConnected_side Q
  have hcM := h1.isPathConnected hside
  have hcP := h2.isPathConnected hside
  have hcl : Q.sutures = ∅ → (Canon.Chartwise.DiscsRetreat Q.side Q.rPlus ∧
      ∀ x ∈ Q.rPlus, connectedComponentIn Q.edge x = Q.rPlus) ∧
      Canon.Chartwise.DiscsRetreat Q.side Q.rMinus ∧
        ∀ x ∈ Q.rMinus, connectedComponentIn Q.edge x = Q.rMinus := fun hs => by
    refine ⟨discsRetreat_rPlus_of_sutures_eq_empty hN hQ hs hcP.isConnected hcM.nonempty, ?_⟩
    obtain ⟨P, hP, hh, hsg⟩ := hQ.exists_reverse
    have hside : P.side = Q.side := by simp only [Piece.side, hh]
    have hedge : P.edge = Q.edge := by simp only [Piece.edge, hh]
    have hR : P.rPlus = Q.rMinus := by
      ext y
      simp [Piece.rPlus, Piece.rMinus, hh, hsg]
    have hR' : P.rMinus = Q.rPlus := by
      ext y
      simp [Piece.rPlus, Piece.rMinus, hh, hsg]
    have hsut : P.sutures = Q.sutures := by
      ext y
      simp [Piece.sutures, hh, hsg]
    have h := discsRetreat_rPlus_of_sutures_eq_empty hN hP (hsut.trans hs)
      (hR ▸ hcM.isConnected) (hR' ▸ hcP.nonempty)
    rwa [hside, hedge, hR] at h
  obtain ⟨hrP, hrM⟩ : Canon.Chartwise.DiscsRetreat Q.side Q.rPlus ∧
      Canon.Chartwise.DiscsRetreat Q.side Q.rMinus := by
    rcases Q.sutures.eq_empty_or_nonempty with hs | hs
    · exact ⟨(hcl hs).1.1, (hcl hs).2.1⟩
    · have hrM := hQ.discsRetreat_rMinus_diff_filled hN hs
      have hrP := hQ.discsRetreat_rPlus_diff_filled hN hs
      rw [hf, sdiff_empty] at hrM hrP
      exact ⟨hrP, hrM⟩
  exact ⟨⟨hcP, fun h x => ⟨injective_map_inclusion_of_discsRetreat hrP h x, h2.surjective_map x⟩⟩,
    ⟨hcM, fun h x => ⟨injective_map_inclusion_of_discsRetreat hrM h x, h1.surjective_map x⟩⟩,
    fun hs => ⟨(hcl hs).1.2, (hcl hs).2.2⟩⟩

omit [CompactSpace M] in
/-- A component of the edge of a compact side has a genus. -/
private theorem exists_isOfType_edge [SigmaCompactSpace M] {h : M → ℝ}
    (hh : Canon.Chartwise.IsCompactSide h) (o₀ : Manifold.Orientation (𝓡 3) M) {x : M}
    (hx : h x = 0) : ∃ g, Surface.IsOfType ↥(connectedComponentIn {y | h y = 0} x) g 0 0 := by
  obtain ⟨f, -, hf, ⟨m⟩⟩ := hh.exists_levelModel o₀.toOther
  let φ : m.surface.carrier ≃ₜ {y | h y = 0} :=
    m.zeroHomeomorph.trans (Homeomorph.setCongr (Set.ext hf))
  obtain ⟨g, hg⟩ := FurtherTheory.OddTheory.exists_isOfType_connectedComponent
    { carrier := m.surface.carrier
      orientation := .ofOther m.surface.orientation } (φ.symm ⟨x, hx⟩)
  have hi := φ.image_connectedComponentIn (mem_univ (φ.symm ⟨x, hx⟩))
  rw [connectedComponentIn_univ, image_univ, φ.range_coe, connectedComponentIn_univ,
    φ.apply_symm_apply] at hi
  rw [connectedComponentIn_eq_image (F := {y | h y = 0}) hx, ← hi]
  exact ⟨g, hg.of_homeomorph ((φ.image _).trans (IsEmbedding.subtypeVal.homeomorphImage _))⟩

section Copy

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y] [CompactSpace Y] [T2Space Y] {o : Manifold.Orientation (𝓡∂ 3) Y}
  {γ : SuturedManifold o} {o₀ : Manifold.Orientation (𝓡 3) M} {e : Y → M}

omit [T2Space M] [CompactSpace M] in
/-- In a copy of a piece `R₊` and `R₋` are its two sides. -/
private theorem isSideOfPiece (hc : γ.IsSideCopy o₀ Q.height Q.sign e) :
    γ.IsSideOfPiece Q e γ.rPlus 1 ∧ γ.IsSideOfPiece Q e γ.rMinus (-1) := by
  obtain ⟨δ, hδ, -, hP, hm⟩ := hc.exists_width
  have hoff : ∀ x ∈ (𝓡∂ 3).boundary Y, (∀ i, x ∉ range (γ.collar i)) →
      (x ∈ γ.rPlus ∧ x ∉ γ.rMinus ∧ δ ≤ Q.sign (e x)) ∨
        (x ∈ γ.rMinus ∧ x ∉ γ.rPlus ∧ Q.sign (e x) ≤ -δ) := fun x hx h => by
    have hb := γ.boundary_eq.subset hx
    rw [hc.tori_eq, union_empty] at hb
    rcases hb with (hb | hb) | hb
    · exact Or.inl ⟨hb, disjoint_left.1 γ.disjoint_rPlus_rMinus hb, hP _ hb⟩
    · exact Or.inr ⟨hb, disjoint_right.1 γ.disjoint_rPlus_rMinus hb, hm _ hb⟩
    · obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hb
      exact absurd ⟨p, hp⟩ (h i)
  refine ⟨⟨abs_one, γ.isClosed_rPlus,
      fun x hx => γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl hx))), subset_union_left,
      fun i p => by rw [one_mul, γ.mem_rPlus_iff], fun x hx h => ?_⟩,
    ⟨by norm_num, γ.isClosed_rMinus,
      fun x hx => γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr hx))), subset_union_right,
      fun i p => by rw [γ.mem_rMinus_iff, neg_one_mul, le_neg], fun x hx h => ?_⟩⟩
  · rcases hoff x hx h with ⟨h1, -, h3⟩ | ⟨-, h2, h3⟩
    · exact iff_of_true h1 (by linarith [hδ.1])
    · exact iff_of_false h2 (by linarith [hδ.1])
  · rcases hoff x hx h with ⟨-, h2, h3⟩ | ⟨h1, -, h3⟩
    · exact iff_of_false h2 (by linarith [hδ.1])
    · exact iff_of_true h1 (by linarith [hδ.1])

/-- In a copy of a taut piece with onto germs both sides carry the fundamental group. -/
private theorem bijective_map_sides (hc : γ.IsSideCopy o₀ Q.height Q.sign e)
    (hN : Canon.IsOrientableManifold 3 M) (hQ : Q.IsTaut) (hf : Q.filled = ∅)
    (hG : IsGermOnto Q.height Q.sign) :
    (IsConnected γ.rPlus ∧ ∀ x : γ.rPlus, Bijective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(γ.rPlus, Y)) x)) ∧
    IsConnected γ.rMinus ∧ ∀ x : γ.rMinus, Bijective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(γ.rMinus, Y)) x) := by
  obtain ⟨⟨hcP, hP⟩, ⟨hcM, hM⟩, -⟩ := bijective_map_parts hN hQ hf hG
  obtain ⟨hsP, hsM⟩ := isSideOfPiece hc
  exact ⟨bijective_map_of_part hc.isEmbedding hc.range_eq hc.image_boundary hsP
      (fun i p => by rw [one_mul, one_mul]; exact (hc.sign_collar_iff i p.1 p.2).1)
      (by simp [Piece.rPlus]) hcP hP,
    bijective_map_of_part hc.isEmbedding hc.range_eq hc.image_boundary hsM
      (fun i p => by
        rw [neg_one_mul, neg_one_mul, neg_nonneg, neg_nonneg]
        exact (hc.sign_collar_iff i p.1 p.2).2)
      (by simp [Piece.rMinus]) hcM hM⟩

/-- **A product between closed surfaces.**  An irreducible sutured manifold without annuli, whose
two sides carry its fundamental group and have a genus, that of `R₊` positive, has a product
structure. -/
private theorem hasProductStructure_of_closed [ConnectedSpace Y] (hirr : Manifold3.IsIrreducible Y)
    (hT : γ.tori = ∅) (hA : γ.annuli = ∅) (hcP : IsConnected γ.rPlus)
    (hπP : ∀ x : γ.rPlus, Bijective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(γ.rPlus, Y)) x)) (hcM : IsConnected γ.rMinus)
    (hπM : ∀ x : γ.rMinus, Bijective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(γ.rMinus, Y)) x)) {g g' : ℕ}
    (hg : Surface.IsOfType γ.rPlus g 0 0) (hg' : Surface.IsOfType γ.rMinus g' 0 0) (hg0 : g ≠ 0) :
    γ.HasProductStructure := by
  have : LocallyPathConnectedSpace Y := Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : ConnectedSpace γ.rPlus := isConnected_iff_connectedSpace.1 hcP
  obtain ⟨P, _, _, _, _, _, u, hu⟩ := exists_surfaceModel γ hT (R := γ.rPlus) (.inl ⟨rfl, rfl⟩)
  have : ConnectedSpace P := u.symm.surjective.connectedSpace u.symm.continuous
  have hP : (𝓡∂ 2).boundary P = ∅ := eq_empty_of_forall_notMem fun p hp => by
    have := (hu p).1 hp
    rwa [hA] at this
  obtain ⟨x⟩ := (inferInstance : Nonempty γ.rPlus)
  obtain ⟨y, hy⟩ := hcM.nonempty
  obtain ⟨v⟩ := ComparisonTheorems.RegularNeighbourhood.nonempty_homeomorph_of_bijective hg hg' (hπP x)
    (hπM ⟨y, hy⟩)
  have hgP : Surface.IsOfType P g 0 0 := hg.of_homeomorph u.symm
  let i₀ : C(P, Y) := (⟨Subtype.val, continuous_subtype_val⟩ : C(γ.rPlus, Y)).comp
    (u : C(P, γ.rPlus))
  let i₁ : C(P, Y) := (⟨Subtype.val, continuous_subtype_val⟩ : C(γ.rMinus, Y)).comp
    (u.trans v : C(P, γ.rMinus))
  have hr₀ : range i₀ = γ.rPlus := by
    show range (Subtype.val ∘ u) = _
    rw [u.surjective.range_comp, Subtype.range_coe]
  have hr₁ : range i₁ = γ.rMinus := by
    show range (Subtype.val ∘ (u.trans v)) = _
    rw [(u.trans v).surjective.range_comp, Subtype.range_coe]
  have hbd : (𝓡∂ 3).boundary Y = γ.rPlus ∪ γ.rMinus := by
    rw [γ.boundary_eq, hT, union_empty]
    refine union_eq_left.2 fun z hz => ?_
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hz
    have h : γ.collar i p ∈ γ.annuli := mem_iUnion.2 ⟨i, p, Ioo_subset_Icc_self hp, rfl⟩
    rw [hA] at h
    exact absurd h (notMem_empty _)
  obtain ⟨H, hH0, hH1⟩ := Manifold3.exists_homeomorph_prod_of_boundaryless hirr hP
    (ComparisonTheorems.RegularNeighbourhood.isEmpty_homeomorph_sphere hgP hg0)
    (ComparisonTheorems.RegularNeighbourhood.isEmpty_mulEquiv_zmod_two hgP) i₀ i₁
    (IsEmbedding.subtypeVal.comp u.isEmbedding)
    (IsEmbedding.subtypeVal.comp (u.trans v).isEmbedding)
    (hr₀ ▸ hr₁ ▸ γ.disjoint_rPlus_rMinus) (hr₀ ▸ hr₁ ▸ hbd)
    (fun p => by
      rw [funext fun w => FundamentalGroup.map_comp_apply
        (⟨Subtype.val, continuous_subtype_val⟩ : C(γ.rPlus, Y)) (u : C(P, γ.rPlus)) p w]
      exact (hπP _).comp (FundamentalGroup.map_homeomorph_bijective u p))
    (fun p => by
      rw [funext fun w => FundamentalGroup.map_comp_apply
        (⟨Subtype.val, continuous_subtype_val⟩ : C(γ.rMinus, Y)) (u.trans v : C(P, γ.rMinus)) p w]
      exact (hπM _).comp (FundamentalGroup.map_homeomorph_bijective (u.trans v) p))
  -- rescale the interval
  let a : HeightInterval ≃ₜ I :=
    { toFun := fun t => ⟨(1 - t) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩
      invFun := fun t => ⟨1 - 2 * t, by constructor <;> linarith [t.2.1, t.2.2]⟩
      left_inv := fun t => Subtype.ext (by simp only; ring)
      right_inv := fun t => Subtype.ext (by simp only; ring)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have ha : ∀ {t : HeightInterval}, a t = 1 ↔ (t : ℝ) = -1 := fun {t} => by
    rw [Subtype.ext_iff]
    show (1 - (t : ℝ)) / 2 = 1 ↔ _
    constructor <;> intro h <;> linarith
  refine ⟨hT, (u.symm.prodCongr a).trans H, fun x => ?_, ?_, by simp [hA]⟩
  · show H (u.symm x, a ⟨1, _⟩) = _
    rw [show a ⟨1, by norm_num⟩ = 0 from Subtype.ext (by show (1 - (1 : ℝ)) / 2 = 0; norm_num), hH0]
    exact congrArg Subtype.val (u.apply_symm_apply x)
  · rw [← hr₁, ← hH1]
    ext y
    constructor
    · rintro ⟨⟨x, t⟩, ht, rfl⟩
      exact ⟨u.symm x, congrArg (fun s => H (u.symm x, s)) (ha.2 ht).symm⟩
    · rintro ⟨p, rfl⟩
      refine ⟨(u p, a.symm 1), ha.1 (a.apply_symm_apply 1), ?_⟩
      show H (u.symm (u p), a (a.symm 1)) = _
      rw [u.symm_apply_apply, a.apply_symm_apply]

end Copy

/-- A map to the circle has a logarithm on a subset that is a sphere. -/
private theorem hasLiftOn_of_homeomorph_sphere {X : Type*} [TopologicalSpace X] {S : Set X}
    [LocallyPathConnectedSpace S] (f : S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {β : X → Circle} (hβ : ContinuousOn β S) : HasLiftOn β S := by
  classical
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : SimplyConnectedSpace S := f.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨L, hL, hLβ⟩ := Canon.exists_circleExp_lift hβ.domRestrict (Classical.arbitrary S)
  let θ : X → ℝ := fun x => if h : x ∈ S then 2 * Real.pi * L ⟨x, h⟩ else 0
  have hθ : ∀ x : S, 2 * Real.pi * L x = θ x := fun x => by simp [θ]
  exact ⟨θ, continuousOn_iff_continuous_domRestrict.2 ((continuous_const.mul hL).congr hθ),
    fun x hx => (congrArg Circle.exp (hθ ⟨x, hx⟩)).symm.trans (hLβ ⟨x, hx⟩)⟩

/-- **A product.**  A taut piece with onto germs and nothing to fill, with or without sutures, is
a copy of a product if its upper part carries a class. -/
theorem exists_productCopy (o₀ : Manifold.Orientation (𝓡 3) M) (hQ : Q.IsTaut) (hf : Q.filled = ∅)
    (hG : IsGermOnto Q.height Q.sign)
    (hl : ∃ β : M → Circle, ContinuousOn β Q.rPlus ∧ ¬ HasLiftOn β Q.rPlus) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanHalfSpace 3) Y)
      (_ : IsManifold (𝓡∂ 3) ∞ Y) (_ : CompactSpace Y) (_ : T2Space Y)
      (o : Manifold.Orientation (𝓡∂ 3) Y) (γ : SuturedManifold o) (e : Y → M),
      γ.IsSideCopy o₀ Q.height Q.sign e ∧ γ.HasProductStructure := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hN : Canon.IsOrientableManifold 3 M :=
    Canon.isOrientableManifold_of_manifoldOrientation o₀.toOther
  obtain ⟨Y, _, _, _, _, _, o, γ, e, hc⟩ :=
    exists_sideCopy o₀ Q.isCompactSide Q.contMDiff_sign Q.transverse
  refine ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, o, γ, e, hc,
    ?_⟩
  let E : Y ≃ₜ Q.side := hc.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hc.range_eq)
  have : ConnectedSpace Q.side := isConnected_iff_connectedSpace.1 Q.isConnected
  have : ConnectedSpace Y := E.symm.surjective.connectedSpace E.symm.continuous
  have hirr : Manifold3.IsIrreducible Y :=
    Manifold3.forall_bicollar_exists_ball_of_homeomorph E.symm
      (NormalSurfaces.Haken.Hierarchy.isIrreducible_side o₀.toOther Q.isCompactSide
        hQ.spheresBoundBalls)
  obtain ⟨⟨hcP, hπP⟩, hcM, hπM⟩ := bijective_map_sides hc hN hQ hf hG
  obtain ⟨⟨hP, -⟩, ⟨hM, -⟩, hcl⟩ := bijective_map_parts hN hQ hf hG
  rcases Q.sutures.eq_empty_or_nonempty with hs | ⟨x, hx⟩
  · have hA : γ.annuli = ∅ := eq_empty_of_forall_notMem fun y hy => by
      obtain ⟨i, -⟩ := mem_iUnion.1 hy
      have h0 := hc.sign_collar_iff i 1 0
      have h1 : e (γ.collar i (1, 0)) ∈ Q.sutures :=
        ⟨hc.image_boundary.subset (mem_image_of_mem e (γ.collar_subset i (mem_range_self _))),
          le_antisymm (h0.2.2 le_rfl) (h0.1.2 le_rfl)⟩
      rw [hs] at h1
      exact h1
    obtain ⟨x, hx⟩ := hP.nonempty
    obtain ⟨y, hy⟩ := hM.nonempty
    obtain ⟨g, hg⟩ := exists_isOfType_edge Q.isCompactSide o₀ hx.1
    obtain ⟨g', hg'⟩ := exists_isOfType_edge Q.isCompactSide o₀ hy.1
    change Surface.IsOfType ↥(connectedComponentIn Q.edge x) g 0 0 at hg
    change Surface.IsOfType ↥(connectedComponentIn Q.edge y) g' 0 0 at hg'
    rw [(hcl hs).1 x hx] at hg
    rw [(hcl hs).2 y hy] at hg'
    obtain ⟨φ⟩ := hc.nonempty_partHomeomorph (.inl ⟨rfl, rfl⟩)
    obtain ⟨ψ⟩ := hc.nonempty_partHomeomorph (.inr ⟨rfl, rfl⟩)
    refine hasProductStructure_of_closed hirr hc.tori_eq hA hcP hπP hcM hπM
      (hg.of_homeomorph (φ.trans (Homeomorph.setCongr (by simp [Piece.rPlus]))).symm)
      (hg'.of_homeomorph (ψ.trans (Homeomorph.setCongr (by simp [Piece.rMinus]))).symm) ?_
    rintro rfl
    obtain ⟨f⟩ := hg.nonempty_homeomorph_sphere
    obtain ⟨β, hβ, hβl⟩ := hl
    have := Q.isTopologicalManifoldWithBoundary_rPlus.1.locallyPathConnectedSpace
    exact hβl (hasLiftOn_of_homeomorph_sphere f hβ)
  · -- with sutures the edge is connected
    have hPM : Q.edge = Q.rPlus ∪ Q.rMinus := by
      ext y
      refine ⟨fun hy => (le_total 0 (Q.sign y)).imp (fun h => ⟨hy, h⟩) fun h => ⟨hy, h⟩, ?_⟩
      rintro (hy | hy)
      exacts [hy.1, hy.1]
    have hedge : IsPreconnected Q.edge := hPM ▸ hP.isConnected.isPreconnected.union x
      ⟨hx.1, hx.2.ge⟩ ⟨hx.1, hx.2.le⟩ hM.isConnected.isPreconnected
    refine (isProduct_of_bijective_map γ (hc.isBalanced (fun y hy => ⟨x, ?_, hx.1⟩)
      (fun y hy => ⟨x, ?_, hx.2⟩) hQ.balanced) hirr hcP hcM hπP hπM).hasProductStructure
    · exact Q.isConnected.isPreconnected.subset_connectedComponentIn hy subset_rfl hx.1.ge
    · exact hedge.subset_connectedComponentIn hy subset_rfl hx.1

end FurtherTheorems.ZeroSurgery

end
