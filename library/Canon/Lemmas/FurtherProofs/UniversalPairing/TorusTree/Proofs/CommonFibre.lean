/-
The fibres on the two sides of a torus of a least decomposition.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Fibres
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Pieces
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.VertexFibre

/-!
# Common fibres

A three-manifold with any boundary is cut along the tori of a decomposition.  If a curve on a torus
is a fibre of the pieces on both sides, then the decomposition without this torus is one, too.  So
in a least decomposition an element that fixes two neighbouring vertices has no power in common with
the fibres of both, unless it is the identity.

## Main results

* `UniversalPairing.eq_one_of_sides`: the curves on a torus.
* `UniversalPairing.eq_one_of_isVertexFibre`: the elements that fix an edge.
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut)
open FundamentalGroup (fundamentalGroupMulEquivOfPath mapOfEq)
open Manifold3 (IsTorusDecomposition SeifertFibration)
open NormalSurfaces NormalSurfaces.TorusUniqueness NormalSurfaces.SeifertClass
open NormalSurfaces.TorusFamily (IsOrbitClass)
open LowDimensionalTopology.Chambers

namespace UniversalPairing

variable {M : Type} [TopologicalSpace M] [T2Space M] {C : TwoSidedCut M} {F : FibrationChoice M}
  {x₀ : M}

/-- A fibre at a vertex is the image of an orbit class at each name of the vertex. -/
theorem exists_isOrbitClass_of_isVertexFibre {x : M} (hx : x ∈ cutSet C.collar)
    [hl : LocallyPathConnectedSpace ↥(piece C x)] {γ : Path x₀ x} {t : FundamentalGroup M x₀}
    (ht : IsVertexFibre C F (Piece.of (cutSet_subset_compl C hx) (qmk γ)) t) :
    ∃ (hS : Nonempty (SeifertFibration ↥(piece C x)))
      (u : FundamentalGroup ↥(piece C x) (pieceBase hx)),
      IsOrbitClass (F _ hS) u ∧ pieceHom hx γ u = t := by
  obtain ⟨x', hx', γ', hS, u, hv, hu, rfl⟩ := ht
  obtain ⟨e, η, hη, hh⟩ := exists_link hx' hx hv.symm
  have key : ∀ {P : Set M}, piece C x' = P → LocallyPathConnectedSpace ↥P → ∀ hxP : x ∈ P,
      ∃ (hS : Nonempty (SeifertFibration ↥P)) (u' : FundamentalGroup ↥P ⟨x, hxP⟩),
        IsOrbitClass (F P hS) u' ∧ FundamentalGroup.map (subVal P) ⟨x, hxP⟩ u' =
          fundamentalGroupMulEquivOfPath η
            (FundamentalGroup.map (subVal _) (pieceBase hx') u) := by
    rintro P rfl _ hxP
    let η' : Path (pieceBase hx') (⟨x, hxP⟩ : ↥(piece C x')) :=
      ⟨⟨fun t => ⟨η t, hη t⟩, η.continuous.subtype_mk _⟩, Subtype.ext η.source,
        Subtype.ext η.target⟩
    exact ⟨hS, fundamentalGroupMulEquivOfPath η' u, hu.mulEquivOfPath η',
      (map_mulEquivOfPath_eq (subVal _) (l := η') rfl).symm⟩
  obtain ⟨hS', u', hu', h1⟩ := key e hl (mem_connectedComponentIn hx)
  refine ⟨hS', u', hu', ?_⟩
  show (fundamentalGroupMulEquivOfPath γ).symm
      (FundamentalGroup.map (subVal _) (pieceBase hx) u') =
    (fundamentalGroupMulEquivOfPath γ').symm (FundamentalGroup.map (subVal _) (pieceBase hx') u)
  rw [MulEquiv.symm_apply_eq, FundamentalGroup.fundamentalGroupMulEquivOfPath_congr hh,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
  exact h1.trans (congrArg _ (MulEquiv.apply_symm_apply _ _).symm)

variable [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M]
  (hM : Manifold.IsOrientableB (𝓡∂ 3) M) {𝒯 : Set (Set M)} (h : IsTorusDecomposition (𝓡∂ 3) 𝒯)
  (hleast : ∀ 𝒮 ⊂ 𝒯, ¬ IsTorusDecomposition (𝓡∂ 3) 𝒮) (hC : C.surface = ⋃₀ 𝒯)
  (hP : ∀ {x : M}, x ∈ cutSet C.collar → IsTorusPiece C x)
  (hX : ∀ {x : M}, x ∈ cutSet C.collar → Nonempty (SeifertFibration ↥(piece C x)) →
    IsToralPiece ↥(piece C x))
include hM h hleast hC hP hX

omit [ConnectedSpace M] in
/-- **The curves on a torus of a least decomposition.**  Only the trivial class has powers in common
with the fibres on both sides of the torus. -/
theorem eq_one_of_sides {y : C.surface} {a : FundamentalGroup C.surface y}
    (hside : ∀ (s : ℝ) (hs : s = 1 ∨ s = -1),
      ∃ (hS : Nonempty (SeifertFibration ↥(piece C (C.collar (y, s)))))
        (u : FundamentalGroup ↥(piece C (C.collar (y, s)))
          (pieceBase (mem_cutSet_end C.isOpenEmbedding y hs))) (k j : ℤ),
        IsOrbitClass (F _ hS) u ∧ k ≠ 0 ∧ j ≠ 0 ∧
          FundamentalGroup.map (subVal _) _ u ^ k = FundamentalGroup.map (pushMap C s) y a ^ j) :
    a = 1 := by
  by_contra ha
  obtain ⟨S, c, hcpt, hc, h0⟩ := C
  subst hC
  obtain ⟨y, T, hT, hyT⟩ := y
  obtain ⟨e⟩ := TorusFamily.nonempty_homeomorph (TorusFamily.isIncompressibleTorus_of_mem h hT)
  let i : C(T, ↥(⋃₀ 𝒯)) := ⟨inclusion (subset_sUnion_of_mem hT), continuous_inclusion _⟩
  obtain ⟨a', rfl⟩ := (Canon.bijective_map_inclusion_of_connectedComponentIn_subset
    (subset_sUnion_of_mem hT) hyT
    (TorusFamily.connectedComponentIn_sUnion_tori h hT hyT).subset).2 a
  obtain ⟨c₀, hc₀, d, hinj, hd0, hcd⟩ := exists_primitive_curve e.symm ⟨y, hyT⟩
    (a := a') fun h1 => ha (by rw [h1, map_one])
  let γ : C(Circle, ↥(⋃₀ 𝒯)) := i.comp c₀
  have hγ : γ 1 = ⟨y, T, hT, hyT⟩ := by rw [ContinuousMap.comp_apply, hc₀]; rfl
  have hγinj : Injective γ := (inclusion_injective (subset_sUnion_of_mem hT)).comp hinj
  refine hleast _ (sdiff_singleton_ssubset.2 hT) (isTorusDecomposition_sdiff_of_hasSlope hM h hT
    hc h0 γ (fun z => (c₀ z).2) fun s hs => ?_)
  rw [hγ]
  obtain ⟨hS, -⟩ := hside s hs
  refine ⟨F _ hS, fun s' hs' hm => ?_⟩
  have key : ∀ {P : Set M} (hS : Nonempty (SeifertFibration ↥P)),
      P = connectedComponentIn (cutSet c) (c (⟨y, T, hT, hyT⟩, s')) →
        ∀ f : Circle → ↥P, (∀ z, (f z : M) = c (γ z, s')) → HasSlope (F P hS) f := by
    rintro P hS rfl f hf
    obtain ⟨_, u, k, j, hu, hk, hj, hrel⟩ := hside s' hs'
    have hm := mem_cutSet_end hc ⟨y, T, hT, hyT⟩ hs'
    have hX' := hX hm hS
    have : T2Space ↥(connectedComponentIn (cutSet c) (c (⟨y, T, hT, hyT⟩, s'))) := inferInstance
    let f' : C(Circle, ↥(connectedComponentIn (cutSet c) (c (⟨y, T, hT, hyT⟩, s')))) :=
      ⟨f, IsEmbedding.subtypeVal.continuous_iff.2 (by
        rw [show Subtype.val ∘ f = fun z => c (γ z, s') from funext hf]
        exact hc.continuous.comp (γ.continuous.prodMk continuous_const))⟩
    have hfinj : Injective f' := fun z w hzw =>
      hγinj (congrArg Prod.fst (hc.injective ((hf z).symm.trans
        ((congrArg Subtype.val hzw).trans (hf w)))))
    refine hasSlope_of_isFibreLike hX' (F _ hS) f' hfinj (fun z => ?_) ?_
    · exact (hP hm).boundary_eq.superset (.inl ⟨(γ z, s'), hs', (hf z).symm⟩)
    have hf1 : f' 1 = pieceBase (C := ⟨_, c, hcpt, hc, h0⟩) hm :=
      Subtype.ext ((hf 1).trans (by rw [hγ]))
    refine isFibreLike_of_zpow_eq_orbitClass hX' hu ((Path.refl _).cast hf1 rfl)
      (m := d * j) (k := k) (mul_ne_zero hd0 hj) hk ?_
    rw [map_zpow]
    refine (congrArg (fun g => g ^ (d * j)) (mulEquivOfPath_refl_cast_curveClass f' hf1)).trans
      ((hP hm).isPi1Injective _ ?_)
    rw [map_zpow, map_zpow, zpow_mul]
    refine Eq.trans ?_ hrel.symm
    rw [← mapOfEq_rfl (subVal _), mapOfEq_mapOfEq (subVal _) f' hf1 rfl]
    refine congrArg (fun g => g ^ j) ?_
    have hg : mapOfEq ((subVal _).comp f') ((congrArg (subVal _) hf1).trans rfl)
        (Circle.positiveGenerator 1) = mapOfEq (pushMap ⟨_, c, hcpt, hc, h0⟩ s') rfl
          (mapOfEq i rfl (mapOfEq c₀ hc₀ (Circle.positiveGenerator 1))) := by
      rw [mapOfEq_mapOfEq i c₀ hc₀ rfl, mapOfEq_mapOfEq _ _ _ rfl]
      exact mapOfEq_congr (ContinuousMap.ext hf) _ _ _
    rw [hg, mapOfEq_rfl, mapOfEq_rfl]
    exact (map_zpow _ _ _).symm.trans (congrArg _ ((map_zpow _ _ _).symm.trans (congrArg _ hcd)))
  exact key hS (connectedComponentIn_eq hm)

/-- **The fibres at the ends of an edge** have no power in common with an element that fixes the
edge, unless this is the identity. -/
theorem eq_one_of_isVertexFibre {v w : Piece x₀ C.surfaceᶜ} (hvw : (C.graph x₀).Adj v w)
    {g t t' : FundamentalGroup M x₀} (hgv : g • v = v) (hgw : g • w = w)
    (ht : IsVertexFibre C F v t) (ht' : IsVertexFibre C F w t') (e : PowerClass.mk t = .mk g)
    (e' : PowerClass.mk t' = .mk g) : g = 1 := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc := fun x : M => Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) x
  obtain ⟨d, hd⟩ : ∃ d, C.minus d = v ∧ C.plus d = w ∨ C.minus d = w ∧ C.plus d = v := by
    rcases (C.graph_adj_iff hloc).1 hvw with ⟨d, hd⟩ | ⟨d, hd⟩
    exacts [⟨d, .inl hd⟩, ⟨d, .inr hd⟩]
  have hgd : g • d = d := by
    refine C.ends_injective hloc ?_ ?_ <;>
      rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [C.minus_smul, C.plus_smul, h1, h2, hgv, hgw]
  have hends : ∀ (s : ℝ) (hs : s ≠ 0), s = 1 ∨ s = -1 → ∃ τ : FundamentalGroup M x₀,
      IsVertexFibre C F (C.side hs d) τ ∧ PowerClass.mk τ = .mk g := fun s hs h1 => by
    rcases h1 with rfl | rfl <;> rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [⟨t', (congrArg (IsVertexFibre C F · t') h2).mpr ht', e'⟩,
      ⟨t, (congrArg (IsVertexFibre C F · t) h2).mpr ht, e⟩,
      ⟨t, (congrArg (IsVertexFibre C F · t) h1).mpr ht, e⟩,
      ⟨t', (congrArg (IsVertexFibre C F · t') h1).mpr ht', e'⟩]
  obtain ⟨y, hy, p, rfl⟩ := d.exists_of
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨a, rfl⟩ := (Piece.smul_mk_eq_iff g hy q).1 hgd
  rw [eq_one_of_sides hM h hleast hC hP hX (F := F) (y := ⟨y, hy⟩) (a := a) fun s h1 => ?_,
    map_one]
  have hs : s ≠ 0 := by rcases h1 with rfl | rfl <;> norm_num
  obtain ⟨τ, hτ, hτg⟩ := hends s hs h1
  let o : Path y (C.collar (⟨y, hy⟩, s)) :=
    (C.fibrePath ⟨y, hy⟩ 0 s).cast (C.collar_zero ⟨y, hy⟩).symm rfl
  rw [C.side_of, C.out_eq, ← Path.Homotopic.Quotient.mk_trans] at hτ
  have hz := mem_cutSet_end C.isOpenEmbedding ⟨y, hy⟩ h1
  have := (hP hz).isOrientableManifold.1.locallyPathConnectedSpace
  obtain ⟨hS, u, hu, rfl⟩ := exists_isOrbitClass_of_isVertexFibre hz (γ := q.trans o) hτ
  obtain ⟨k, j, hk, hj, hkj⟩ := PowerClass.mk_eq_mk.1 hτg
  refine ⟨hS, u, k, j, hu, hk, hj, ?_⟩
  have h2 := congrArg (fundamentalGroupMulEquivOfPath (q.trans o)) hkj
  rw [map_zpow, map_zpow] at h2
  refine ((congrArg (· ^ k) (MulEquiv.apply_symm_apply _ _)).symm.trans h2).trans
    (congrArg (· ^ j) ?_)
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
  exact (congrArg _ (MulEquiv.apply_symm_apply _ _)).trans (map_pushMap ⟨y, hy⟩ s a)

end UniversalPairing
