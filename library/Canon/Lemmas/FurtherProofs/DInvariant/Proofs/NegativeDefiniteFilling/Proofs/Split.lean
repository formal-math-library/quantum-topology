import Canon.Lemmas.Bordism.Colouring
import Canon.Lemmas.Bordism.GluingRebracket
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.GluingDomains
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CGP.SphereFrame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.RationalSphereOfCohomology
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.BordismSquare
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Closed.Filling
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Domain.BallPiece
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Domain.CollarFrame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Domain.Definite
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Domain.Seam
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Proofs.Handles.Cut

/-!
# Splitting a filling by the indices of its handles

A connected negative definite filling of a rational homology sphere, without rational classes of
degree one, less a ball is a bordism from the three-sphere.  It is cut along a rational homology
sphere into a negative definite bordism of one- and two-handles carrying all its rational classes
of degree two and one of two- and three-handles carrying none, and a `Spin^c` structure restricts
to both pieces.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.exists_split_handles`: the two pieces with their
  structures and squares. -/

open Set Function Metric Topology Module AlgebraicTopology
  FurtherProofs.DInvariant.AlgebraicTopology

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

/-- The rational classes of a space, relative to nothing. -/
@[reducible]
private def H (U : Type) [TopologicalSpace U] (k : ℕ) := relativeCohomology ℚ U ℚ (∅ : Set U) k

/-- Pull-back of absolute classes. -/
@[reducible]
private def res {U V : Type} [TopologicalSpace U] [TopologicalSpace V] (f : C(U, V)) (k : ℕ) :
    H V k →ₗ[ℚ] H U k :=
  relativeCohomology.map ℚ ℚ k f (mapsTo_empty _ _)

/-- Without absolute classes there are none relative to the empty set. -/
private theorem subsingleton_H {U : Type} [TopologicalSpace U] {k : ℕ}
    (h : Subsingleton (singularCohomologyB ℚ U ℚ k)) : Subsingleton (H U k) :=
  (relativeCohomology.forget_empty_bijective ℚ ℚ rfl k).1.subsingleton

/-- Without classes relative to the empty set there are no absolute ones. -/
private theorem subsingleton_of_H {U : Type} [TopologicalSpace U] {k : ℕ}
    (h : Subsingleton (H U k)) : Subsingleton (singularCohomologyB ℚ U ℚ k) :=
  (relativeCohomology.forget_empty_bijective ℚ ℚ (rfl : (∅ : Set U) = ∅) k).2.subsingleton

/-- Pull-backs relative to the empty set are the absolute ones. -/
private theorem bijective_res_iff {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    (f : C(U, V)) (k : ℕ) :
    Bijective (res f k) ↔ Bijective (singularCohomologyB.map ℚ ℚ k f) := by
  rw [← Bijective.of_comp_iff' (relativeCohomology.forget_empty_bijective ℚ ℚ
      (rfl : (∅ : Set U) = ∅) k),
    ← Bijective.of_comp_iff (singularCohomologyB.map ℚ ℚ k f)
      (relativeCohomology.forget_empty_bijective ℚ ℚ (rfl : (∅ : Set V) = ∅) k)]
  refine Eq.to_iff (congrArg Bijective (funext fun c => ?_))
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

variable {S N₀ M : BordismB.ClosedOrientedManifold 3}
  {B : BordismB (BordismB.ClosedOrientedManifold.empty 3) S} {V : BordismB S M}
  {W : BordismB (BordismB.ClosedOrientedManifold.empty 3) M} {W₁ : BordismB S N₀}
  {W₂ : BordismB N₀ M} {j₁ : B.carrier → W.carrier} {j : V.carrier → W.carrier}
  {k₁ : W₁.carrier → V.carrier} {k₂ : W₂.carrier → V.carrier}

/-- **The seam and the upper piece**: if the lower piece keeps the classes of degree two and has
none of degree one, the seam has none of degree one and the upper piece none of degree two. -/
private theorem subsingleton_seam_and_piece (hW : BordismB.IsGluing B V W j₁ j)
    (hV : BordismB.IsGluing W₁ W₂ V k₁ k₂) [ContractibleSpace B.carrier]
    (hS : Manifold3.IsRationalHomologySphere (𝓡 3) S.carrier)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    [Subsingleton (singularCohomologyB ℚ W₁.carrier ℚ 1)]
    (hk : Bijective (singularCohomologyB.map ℚ ℚ 2
      (⟨k₁, hV.continuous_left⟩ : C(_, V.carrier)))) :
    Subsingleton (singularCohomologyB ℚ N₀.carrier ℚ 1) ∧
      Subsingleton (singularCohomologyB ℚ W₂.carrier ℚ 2) := by
  have := hS.subsingleton_singularCohomologyB_one
  have := hS.subsingleton_singularCohomologyB_two S.orientation
  have : ConnectedSpace S.carrier := hS.2.2.2.2.1
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) S.carrier
  have : PathConnectedSpace S.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨Z, i₁, i₂, l, hZ, hX, hl⟩ := hW.exists_rebracket hV
  have : Subsingleton (H Z.carrier 1) := subsingleton_H (subsingleton_of_contractible hZ)
  have : Subsingleton (H M.carrier 1) := subsingleton_H hM.subsingleton_singularCohomologyB_one
  have hres : Bijective (res (⟨l, hX.continuous_left⟩ : C(_, W.carrier)) 2) := by
    refine (bijective_res_iff _ 2).2 ?_
    refine (Bijective.of_comp_iff' (bijective_map_right_of_contractible hZ) _).1 ?_
    rw [← LinearMap.coe_comp, ← singularCohomologyB.map_comp,
      show (⟨l, hX.continuous_left⟩ : C(_, W.carrier)).comp ⟨i₂, hZ.continuous_right⟩ =
          (⟨j, hW.continuous_right⟩ : C(_, W.carrier)).comp ⟨k₁, hV.continuous_left⟩ from
        ContinuousMap.ext hl, singularCohomologyB.map_comp, LinearMap.coe_comp]
    exact hk.comp (bijective_map_right_of_contractible hW)
  exact ⟨subsingleton_of_H (subsingleton_seam hX hres),
    subsingleton_of_H (subsingleton_piece hX hres)⟩

/-- A connected manifold less a ball, with the collar of the boundary. -/
private theorem exists_ball_cut [ConnectedSpace W.carrier] (hM : Nonempty M.carrier)
    (P : Finset W.carrier) :
    ∃ (B : BordismB (BordismB.ClosedOrientedManifold.empty 3)
        (BordismB.ClosedOrientedManifold.sphere 3))
      (V : BordismB (BordismB.ClosedOrientedManifold.sphere 3) M)
      (i : EuclideanSpace ℝ (Fin 4) → W.carrier)
      (j₁ : B.carrier → W.carrier) (j : V.carrier → W.carrier),
      BordismB.IsGluing B V W j₁ j ∧ BordismB.IsDomain W.orientation V j ∧ W.IsBall i ∧
        ContractibleSpace B.carrier ∧ ConnectedSpace V.carrier ∧
        (∀ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          j (V.inEnd z) = i (z : EuclideanSpace ℝ (Fin 4))) ∧
        ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, i v ∉ P := by
  obtain ⟨y⟩ := hM
  obtain ⟨x, hx⟩ : ∃ x : W.carrier, (𝓡∂ 4).IsInteriorPoint x := by
    have : Nonempty W.carrier := ⟨W.outEnd y⟩
    let t : EuclideanHalfSpace 1 := Manifold.halfLineMk 1
    refine ⟨W.outCollar (t, y),
      ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_⟩
    have hb' : W.outCollar (t, y) ∈ (𝓡∂ 4).boundary W.carrier := hb
    rw [W.boundary_eq] at hb'
    rcases hb' with ⟨p, -, -⟩ | ⟨p, hp, hpt⟩
    · exact isEmptyElim p.2
    · rw [W.injective_outCollar hpt] at hp
      exact zero_ne_one (hp.symm.trans (Manifold.halfLineCoord_mk_of_nonneg zero_le_one))
  obtain ⟨i, hi, hiP⟩ := W.exists_isBall_sphere_avoid hx P
  obtain ⟨B, V, j₁, j, hG, hdom, hr₁, hr, hin, hout⟩ :=
    BordismB.exists_isGluing_ball (by norm_num) hi
  refine ⟨B, V, i, j₁, j, hG, hdom, hi, ?_, BordismB.IsPuncture.connectedSpace (i := i) (W := W)
    (by norm_num) ⟨hi, j, hdom, hr, hin, hout⟩, hin, hiP⟩
  have hj₁ : IsClosedEmbedding j₁ := hG.continuous_left.isClosedEmbedding hG.injective_left
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  exact (hj₁.isEmbedding.toHomeomorph.trans ((Homeomorph.setCongr (show range j₁ =
    range (i ∘ (Subtype.val : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 → _)) by
      rw [hr₁, range_comp, Subtype.range_coe])).trans
    (hi.isOpenEmbedding.isEmbedding.comp
      Topology.IsEmbedding.subtypeVal).toHomeomorph.symm)).contractibleSpace

/-- **The split.**  A connected negative definite filling without rational classes of degree one
is, less a ball, a bordism of one- and two-handles with all the classes of degree two followed by
one of two- and three-handles with none. -/
theorem exists_split_handles {M : BordismB.ClosedOrientedManifold 3}
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    {oX : Manifold.Orientation (𝓡∂ 4) X} {j : M.carrier → X}
    (hj : M.orientation.IsBoundary j oX) (hX : IsNegativeDefinite oX)
    (hH₁ : Subsingleton (singularCohomologyB ℚ X ℚ 1))
    {s : SpinCStructure oX} {t : Manifold.VectorFieldClass (𝓡 3) M.carrier}
    (hs : RestrictsTo M.orientation j s t) {q : ℚ} (hq : IsChernSquare oX s q) :
    ∃ (S N₀ : BordismB.ClosedOrientedManifold 3) (W₁ : BordismB S N₀) (W₂ : BordismB N₀ M)
      (s₁ : SpinCStructure W₁.orientation) (s₂ : SpinCStructure W₂.orientation)
      (tS : Manifold.VectorFieldClass (𝓡 3) S.carrier)
      (t₀ : Manifold.VectorFieldClass (𝓡 3) N₀.carrier) (q₁ : ℚ),
      Nonempty (S.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      Manifold3.IsRationalHomologySphere (𝓡 3) S.carrier ∧
      Manifold3.IsRationalHomologySphere (𝓡 3) N₀.carrier ∧
      IsNegativeDefinite W₁.orientation ∧ HasHandlesIn W₁ {1, 2} ∧ HasHandlesIn W₂ {2, 3} ∧
      Module.finrank ℤ (singularCohomologyB ℤ W₂.carrier ℤ 2) = 0 ∧
      RestrictsTo S.orientation (fun x => W₁.inCollar (0, x)) s₁ tS ∧
      RestrictsTo N₀.orientation (fun x => W₁.outCollar (0, x)) s₁ t₀ ∧
      RestrictsTo N₀.orientation (fun x => W₂.inCollar (0, x)) s₂ t₀ ∧
      RestrictsTo M.orientation (fun x => W₂.outCollar (0, x)) s₂ t ∧
      IsChernSquare W₁.orientation s₁ q₁ ∧ IsChernSquare W₂.orientation s₂ 0 ∧
      q + Module.finrank ℤ (singularCohomologyB ℤ X ℤ 2) ≤
        q₁ + Module.finrank ℤ (singularCohomologyB ℤ W₁.carrier ℤ 2) := by
  classical
  obtain ⟨hjp, P, rfl, v, hv, hn, rfl⟩ := hs
  obtain ⟨P', c, c', hP', hc, hc', hcup⟩ := hq
  replace hc : P.IsChernClass c := (AlmostComplexPair.isChernClass_iff_of_spinC_eq hP' c).1 hc
  -- the filling as a bordism, less a ball
  obtain ⟨col, hcol, hcoli, hcol0, hrev⟩ := hj.exists_collar_reverses hjp.1
  let W : BordismB (BordismB.ClosedOrientedManifold.empty 3) M :=
    Manifold.bordismOfCollar hcol hcoli hcol0 hj.2.2.1 hrev
  have hMc : ConnectedSpace M.carrier := hM.2.2.2.2.1
  have : ConnectedSpace W.carrier := ‹ConnectedSpace X›
  obtain ⟨B, V, i, j₁, jV, hW, hdV, hi, _, _, hin, hiP⟩ :=
    exists_ball_cut (W := W) inferInstance P.punctures
  have hS : Manifold3.IsRationalHomologySphere (𝓡 3)
      (BordismB.ClosedOrientedManifold.sphere 3).carrier := isRationalHomologySphere_sphere_reverse
  have : ConnectedSpace (BordismB.ClosedOrientedManifold.sphere 3).carrier := hS.2.2.2.2.1
  have := hS.subsingleton_singularCohomologyB_one
  have hS₂ := hS.subsingleton_singularCohomologyB_two
    (BordismB.ClosedOrientedManifold.sphere 3).orientation
  have : Subsingleton (singularCohomologyB ℚ W.carrier ℚ 1) := hH₁
  have hV₁ := subsingleton_right_of_seam hW
  -- the cut
  obtain ⟨N₀, W₁, W₂, k₁, k₂, hV, hN₀c, hhand₁, hhand₂, hav, _, hk⟩ :=
    exists_handle_cut V hS₂ hV₁ (P := jV ⁻¹' (P.punctures : Set X))
      (P.punctures.finite_toSet.preimage hdV.1.injOn)
  obtain ⟨hN₀₁, hW₂₂⟩ := subsingleton_seam_and_piece hW hV hS hM hk
  have hN₀ : Manifold3.IsRationalHomologySphere (𝓡 3) N₀.carrier :=
    Manifold3.isRationalHomologySphere_of_subsingleton_singularCohomologyB_one
  have hfin : ∀ (U : Type) [TopologicalSpace U] [T2Space U] [CompactSpace U]
      [ChartedSpace (EuclideanHalfSpace 4) U],
      finrank ℤ (singularCohomologyB ℤ U ℤ 2) = finrank ℚ (singularCohomologyB ℚ U ℚ 2) :=
    fun U _ _ _ _ => finrank_singularCohomologyB_int_of_compactSpace (𝓡∂ 4) U 1
  have hW₂0 : finrank ℤ (singularCohomologyB ℤ W₂.carrier ℤ 2) = 0 := by
    rw [hfin]
    exact finrank_zero_of_subsingleton
  -- definiteness
  let fV : C(V.carrier, W.carrier) := ⟨jV, hW.continuous_right⟩
  let f₁ : C(W₁.carrier, V.carrier) := ⟨k₁, hV.continuous_left⟩
  have hbW : IsRelativeRestrictionBijective ℚ W.carrier ℚ ((𝓡∂ 4).boundary W.carrier) 2 :=
    isRelativeRestrictionBijective_boundary hM hj
  have hbV := isRelativeRestrictionBijective_bordism V hS hM
  have hb₁ := isRelativeRestrictionBijective_bordism W₁ hS hN₀
  have hB₂ : Subsingleton (H B.carrier 2) :=
    subsingleton_H (subsingleton_singularCohomology_of_contractibleSpace ℚ B.carrier ℚ two_ne_zero)
  have hM₂ : Subsingleton (H M.carrier 2) :=
    subsingleton_H (hM.subsingleton_singularCohomologyB_two M.orientation)
  have hS₂' : Subsingleton (H (BordismB.ClosedOrientedManifold.sphere 3).carrier 2) :=
    subsingleton_H hS₂
  have hW₂' : Subsingleton (H W₂.carrier 2) := subsingleton_H hW₂₂
  have hdP : Disjoint (range j₁) (range W.outEnd) := by
    refine disjoint_right.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨b, hb⟩
    rw [← DFunLike.congr_fun hW.comp_outEnd_eq x] at hb
    obtain ⟨y, -, hy⟩ := (hW.eq_iff _ _).1 hb
    exact disjoint_left.1 V.disjoint_range ⟨_, hy.symm⟩ ⟨_, rfl⟩
  have hdS : Disjoint (range V.inEnd) (range k₂) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨w, hw⟩
    rw [← DFunLike.congr_fun hV.comp_inEnd_eq x] at hw
    obtain ⟨y, hy, -⟩ := (hV.eq_iff _ _).1 hw.symm
    exact disjoint_left.1 W₁.disjoint_range ⟨_, rfl⟩ ⟨_, hy.symm⟩
  have hrV : Bijective (res fV 2) :=
    (bijective_res_iff _ 2).2 (bijective_map_right_of_contractible hW)
  have hr₁ : Bijective (res f₁ 2) := (bijective_res_iff _ 2).2 hk
  have hVn : IsNegativeDefinite V.orientation :=
    isNegativeDefinite_right hW hdP hrV.2 hbW hbV hX
  have hW₁n : IsNegativeDefinite W₁.orientation :=
    isNegativeDefinite_left hV hdS hr₁.2 hbV hb₁ hVn
  -- the structures
  have hd₁ := hV.isDomain_left
  have hd₂ := hV.isDomain_right
  have hpres : ∀ {M' N' : BordismB.ClosedOrientedManifold 3} {U : BordismB M' N'}
      {k : U.carrier → V.carrier}, BordismB.IsDomain V.orientation U k →
      U.orientation.Preserves oX (jV ∘ k) := fun {M' N' U k} hk' =>
    Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun w =>
      Manifold.Orientation.PreservesAt.comp
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hdV.2.2.2 (k w))
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hk'.2.2.2 w)
        (hdV.2.1.mdifferentiableAt (by simp)) (hk'.2.1.mdifferentiableAt (by simp))
  have hS₁P : ∀ z : (BordismB.ClosedOrientedManifold.sphere 3).carrier,
      (jV ∘ k₁) (W₁.inEnd z) ∉ P.punctures := fun z h => by
    have e : k₁ (W₁.inEnd z) = V.inEnd z := DFunLike.congr_fun hV.comp_inEnd_eq z
    rw [comp_apply, e, hin z] at h
    exact hiP _ z.2 h
  have hN₀P : ∀ y, (jV ∘ k₁) (W₁.outEnd y) ∉ P.punctures := fun y h => hav y h
  have hseam : ∀ y, k₂ (W₂.inEnd y) = k₁ (W₁.outEnd y) := fun y =>
    (DFunLike.congr_fun hV.comp_outEnd_eq_comp_inEnd y).symm
  have hend : ∀ x, (jV ∘ k₂) (W₂.outEnd x) = j x := fun x => by
    have e : k₂ (W₂.outEnd x) = V.outEnd x := DFunLike.congr_fun hV.comp_outEnd_eq x
    have e' : jV (V.outEnd x) = W.outEnd x := DFunLike.congr_fun hW.comp_outEnd_eq x
    rw [comp_apply, e, e']
    exact hcol0 x
  have hP₁ : ∀ y, (jV ∘ k₁) y ∈ P.punctures → (𝓡∂ 4).IsInteriorPoint y := fun y hy => by
    refine ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint y).2 fun hb => ?_
    rcases (boundary_eq_range_ends W₁).le hb with ⟨z, rfl⟩ | ⟨z, rfl⟩
    exacts [hS₁P z hy, hN₀P z hy]
  have hP₂ : ∀ y, (jV ∘ k₂) y ∈ P.punctures → (𝓡∂ 4).IsInteriorPoint y := fun y hy => by
    refine ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint y).2 fun hb => ?_
    rcases (boundary_eq_range_ends W₂).le hb with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · rw [comp_apply, hseam z] at hy
      exact hN₀P z hy
    · rw [hend z] at hy
      exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 (P.isInterior _ hy)
        (hjp.2.2.2 z)
  have ho₁ := hpres hd₁
  have ho₂ := hpres hd₂
  let S₁ := P.pullback ho₁ (hdV.1.comp hd₁.1) (hdV.2.1.comp hd₁.2.1) hP₁
  let S₂ := P.pullback ho₂ (hdV.1.comp hd₂.1) (hdV.2.1.comp hd₂.2.1) hP₂
  -- the normal at the sphere
  have hrad : ∀ u : (BordismB.ClosedOrientedManifold.sphere 3).carrier,
      Manifold.radial ((0 : ℝ), u) = (u.1 : EuclideanSpace ℝ (Fin 4)) := fun u => by
    simp [Manifold.radial]
  have hlt : ∀ u : (BordismB.ClosedOrientedManifold.sphere 3).carrier, -1 < ((0 : ℝ), u).1 :=
    fun _ => neg_one_lt_zero
  obtain ⟨vS, hvS, hnS⟩ := exists_isPositiveNormal_of_bicollar
    (oY := (BordismB.ClosedOrientedManifold.sphere 3).orientation) P (β := i ∘ Manifold.radial)
    (fun u => IsLocalDiffeomorphAt.comp _ _ (Manifold.isLocalDiffeomorphAt_radial (hlt u)) (hi.1 _))
    (fun u => Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hi.2.2 _)
      (Manifold.preservesAt_radial (by norm_num) (hlt u))
      ((hi.1 _).contMDiffAt.mdifferentiableAt (by simp))
      (Manifold.contMDiff_radial.mdifferentiableAt (by simp)))
    (fun u h => hiP _ u.2 ((congrArg (fun w => i w ∈ P.punctures) (hrad u)).mp h))
  replace hnS : IsPositiveNormal (BordismB.ClosedOrientedManifold.sphere 3).orientation
      ((jV ∘ k₁) ∘ W₁.inEnd) P.J vS := by
    convert hnS using 1
    refine funext fun u => ?_
    have e : k₁ (W₁.inEnd u) = V.inEnd u := DFunLike.congr_fun hV.comp_inEnd_eq u
    show jV (k₁ (W₁.inEnd u)) = i (Manifold.radial ((0 : ℝ), u))
    rw [e, hin u, hrad u]
  -- the normal at the seam
  have hjloc : ∀ y, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ jV (k₁ (W₁.outEnd y)) := fun y => by
    refine hW.isLocalDiffeomorphAt_right _ fun h => ?_
    have hb : k₁ (W₁.outEnd y) ∈ (𝓡∂ 4).boundary V.carrier := by
      rw [V.boundary_eq]
      exact Or.inl h
    exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hV.isInteriorPoint_seam y) hb
  have hβ0 : ∀ y, BordismB.bicollar W₁ W₂ k₁ k₂ (0, y) = k₁ (W₁.outEnd y) := fun y =>
    hV.bicollar_zero y
  obtain ⟨v₀, hv₀, hn₀⟩ := exists_isPositiveNormal_of_bicollar (oY := N₀.orientation) P
    (β := jV ∘ BordismB.bicollar W₁ W₂ k₁ k₂)
    (fun y => (hV.isLocalDiffeomorphAt_bicollar y).comp _ _ ((hβ0 y).symm ▸ hjloc y))
    (fun y => Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hdV.2.2.2 _)
      (hV.preservesAt_bicollar y) (hdV.2.1.mdifferentiableAt (by simp))
      ((hV.isLocalDiffeomorphAt_bicollar y).mdifferentiableAt (by simp)))
    (fun y h => hN₀P y (by rwa [comp_apply, hβ0 y] at h))
  have hn₀₁ : IsPositiveNormal N₀.orientation ((jV ∘ k₁) ∘ W₁.outEnd) P.J v₀ := by
    convert hn₀ using 1
    exact funext fun y => (congrArg jV (hβ0 y)).symm
  have hn₀₂ : IsPositiveNormal N₀.orientation ((jV ∘ k₂) ∘ W₂.inEnd) P.J v₀ := by
    convert hn₀₁ using 1
    exact funext fun y => congrArg jV (hseam y)
  have hn' : IsPositiveNormal M.orientation ((jV ∘ k₂) ∘ W₂.outEnd) P.J v := by
    convert hn using 1
    exact funext hend
  have hzero : (0 : EuclideanHalfSpace 1) = Manifold.halfLineMk 0 :=
    Manifold.halfLine_ext (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm
  -- the squares
  obtain ⟨qV, hqW, hqV⟩ := exists_isCupSquare_right hW hdP c' (Subsingleton.elim _ _)
    (Subsingleton.elim _ _)
  obtain rfl := hqW.unique hbW hcup
  obtain ⟨q₁, hq₁V, hq₁⟩ := exists_isCupSquare_left hV hdS _ (Subsingleton.elim _ _)
    (Subsingleton.elim _ _)
  obtain rfl := hq₁V.unique hbV hqV
  obtain ⟨z₂, hz₂⟩ := W₂.exists_isFundamentalCycle
  obtain ⟨q₂, hq₂, -⟩ := existsUnique_isChernSquare
    (isRelativeRestrictionBijective_bordism W₂ hN₀ hM) hz₂ S₂.spinC
  refine ⟨BordismB.ClosedOrientedManifold.sphere 3, N₀, W₁, W₂, S₁.spinC, S₂.spinC,
    Manifold.VectorFieldClass.mk vS hvS, Manifold.VectorFieldClass.mk v₀ hv₀, q₁,
    ⟨Diffeomorph.refl _ _ _⟩, hS, hN₀, hW₁n, hhand₁, hhand₂, hW₂0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hzero]
    exact ⟨isBoundaryPiece_inEnd W₁ (Manifold.halfLineCoord_mk_of_nonneg le_rfl), S₁, rfl, vS, hvS,
      IsPositiveNormal.pullback ho₁ (hdV.2.1.comp hd₁.2.1) W₁.contMDiff_inEnd hnS, rfl⟩
  · rw [hzero]
    exact ⟨isBoundaryPiece_outEnd W₁ (Manifold.halfLineCoord_mk_of_nonneg le_rfl), S₁, rfl, v₀,
      hv₀, IsPositiveNormal.pullback ho₁ (hdV.2.1.comp hd₁.2.1) W₁.contMDiff_outEnd hn₀₁, rfl⟩
  · rw [hzero]
    exact ⟨isBoundaryPiece_inEnd W₂ (Manifold.halfLineCoord_mk_of_nonneg le_rfl), S₂, rfl, v₀,
      hv₀, IsPositiveNormal.pullback ho₂ (hdV.2.1.comp hd₂.2.1) W₂.contMDiff_inEnd hn₀₂, rfl⟩
  · rw [hzero]
    exact ⟨isBoundaryPiece_outEnd W₂ (Manifold.halfLineCoord_mk_of_nonneg le_rfl), S₂, rfl, v,
      hv, IsPositiveNormal.pullback ho₂ (hdV.2.1.comp hd₂.2.1) W₂.contMDiff_outEnd hn', rfl⟩
  · refine ⟨S₁, _, _, rfl, hc.pullback ho₁, hc'.map _, ?_⟩
    convert hq₁ using 1
    exact (relativeCohomology.map_map ℚ ℚ 2 fV f₁ (mapsTo_empty _ _) (mapsTo_empty _ _) c'
      (mapsTo_empty _ _)).symm
  · rwa [hq₂.eq_zero_of_finrank_eq_zero hN₀ hM hW₂0] at hq₂
  · refine le_of_eq (congrArg (fun n : ℕ => q₁ + (n : ℚ)) ?_)
    rw [hfin, hfin]
    exact ((LinearEquiv.ofBijective _ (bijective_map_right_of_contractible hW)).trans
      (LinearEquiv.ofBijective _ hk)).finrank_eq

end FurtherProofs.DInvariant.FloerAnalysis

end
