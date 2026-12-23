/-
Connected bordisms between connected manifolds over a path connected space.
-/
import Canon.Bordism.SingularBordismGroup
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Bordism.StableInvariance.Puncture
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.TopManifold.GlueCobordism

/-!
# Connected bordisms

Two connected closed manifolds which are bordant over a path connected space are bordant over it by
a connected bordism: the parts at the two ends are joined along a sphere.

## Main definitions

* `FurtherTheorems.StableTheory.part`: an open and closed part of a bordism.
* `FurtherTheorems.StableTheory.IsConnectedBordant`: being bordant by a connected bordism.

## Main results

* `FurtherTheorems.StableTheory.isConnectedBordant`: the connected bordism.
-/

open Set Function Filter Metric BordismB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.StableTheory

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m}

/-- A collar in an open part is a local diffeomorphism to the part. -/
theorem isLocalDiffeomorph_codRestrict (W : BordismB M N) (U : TopologicalSpace.Opens W.carrier)
    {c : EuclideanHalfSpace 1 × M'.carrier → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hcU : ∀ p, c p ∈ U) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ fun p => (⟨c p, hcU p⟩ : U) := fun p =>
  Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
    (Manifold.isLocalDiffeomorph_subtype_val U _) (hc p)
    (hc.contMDiff.continuous.subtype_mk _).continuousAt

/-- An open and closed part of a bordism, with collars of its ends. -/
def part (W : BordismB M N) (U : TopologicalSpace.Opens W.carrier)
    (hU : IsClosed (U : Set W.carrier)) {c : EuclideanHalfSpace 1 × M'.carrier → W.carrier}
    {d : EuclideanHalfSpace 1 × N'.carrier → W.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hci : Injective c)
    (hco : (halfLine.prod M'.orientation).Preserves W.orientation c)
    (hd : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ d) (hdi : Injective d)
    (hdo : (halfLine.prod N'.orientation).Reverses W.orientation d)
    (hcd : Disjoint (range c) (range d)) (hcU : ∀ p, c p ∈ U) (hdU : ∀ p, d p ∈ U)
    (hb : ∀ x ∈ U, x ∈ (𝓡∂ (m + 1)).boundary W.carrier ↔
      x ∈ c '' {p | p.1.1 0 = 0} ∪ d '' {p | p.1.1 0 = 0}) : BordismB M' N' where
  carrier := U
  compactSpace := isCompact_iff_compactSpace.1 hU.isCompact
  orientation := W.orientation.restrictOpens U
  inCollar p := ⟨c p, hcU p⟩
  outCollar p := ⟨d p, hdU p⟩
  isLocalDiffeomorph_inCollar := isLocalDiffeomorph_codRestrict W U hc hcU
  injective_inCollar := fun _ _ h => hci (congrArg Subtype.val h)
  preserves_inCollar := fun p => Manifold.Orientation.PreservesAt.of_comp_left
    (W.orientation.restrictOpens_preserves U _) (hco p)
    ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
    ((isLocalDiffeomorph_codRestrict W U hc hcU p).mdifferentiableAt (by simp))
  isLocalDiffeomorph_outCollar := isLocalDiffeomorph_codRestrict W U hd hdU
  injective_outCollar := fun _ _ h => hdi (congrArg Subtype.val h)
  reverses_outCollar := fun p => Manifold.Orientation.PreservesAt.of_comp_left
    ((-W.orientation).restrictOpens_preserves U _) (hdo p)
    ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
    ((isLocalDiffeomorph_codRestrict W U hd hdU p).mdifferentiableAt (by simp))
  disjoint_range := by
    rw [Set.disjoint_left] at hcd ⊢
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact hcd ⟨p, rfl⟩ ⟨q, congrArg Subtype.val hq⟩
  boundary_eq := by
    rw [ModelWithCorners.boundary_open]
    ext x
    have h := hb x x.2
    constructor
    · intro hx
      rcases h.1 hx with ⟨p, hp, h1⟩ | ⟨p, hp, h1⟩
      · exact Or.inl ⟨p, hp, Subtype.ext h1⟩
      · exact Or.inr ⟨p, hp, Subtype.ext h1⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact h.2 (Or.inl ⟨p, hp, rfl⟩)
      · exact h.2 (Or.inr ⟨p, hp, rfl⟩)

variable {K : Type*} [TopologicalSpace K] {P : ClosedOrientedManifold m}

/-- The maps are bordant by a connected bordism. -/
def IsConnectedBordant (f : C(M.carrier, K)) (g : C(N.carrier, K)) : Prop :=
  ∃ (W : BordismB M N) (G : C(W.carrier, K)), ConnectedSpace W.carrier ∧ G.comp W.inEnd = f ∧
    G.comp W.outEnd = g

namespace IsConnectedBordant

/-- The bordism read backwards. -/
theorem symm {f : C(M.carrier, K)} {g : C(N.carrier, K)} (h : IsConnectedBordant f g) :
    IsConnectedBordant g f :=
  let ⟨W, G, hW, hf, hg⟩ := h
  ⟨W.reverse, G, hW, hg, hf⟩

/-- Two bordisms one after the other. -/
theorem trans [Nonempty N.carrier] {f : C(M.carrier, K)} {g : C(N.carrier, K)}
    {k : C(P.carrier, K)} (h : IsConnectedBordant f g) (h' : IsConnectedBordant g k) :
    IsConnectedBordant f k := by
  obtain ⟨W, G, hW, rfl, hg⟩ := h
  obtain ⟨W', G', hW', hg', rfl⟩ := h'
  exact ⟨glue W W', ⟨GluedSpace.desc G G' fun y => DFunLike.congr_fun (hg.trans hg'.symm) y,
    GluedSpace.continuous_desc _ G.continuous G'.continuous⟩,
    TopManifold.connectedSpace_gluedSpace, rfl, rfl⟩

/-- Homotopic maps. -/
theorem of_homotopic [ConnectedSpace M.carrier] {f g : C(M.carrier, K)} (h : f.Homotopic g) :
    IsConnectedBordant f g := by
  obtain ⟨H⟩ := h
  have : ConnectedSpace (cylinder M).carrier :=
    (cylinderDiffeomorph M).symm.surjective.connectedSpace (cylinderDiffeomorph M).symm.continuous
  refine ⟨cylinder M,
    H.toContinuousMap.comp ⟨cylinderDiffeomorph M, (cylinderDiffeomorph M).continuous⟩, this,
    ContinuousMap.ext fun x => ?_, ContinuousMap.ext fun y => ?_⟩
  · have h0 : (cylinderDiffeomorph M) ((cylinder M).inCollar (Manifold.halfLineMk 0, x)) =
        ((0 : unitInterval), x) := by
      show cylinderInCollar M.carrier (Manifold.halfLineMk 0, x) = _
      simp [cylinderInCollar, collarProfile_zero]
    show H ((cylinderDiffeomorph M) ((cylinder M).inCollar (Manifold.halfLineMk 0, x))) = f x
    rw [h0]
    exact H.apply_zero x
  · have h1 : (cylinderDiffeomorph M) ((cylinder M).outCollar (Manifold.halfLineMk 0, y)) =
        ((1 : unitInterval), y) := by
      show cylinderOutCollar M.carrier (Manifold.halfLineMk 0, y) = _
      simp [cylinderOutCollar, collarProfile_zero]
    show H ((cylinderDiffeomorph M) ((cylinder M).outCollar (Manifold.halfLineMk 0, y))) = g y
    rw [h1]
    exact H.apply_one y

end IsConnectedBordant

/-- An interior point has a ball about it. -/
theorem exists_isBall {W : BordismB M N} {x : W.carrier} (hx : (𝓡∂ (m + 1)).IsInteriorPoint x) :
    ∃ i, W.IsBall i := by
  let e := extChartAt (𝓡∂ (m + 1)) x
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (isOpen_interior.mem_nhds (ModelWithCorners.isInteriorPoint_iff.1 hx))
  let Φ : PartialDiffeomorph (𝓡 (m + 1)) (𝓡∂ (m + 1)) (EuclideanSpace ℝ (Fin (m + 1)))
      W.carrier ∞ :=
    { toFun := e.symm
      invFun := e
      source := interior e.target
      target := e.source ∩ e ⁻¹' interior e.target
      map_source' := fun y hy => ⟨e.map_target (interior_subset hy), by
        rw [mem_preimage, e.right_inv (interior_subset hy)]; exact hy⟩
      map_target' := fun _ hy => hy.2
      left_inv' := fun _ hy => e.right_inv (interior_subset hy)
      right_inv' := fun _ hy => e.left_inv hy.1
      open_source := isOpen_interior
      open_target := (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
        isOpen_interior
      contMDiffOn_toFun := (contMDiffOn_extChartAt_symm x).mono interior_subset
      contMDiffOn_invFun := (contMDiffOn_extChartAt (n := ∞)).mono fun y hy => by
        rw [← extChartAt_source (𝓡∂ (m + 1))]
        exact hy.1 }
  let φ := OpenPartialHomeomorph.univBall (e x) r
  have hmem : ∀ v, φ v ∈ ball (e x) r := fun v => by
    have := φ.map_source (x := v) (by simp [φ])
    rwa [OpenPartialHomeomorph.univBall_target _ hr] at this
  let f : EuclideanSpace ℝ (Fin (m + 1)) → W.carrier := e.symm ∘ φ
  have hf : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ f := fun v =>
    IsLocalDiffeomorphAt.comp _ _
      ((Manifold.partialDiffeomorphUnivBall (e x) hr).isLocalDiffeomorphAt _ _ ∞
        (by simp [Manifold.partialDiffeomorphUnivBall]))
      (Φ.isLocalDiffeomorphAt _ _ ∞ (hball (hmem v)))
  have hfi : Injective f := fun v w h => φ.injOn (by simp [φ]) (by simp [φ])
    (e.symm.injOn (interior_subset (hball (hmem v))) (interior_subset (hball (hmem w))) h)
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg
    (Manifold.Orientation.euclidean (m + 1)) W.orientation (n := ∞) (by simp)
    convex_univ.isPreconnected fun v _ => hf v with h1 | h1
  · exact ⟨f, hf, hfi, fun v => h1 v (mem_univ v)⟩
  · have hv : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (m + 1))) ≠ 0 := by simp
    obtain ⟨σ, hσ⟩ : ∃ σ : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)),
        (Manifold.Orientation.euclidean (m + 1)).Reverses (Manifold.Orientation.euclidean (m + 1))
          σ := ⟨_, Manifold.Orientation.euclidean_reverses_reflection _ hv⟩
    exact ⟨f ∘ σ, fun v => (σ.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph v).comp _ _
      (hf _), hfi.comp σ.injective, fun v => Manifold.Orientation.PreservesAt.comp
        (h1 _ (mem_univ _)).of_neg_right (hσ v) ((hf _).contMDiffAt.mdifferentiableAt (by simp))
        (σ.contDiff.contMDiff.mdifferentiable one_ne_zero v)⟩

/-- A connected filling gives a connected bordism from the sphere, mapped to a point. -/
theorem exists_isConnectedBordant_const (hm : 0 < m)
    (W : BordismB (ClosedOrientedManifold.empty m) N) [ConnectedSpace W.carrier]
    (G : C(W.carrier, K)) :
    ∃ x : K, IsConnectedBordant (ContinuousMap.const (ClosedOrientedManifold.sphere m).carrier x)
      (G.comp W.outEnd) := by
  obtain ⟨x, hx⟩ := ((𝓡∂ (m + 1)).dense_interior (M := W.carrier)).nonempty
  obtain ⟨i, hi⟩ := exists_isBall hx
  obtain ⟨V, hV⟩ := exists_isPuncture hm hi
  have hVc := hV.connectedSpace hm
  obtain ⟨-, j, hj, -, hin, hout⟩ := hV
  have : NeZero m := ⟨hm.ne'⟩
  have : ConnectedSpace (ClosedOrientedManifold.sphere m).carrier :=
    Manifold.connectedSpace_sphere m
  refine ⟨G (i 0), (IsConnectedBordant.of_homotopic ?_).trans
    ⟨V, G.comp ⟨j, hj.2.1.continuous⟩, hVc, rfl, ContinuousMap.ext fun y => congrArg G (hout y)⟩⟩
  refine ⟨⟨⟨fun p => G (i ((p.1 : ℝ) •
    (p.2 : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1).1)), ?_⟩, fun z => ?_, fun z => ?_⟩⟩
  · exact G.continuous.comp (hi.1.contMDiff.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd)))
  · show G (i (((0 : unitInterval) : ℝ) • _)) = G (i 0)
    rw [Set.Icc.coe_zero, zero_smul]
  · show G (i (((1 : unitInterval) : ℝ) • _)) = G (j (V.inEnd z))
    rw [Set.Icc.coe_one, one_smul]
    exact congrArg G (hin z).symm

/-- The collar of a connected end lies in the component of a point of the end. -/
theorem outCollar_mem_connectedComponent [ConnectedSpace N.carrier] (W : BordismB M N)
    (y : N.carrier) (p : EuclideanHalfSpace 1 × N.carrier) :
    W.outCollar p ∈ connectedComponent (W.outEnd y) := by
  have : ConnectedSpace (EuclideanHalfSpace 1) :=
    Surjective.connectedSpace (fun p => ⟨_, Manifold.halfLineMk_coord p⟩)
      Manifold.continuous_halfLineMk
  exact (isPreconnected_range W.continuous_outCollar).subset_connectedComponent ⟨_, rfl⟩ ⟨p, rfl⟩

/-- The component at one of the ends. -/
theorem exists_part_outEnd [ConnectedSpace N.carrier] (W : BordismB M N) (y : N.carrier)
    (h : ∀ p, W.inCollar p ∉ connectedComponent (W.outEnd y)) (G : C(W.carrier, K)) :
    ∃ (V : BordismB (ClosedOrientedManifold.empty m) N) (G' : C(V.carrier, K)),
      ConnectedSpace V.carrier ∧ G'.comp V.outEnd = G.comp W.outEnd := by
  have : LocallyConnectedSpace W.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (m + 1)) _
  let U : TopologicalSpace.Opens W.carrier :=
    ⟨connectedComponent (W.outEnd y), isOpen_connectedComponent⟩
  let V : BordismB (ClosedOrientedManifold.empty m) N := part W U isClosed_connectedComponent
    (c := fun p => isEmptyElim p.2) (fun p => isEmptyElim p.2) (fun p => isEmptyElim p.2)
    (fun p => isEmptyElim p.2) W.isLocalDiffeomorph_outCollar W.injective_outCollar
    W.reverses_outCollar (Set.disjoint_left.2 fun _ ⟨p, _⟩ => isEmptyElim p.2)
    (fun p => isEmptyElim p.2) (outCollar_mem_connectedComponent W y) fun x hx => by
      rw [W.boundary_eq]
      refine or_congr_left (iff_of_false ?_ fun ⟨p, _⟩ => isEmptyElim p.2)
      rintro ⟨p, -, rfl⟩
      exact h p hx
  exact ⟨V, G.comp ⟨Subtype.val, continuous_subtype_val⟩,
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent, rfl⟩

/-- **Connected bordisms.**  Connected manifolds which are bordant over a path connected space are
bordant over it by a connected bordism. -/
theorem isConnectedBordant (hm : 0 < m) [ConnectedSpace M.carrier] [ConnectedSpace N.carrier]
    [PathConnectedSpace K] {f : C(M.carrier, K)} {g : C(N.carrier, K)} (h : IsBordantMap f g) :
    IsConnectedBordant f g := by
  obtain ⟨W, G, hf, hg⟩ := h
  obtain rfl : G.comp W.inEnd = f := ContinuousMap.ext hf
  obtain rfl : G.comp W.outEnd = g := ContinuousMap.ext hg
  obtain ⟨x⟩ : Nonempty M.carrier := inferInstance
  obtain ⟨y⟩ : Nonempty N.carrier := inferInstance
  have hM := outCollar_mem_connectedComponent W.reverse x
  have hN := outCollar_mem_connectedComponent W y
  by_cases hxy : connectedComponent (W.inEnd x) = connectedComponent (W.outEnd y)
  · have : LocallyConnectedSpace W.carrier :=
      ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (m + 1)) _
    let U : TopologicalSpace.Opens W.carrier :=
      ⟨connectedComponent (W.outEnd y), isOpen_connectedComponent⟩
    let V : BordismB M N := part W U isClosed_connectedComponent W.isLocalDiffeomorph_inCollar
      W.injective_inCollar W.preserves_inCollar W.isLocalDiffeomorph_outCollar
      W.injective_outCollar W.reverses_outCollar W.disjoint_range (fun p => hxy.subset (hM p)) hN
      fun z _ => by rw [W.boundary_eq]
    exact ⟨V, G.comp ⟨Subtype.val, continuous_subtype_val⟩,
      isConnected_iff_connectedSpace.1 isConnected_connectedComponent, rfl, rfl⟩
  · obtain ⟨V, G₁, hV, h1⟩ := exists_part_outEnd W y
      (fun p hp => hxy ((connectedComponent_eq (hM p)).trans (connectedComponent_eq hp).symm)) G
    obtain ⟨V', G₂, hV', h2⟩ := exists_part_outEnd W.reverse x
      (fun p hp => hxy ((connectedComponent_eq hp).trans (connectedComponent_eq (hN p)).symm)) G
    obtain ⟨a, ha⟩ := exists_isConnectedBordant_const hm V G₁
    obtain ⟨b, hb⟩ := exists_isConnectedBordant_const hm V' G₂
    have : NeZero m := ⟨hm.ne'⟩
    have : ConnectedSpace (ClosedOrientedManifold.sphere m).carrier :=
      Manifold.connectedSpace_sphere m
    rw [h1] at ha
    rw [h2] at hb
    exact (hb.symm.trans (IsConnectedBordant.of_homotopic
      (ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined b a)))).trans ha

end FurtherTheorems.StableTheory
