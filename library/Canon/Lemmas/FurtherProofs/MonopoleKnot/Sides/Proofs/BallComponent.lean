/-
The ball components of a taut balanced sutured manifold.
-/
import Canon.Bridge.Proofs.Sutured.NotTaut.Sides
import Canon.Lemmas.BordismPresentation.Model.Fill.Ball
import Canon.Lemmas.BranchedCover.Disc
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.ComponentPieces
import Canon.Lemmas.Topology.SuperlevelComponent

/-!
# Ball components of taut sutured manifolds

If a component of `R₊` in a taut balanced sutured manifold is a disc, then the component of `R₋`
across its annulus is a disc, too: the disc and the annulus pushed into the manifold show that the
other rim bounds a disc.  The two discs and the annulus make a sphere, so the component of the
manifold is a ball, and it has cylinder coordinates with any given parametrisation of the rim.

## Main definitions

* `MonopoleKnot.Sides.IsCylinder`: cylinder coordinates of the component of an annulus.

## Main results

* `MonopoleKnot.Sides.nonempty_disc_across`: the component across the annulus is a disc.
* `MonopoleKnot.Sides.exists_homeomorph_ball`: the component is a ball.
* `MonopoleKnot.Sides.exists_isCylinder`: it has cylinder coordinates.
-/

open Set Filter Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

open FarFloer.Sutured FarFloer.Sutured.TautFlow Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {i : Fin γ.numAnnuli}

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- The components of the trace of a set on an open and closed part are components of the set. -/
theorem image_val_connectedComponentIn {U : Set M} (hU : IsClopen U) (A : Set M) (x : U) :
    Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' A) x = connectedComponentIn A (x : M) := by
  rw [IsEmbedding.subtypeVal.image_connectedComponentIn_eq, Subtype.image_preimage_coe]
  by_cases hx : (x : M) ∈ A
  · exact (connectedComponentIn_mono _ inter_subset_right).antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hx)
        (subset_inter (isPreconnected_connectedComponentIn.subset_isClopen hU
          ⟨_, mem_connectedComponentIn hx, x.2⟩) (connectedComponentIn_subset _ _)))
  · rw [connectedComponentIn_eq_empty hx, connectedComponentIn_eq_empty fun h => hx h.2]

/-- With incompressible `R(γ)`, the component across the annulus of a disc component is a disc. -/
theorem nonempty_disc_across (hI : Manifold3.IsLoopIncompressible γ.surfaceR) {σ : ℝ}
    {P P' : Set M} (hP : γ.IsSide σ P) (hP' : γ.IsSide (-σ) P') (hR : P' ∪ P = γ.surfaceR)
    (hPP : Disjoint P' P)
    (hd : Nonempty (connectedComponentIn P (γ.collar i (1, σ)) ≃ₜ closedBall (0 : ℂ) 1)) :
    Nonempty (connectedComponentIn P' (γ.collar i (1, -σ)) ≃ₜ closedBall (0 : ℂ) 1) := by
  obtain ⟨f, hf, hfr, hfb⟩ := hP.exists_disc_union_band hd (a := 0) zero_le_one
  obtain ⟨c, -, hc, hc0, hci⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := M)
  have hfB : ∀ z, f z ∈ (𝓡∂ 3).boundary M := fun z => by
    rcases hfr.subset (mem_range_self z) with h | ⟨q, -, h⟩
    · exact hP.subset_boundary (connectedComponentIn_subset _ _ h)
    · exact h ▸ γ.collar_subset i (mem_range_self q)
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  -- the disc pushed into the manifold
  let k : closedBall (0 : ℂ) 1 → M := fun z => c (Manifold.halfLineMk (1 - ‖(z : ℂ)‖), ⟨f z, hfB z⟩)
  have hkc : Continuous k := hc.continuous.comp ((Manifold.continuous_halfLineMk.comp
    (continuous_const.sub continuous_subtype_val.norm)).prodMk (hf.continuous.subtype_mk _))
  have hki : Injective k := fun z z' h =>
    hf.injective (congrArg (fun p => (p.2 : M)) (hc.injective h))
  have hk1 : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → k z = f z := fun z hz => by
    simp only [k]
    rw [hz, sub_self, hc0]
  have hkb : ∀ z, k z ∈ (𝓡∂ 3).boundary M ↔ ‖(z : ℂ)‖ = 1 := fun z => by
    refine ⟨fun h => ?_, fun h => hk1 z h ▸ hfB z⟩
    by_contra hz
    have hlt : 0 < 1 - ‖(z : ℂ)‖ :=
      sub_pos.2 ((mem_closedBall_zero_iff.1 z.2).lt_of_ne hz)
    exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 h
      (hci _ _ (by rwa [Manifold.halfLineCoord_mk_of_nonneg hlt.le]))
  have hks : k '' {z | ‖(z : ℂ)‖ = 1} = range (γ.suture i) :=
    (image_congr fun z hz => hk1 z hz).trans (hfb.trans (by rw [mul_zero]; rfl))
  have hσ : |(-σ)| = 1 := by
    rcases mul_self_eq_one_iff.1 hP.sq_eq_one with rfl | rfl <;> simp
  obtain ⟨g, hg, hgb⟩ := γ.exists_disc_in_side hI hσ (hkc.isClosedEmbedding hki).isEmbedding hkb hks
  choose q hq using fun w => show ∃ z, (g z : M) = γ.collar i (w, -σ) from by
    obtain ⟨_, ⟨z, -, rfl⟩, h⟩ := hgb.superset (mem_range_self w)
    exact ⟨z, h⟩
  have hqc : Continuous q := hg.continuous_iff.2 (continuous_induced_rng.2 (by
    rw [show Subtype.val ∘ g ∘ q = fun w => γ.collar i (w, -σ) from funext hq]
    exact (γ.levelLoop i (-σ)).continuous))
  have hgP : range (fun z => (g z : M)) ⊆ P' := by
    have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
    exact SuturedManifold.subset_of_isPreconnected_of_isClosed hP'.isClosed hP.isClosed hPP
      (isPreconnected_range (continuous_subtype_val.comp hg.continuous))
      (range_subset_iff.2 fun z => hR.superset (g z).2)
      ⟨_, mem_range_self (q 1), by rw [hq]; exact hP'.mem_edge i 1⟩
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  let G : C(closedBall (0 : ℂ) 1, P') := ⟨fun z => ⟨g z, hgP (mem_range_self z)⟩,
    (continuous_subtype_val.comp hg.continuous).subtype_mk _⟩
  refine hP'.nonempty_homeomorph_closedBall_of_nullhomotopic ?_
  convert ((id_nullhomotopic _).comp_left (⟨q, hqc⟩ : C(Circle, _))).comp_right G using 1
  exact ContinuousMap.ext fun w => Subtype.ext (hq w).symm

/-- In a taut balanced sutured manifold the component of a disc of `R₊` is a ball, with the
boundary component of the disc as its sphere. -/
theorem exists_homeomorph_ball (ht : γ.IsTaut) (hb : γ.IsBalanced)
    (hi : Nonempty (connectedComponentIn γ.rPlus (γ.collar i (1, 1)) ≃ₜ closedBall (0 : ℂ) 1)) :
    ∃ θ : connectedComponent (γ.collar i (1, 0)) ≃ₜ BordismPresentation.Model.Fill.Ball,
      ∀ x, ‖(θ x : EuclideanSpace ℝ (Fin 3))‖ = 1 ↔ (x : M) ∈ (𝓡∂ 3).boundary M := by
  have hm := nonempty_disc_across ht.2.2.1 γ.isSide_rPlus γ.isSide_rMinus (union_comm _ _)
    γ.disjoint_rPlus_rMinus.symm hi
  obtain ⟨-, -, ⟨s⟩⟩ := SuturedManifold.component_eq_of_discs hi hm
  set x₀ := γ.collar i (1, 0)
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  let U : Opens M := ⟨connectedComponent x₀, isOpen_connectedComponent⟩
  have hU : IsClosed (U : Set M) := isClosed_connectedComponent
  have : CompactSpace U := isCompact_iff_compactSpace.1 hU.isCompact
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hT : (restrictPart γ U hU).tori = ∅ := (isBalanced_restrictPart hU ht hb).tori_eq_empty
  obtain ⟨N, _, _, _, _, _, _, oN, P, e, hP, -, -⟩ := (restrictPart γ U hU).exists_pieceModel hT
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hPt := isTaut_of_isPieceModel_restrictPart hU ht hb oN hP
  let u₀ : U := ⟨x₀, mem_connectedComponent⟩
  have hx₀ : x₀ ∈ (𝓡∂ 3).boundary M := γ.collar_subset i (mem_range_self _)
  have he₀ : P.height (e u₀) = 0 := hP.image_boundary.subset (mem_image_of_mem e hx₀)
  have hval : Subtype.val '' connectedComponentIn ((𝓡∂ 3).boundary U) u₀ =
      connectedComponentIn ((𝓡∂ 3).boundary M) x₀ := by
    rw [boundary_opens]
    exact image_val_connectedComponentIn ⟨hU, U.2⟩ _ _
  have hedge : connectedComponentIn P.edge (e u₀) =
      e '' connectedComponentIn ((𝓡∂ 3).boundary U) u₀ := by
    rw [← hP.image_boundary]
    exact (hP.isEmbedding.image_connectedComponentIn_eq _ _).symm
  obtain ⟨φ⟩ := P.isCompactSide.nonempty_homeomorph_closedBall hPt.spheresBoundBalls he₀
    ⟨(Homeomorph.setCongr hedge).trans ((hP.isEmbedding.homeomorphImage _).symm.trans
      ((IsEmbedding.subtypeVal.homeomorphImage _).trans ((Homeomorph.setCongr hval).trans s)))⟩
  have hside : connectedComponentIn {n | 0 ≤ P.height n} (e u₀) = range e := by
    rw [show {n | 0 ≤ P.height n} = e '' univ from hP.range_eq.symm.trans image_univ.symm,
      ← hP.isEmbedding.image_connectedComponentIn_eq, connectedComponentIn_univ,
      PreconnectedSpace.connectedComponent_eq_univ, image_univ]
  let θ : connectedComponent x₀ ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    (hP.isEmbedding.toHomeomorph (X := U)).trans ((Homeomorph.setCongr hside.symm).trans φ)
  refine ⟨θ, fun x => ?_⟩
  have h := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) θ.isOpenEmbedding x
  rwa [TopManifold.boundary_closedBall, TopManifold.boundary_subtype_of_isOpen
    isOpen_connectedComponent, TopManifold.boundary_eq_modelBoundary] at h

/-- Cylinder coordinates of the component of the annulus `i`: it is a solid cylinder with its top in
`R₊`, its bottom in `R₋` and the annulus as its side, on which `w` parametrises the circles. -/
structure IsCylinder (γ : SuturedManifold o) (i : Fin γ.numAnnuli) (w : Circle → Circle)
    (Φ : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → M) : Prop where
  /-- The coordinates are an embedding. -/
  isEmbedding : IsEmbedding Φ
  /-- They fill the component. -/
  range_eq : range Φ = connectedComponent (γ.collar i (1, 0))
  /-- The side is the annulus. -/
  side : ∀ (v : closedBall (0 : ℂ) 1) (z : Circle) (t : Icc (-1 : ℝ) 1), (v : ℂ) = z →
    Φ (v, t) = γ.collar i (w z, t)
  /-- The top lies in `R₊`. -/
  mem_rPlus_iff : ∀ v t, Φ (v, t) ∈ γ.rPlus ↔ (t : ℝ) = 1
  /-- The bottom lies in `R₋`. -/
  mem_rMinus_iff : ∀ v t, Φ (v, t) ∈ γ.rMinus ↔ (t : ℝ) = -1
  /-- Nothing else but the side lies in the boundary. -/
  norm_eq : ∀ v t, Φ (v, t) ∈ (𝓡∂ 3).boundary M → (t : ℝ) = -1 ∨ (t : ℝ) = 1 ∨ ‖(v : ℂ)‖ = 1

/-- The component of a cylinder has one annulus. -/
theorem IsCylinder.eq_of_mem {w : Circle → Circle} {Φ : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → M}
    (h : IsCylinder γ i w Φ) {i' : Fin γ.numAnnuli} {p : Circle × ℝ}
    (hp : γ.collar i' p ∈ connectedComponent (γ.collar i (1, 0))) : i' = i := by
  have h0 : γ.collar i' (1, 0) ∈ connectedComponent (γ.collar i (1, 0)) :=
    connectedComponent_eq hp ▸ (isPreconnected_range (γ.collar i').contMDiff.continuous
      ).subset_connectedComponent (mem_range_self p) (mem_range_self _)
  obtain ⟨⟨v, t⟩, hv⟩ := h.range_eq.superset h0
  by_contra hne
  rcases h.norm_eq v t (hv ▸ γ.collar_subset i' (mem_range_self _)) with ht | ht | ht
  · rw [← h.mem_rMinus_iff v, hv, γ.mem_rMinus_iff] at ht
    norm_num at ht
  · rw [← h.mem_rPlus_iff v, hv, γ.mem_rPlus_iff] at ht
    norm_num at ht
  · rw [h.side v ⟨v, mem_sphere_zero_iff_norm.2 ht⟩ t rfl] at hv
    exact disjoint_left.1 (γ.collar_disjoint hne) (mem_range_self _) ⟨_, hv⟩

open BordismPresentation.Model.Fill in
/-- **Cylinder coordinates of a ball component.**  In a taut balanced sutured manifold the component
of a disc of `R₊` is a solid cylinder with the disc as its top, and the parametrisation of its rim
may be prescribed. -/
theorem exists_isCylinder (ht : γ.IsTaut) (hb : γ.IsBalanced)
    (hi : Nonempty (connectedComponentIn γ.rPlus (γ.collar i (1, 1)) ≃ₜ closedBall (0 : ℂ) 1))
    {w : Circle → Circle} (hw : Continuous w) (hwi : Injective w) :
    ∃ Φ, IsCylinder γ i w Φ := by
  have hm := nonempty_disc_across ht.2.2.1 γ.isSide_rPlus γ.isSide_rMinus (union_comm _ _)
    γ.disjoint_rPlus_rMinus.symm hi
  obtain ⟨hS, -, -⟩ := SuturedManifold.component_eq_of_discs hi hm
  obtain ⟨θ, hθ⟩ := exists_homeomorph_ball ht hb hi
  -- the bottom
  obtain ⟨f, hf, hfr, hfb⟩ := γ.isSide_rMinus.exists_disc_union_band hm (a := 1) le_rfl
  have hwe : IsEmbedding fun z => γ.collar i (w z, -1) :=
    (γ.collar_isEmbedding i).comp ((isEmbedding_prodMkLeft (-1 : ℝ)).comp
      (hw.isClosedEmbedding hwi).isEmbedding)
  obtain ⟨F, hF, hFr, -, hFw⟩ := BranchedCover.exists_disc_of_range_subset hf hwe (by
    rw [hfb, mul_one]
    exact range_subset_iff.2 fun z => ⟨w z, rfl⟩)
  have hFK : range F = connectedComponentIn γ.rMinus (γ.collar i (1, -1)) := by
    rw [hFr, hfr, union_eq_left]
    rintro _ ⟨⟨z, s⟩, ⟨-, t, ht, hq⟩, rfl⟩
    obtain rfl : s = -1 := by rw [← show _ = s from hq, le_antisymm ht.2 ht.1]; norm_num
    exact γ.isSide_rMinus.edge_mem_component i z
  have hFm : ∀ v, F v ∈ γ.rMinus := fun v =>
    connectedComponentIn_subset _ _ (hFK.subset (mem_range_self v))
  -- the bottom and the side
  let rim : {p : BottomSides // ‖(p.1.1 : ℂ)‖ = 1} → Circle := fun p =>
    ⟨p.1.1.1, mem_sphere_zero_iff_norm.2 p.2⟩
  classical
  let e : BottomSides → M := fun p =>
    if h : ‖(p.1.1 : ℂ)‖ = 1 then γ.collar i (w (rim ⟨p, h⟩), 2 * p.1.2 - 1) else F p.1.1
  have he1 : ∀ p (h : ‖(p.1.1 : ℂ)‖ = 1), e p = γ.collar i (w (rim ⟨p, h⟩), 2 * p.1.2 - 1) :=
    fun p h => dif_pos h
  have he0 : ∀ p : BottomSides, p.1.2 = 0 → e p = F p.1.1 := fun p hp => by
    by_cases h : ‖(p.1.1 : ℂ)‖ = 1
    · rw [he1 p h, hFw _ (rim ⟨p, h⟩) rfl, hp]
      simp
    · exact dif_neg h
  have hem : ∀ p, e p ∈ γ.rMinus → p.1.2 = 0 := fun p h => by
    rcases p.2 with h0 | h1
    · exact h0
    · rw [he1 p h1, γ.mem_rMinus_iff] at h
      have h' : 2 * (p.1.2 : ℝ) - 1 ≤ -1 := h
      exact Subtype.ext (le_antisymm (show (p.1.2 : ℝ) ≤ 0 by linarith) p.1.2.2.1)
  have hec : Continuous e := by
    have hA : IsClosed {p : BottomSides | p.1.2 = 0} := isClosed_eq (by fun_prop) continuous_const
    have hB : IsClosed {p : BottomSides | ‖(p.1.1 : ℂ)‖ = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    have hcA : ContinuousOn e {p | p.1.2 = 0} :=
      (hF.continuous.comp (by fun_prop)).continuousOn.congr he0
    have hcB : ContinuousOn e {p | ‖(p.1.1 : ℂ)‖ = 1} := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine ((γ.collar i).contMDiff.continuous.comp ((hw.comp (Continuous.subtype_mk ?_ _)).prodMk
        ?_)).congr fun p => (he1 p.1 p.2).symm
      all_goals fun_prop
    rw [← continuousOn_univ]
    exact (hcA.union_of_isClosed hcB hA hB).mono fun p _ => p.2
  have hei : Injective e := by
    intro p q h
    by_cases hp : p.1.2 = 0
    · have hq : q.1.2 = 0 := hem q (by rw [← h, he0 p hp]; exact hFm _)
      rw [he0 p hp, he0 q hq] at h
      exact Subtype.ext (Prod.ext (hF.injective h) (hp.trans hq.symm))
    · have hq : q.1.2 ≠ 0 := fun hq => hp (hem p (by rw [h, he0 q hq]; exact hFm _))
      have hp1 := p.2.resolve_left hp
      have hq1 := q.2.resolve_left hq
      rw [he1 p hp1, he1 q hq1] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((γ.collar_isEmbedding i).injective h)
      exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun u : Circle => (u : ℂ)) (hwi h1)))
        (Subtype.ext (by simpa using h2)))
  have heS : ∀ p, e p ∈ connectedComponentIn ((𝓡∂ 3).boundary M) (γ.collar i (1, 0)) := fun p => by
    rw [hS]
    rcases p.2 with h0 | h1
    · exact .inr (he0 p h0 ▸ hFK.subset (mem_range_self _))
    · rw [he1 p h1]
      exact .inl (.inr (mem_image_of_mem _ ⟨trivial, by linarith [p.1.2.2.1], by
        linarith [p.1.2.2.2]⟩))
  have hx₀ : γ.collar i (1, 0) ∈ (𝓡∂ 3).boundary M := γ.collar_subset i (mem_range_self _)
  obtain ⟨g, hg, hgb⟩ := exists_homeomorph_fill θ ⟨fun p => ⟨e p,
    isPreconnected_connectedComponentIn.subset_connectedComponent (mem_connectedComponentIn hx₀)
      (heS p)⟩, hec.subtype_mk _⟩ (fun p q h => hei (congrArg Subtype.val h))
    fun p => (hθ _).2 (connectedComponentIn_subset _ _ (heS p))
  let τ : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 ≃ₜ Disc × unitInterval :=
    (Homeomorph.refl _).prodCongr (iccHomeoI (-1 : ℝ) 1 (by norm_num))
  have hτ : ∀ v t, (((τ (v, t)).2 : unitInterval) : ℝ) = ((t : ℝ) + 1) / 2 := fun v t => by
    show ((iccHomeoI (-1 : ℝ) 1 _ t : unitInterval) : ℝ) = _
    rw [iccHomeoI_apply_coe]
    norm_num
  let Φ : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → M := fun p => g (τ p)
  have hΦi : Injective Φ := Subtype.val_injective.comp (g.injective.comp τ.injective)
  have hΦe : ∀ p : BottomSides, Φ (τ.symm p) = e p := fun p => by
    show ((g (τ (τ.symm p)) : connectedComponent (γ.collar i (1, 0))) : M) = _
    rw [τ.apply_symm_apply, hg]
    rfl
  have hside : ∀ (v : closedBall (0 : ℂ) 1) (z : Circle) (t : Icc (-1 : ℝ) 1), (v : ℂ) = z →
      Φ (v, t) = γ.collar i (w z, t) := fun v z t hv => by
    have h1 : ‖(v : ℂ)‖ = 1 := by rw [hv]; exact Circle.norm_coe z
    have h := hΦe ⟨τ (v, t), .inr h1⟩
    rw [τ.symm_apply_apply, he1 _ h1] at h
    rw [h]
    exact congrArg (γ.collar i) (Prod.ext (congrArg w (Subtype.ext hv)) (by
      show 2 * ((τ (v, t)).2 : ℝ) - 1 = t
      rw [hτ]
      ring))
  have hbot : ∀ v (t : Icc (-1 : ℝ) 1), (t : ℝ) = -1 → Φ (v, t) = F v := fun v t ht => by
    have h0 : (τ (v, t)).2 = 0 := Subtype.ext (by rw [hτ, ht]; norm_num)
    have h := hΦe ⟨τ (v, t), .inl h0⟩
    rwa [τ.symm_apply_apply, he0 _ h0] at h
  -- the boundary of the ball
  have hΦb : ∀ v t, Φ (v, t) ∈ (𝓡∂ 3).boundary M ↔
      (t : ℝ) = -1 ∨ (t : ℝ) = 1 ∨ ‖(v : ℂ)‖ = 1 := fun v t => by
    refine (hθ _).symm.trans ((hgb _).trans (or_congr ?_ (or_congr ?_ Iff.rfl)))
    · rw [Subtype.ext_iff, hτ]
      exact ⟨fun h => by linarith [show ((t : ℝ) + 1) / 2 = 0 from h],
        fun h => by rw [h]; norm_num⟩
    · rw [Subtype.ext_iff, hτ]
      exact ⟨fun h => by linarith [show ((t : ℝ) + 1) / 2 = 1 from h],
        fun h => by rw [h]; norm_num⟩
  let one : Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
  have htop : ∀ v, Φ (v, one) ∈ γ.rPlus := fun v => by
    -- the top is in the boundary component
    have hv : Φ (v, one) ∈ connectedComponentIn ((𝓡∂ 3).boundary M) (γ.collar i (1, 0)) := by
      have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
        isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
      let u : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
      have hu := heS ⟨τ (u, one), .inr (by simp [u, τ])⟩
      rw [← hΦe, τ.symm_apply_apply] at hu
      rw [connectedComponentIn_eq hu]
      exact (isPreconnected_range (f := fun v => Φ (v, one)) (by fun_prop)
        ).subset_connectedComponentIn (mem_range_self u)
        (range_subset_iff.2 fun v => (hΦb v one).2 (.inr (.inl rfl))) (mem_range_self v)
    rw [hS] at hv
    rcases hv with (hv | ⟨⟨z, s⟩, ⟨-, hs⟩, hv⟩) | hv
    · exact connectedComponentIn_subset _ _ hv
    · obtain ⟨z, rfl⟩ := Circle.surjective_of_continuous_of_injective hw hwi z
      have h := hΦi ((hside ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩ z ⟨s, hs⟩
        rfl).trans hv)
      exact hv ▸ (γ.mem_rPlus_iff _ _).2 (congrArg (fun p => (p.2 : ℝ)) h).ge
    · obtain ⟨v', hv'⟩ := hFK.superset hv
      rw [← hbot v' ⟨-1, by norm_num⟩ rfl] at hv'
      have := congrArg (fun p => (p.2 : ℝ)) (hΦi hv')
      norm_num [one] at this
  have hd : ∀ {x}, x ∈ γ.rPlus → x ∉ γ.rMinus := fun h => disjoint_left.1 γ.disjoint_rPlus_rMinus h
  have h1 : ∀ v (t : Icc (-1 : ℝ) 1), (t : ℝ) = 1 → Φ (v, t) ∈ γ.rPlus := fun v t h =>
    (show t = one from Subtype.ext h) ▸ htop v
  have h2 : ∀ v (t : Icc (-1 : ℝ) 1), (t : ℝ) = -1 → Φ (v, t) ∈ γ.rMinus := fun v t h =>
    hbot v t h ▸ hFm v
  refine ⟨Φ, IsEmbedding.subtypeVal.comp (g.isEmbedding.comp τ.isEmbedding),
    ((g.surjective.comp τ.surjective).range_comp Subtype.val).trans Subtype.range_coe, hside,
    fun v t => ⟨fun h => ?_, h1 v t⟩, fun v t => ⟨fun h => ?_, h2 v t⟩, fun v t => (hΦb v t).1⟩
  · rcases (hΦb v t).1 (γ.isSide_rPlus.subset_boundary h) with h' | h' | h'
    · exact absurd (h2 v t h') (hd h)
    · exact h'
    · rw [hside v ⟨v, mem_sphere_zero_iff_norm.2 h'⟩ t rfl] at h
      exact t.2.2.antisymm ((γ.mem_rPlus_iff _ _).1 h)
  · rcases (hΦb v t).1 (γ.isSide_rMinus.subset_boundary h) with h' | h' | h'
    · exact h'
    · exact absurd h (hd (h1 v t h'))
    · rw [hside v ⟨v, mem_sphere_zero_iff_norm.2 h'⟩ t rfl] at h
      exact ((γ.mem_rMinus_iff _ _).1 h).antisymm t.2.1

end FurtherProofs.MonopoleKnot.Sides
