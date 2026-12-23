/-
The cube of links of a cube of resolutions, beside a Hopf link.
-/
import Canon.Diagram.ResolutionCube
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Tetrahedron
import Canon.Lemmas.FurtherProofs.SingularCube.Corners
import Canon.Lemmas.FurtherProofs.SingularCube.SaddleCubeExists
import Canon.Lemmas.FurtherProofs.SingularCube.SaddleCubeImage
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.BallComplement
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.CrossingBallSystem
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.DiagramHopf
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.LoopCube

/-!
# The links of a cube of resolutions beside a Hopf link

The links of a cube of resolutions of a diagram, beside a Hopf link in a ball away from the
crossings and with the arc of the Hopf link, are a cube of links in the 3-sphere.

## Main definition

* `FurtherProofs.SingularCube.SaddleCube.IsCubeOf`: the cube consists of the resolutions.

## Main results

* `FurtherProofs.SingularCube.exists_isCubeOf`: the cube.
* `FurtherProofs.SingularCube.SaddleCube.IsCubeOf.exists_diffeomorph`: its highest link.
-/

open Diagram Metric Set SingularInstanton
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

variable {P : PD} {o : P.Orientation} {n : (P.Crossing → ZMod 3) → ℕ}
  {link : ∀ v, Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n v)}
  {φ : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- Near the sphere all the pictures are the same rays. -/
private theorem saddleTurn_symm_mem_longArcs_iff (j : ZMod 3) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : 15 / 16 ≤ ‖q‖) :
    (Knot.saddleTurn j).symm q ∈ longArcs ↔ InstantonFloer.CubeExample.IsRayPoint q := by
  have h : (7 : ℝ) / 8 ≤ ‖(Knot.saddleTurn j).symm q‖ ^ 2 := by
    rw [LinearIsometryEquiv.norm_map]
    nlinarith
  refine (InstantonFloer.CubeExample.ballEquation_eq_zero_iff_ray h).trans ?_
  rw [← InstantonFloer.CubeExample.isRayPoint_saddleTurn j, LinearIsometryEquiv.apply_symm_apply]

theorem IsStandard.mem_iff (hs : IsStandard link φ) {i : P.Crossing}
    (hi : InjOn (φ i) (closedBall 0 1)) (v : P.Crossing → ZMod 3) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : ‖q‖ ≤ 1) :
    φ i q ∈ (link v).carrier ↔ (Knot.saddleTurn (v i)).symm q ∈ longArcs := by
  have hq' : q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := mem_closedBall_zero_iff.2 hq
  have h1 := Set.ext_iff.1 (hs v i) (φ i q)
  rw [mem_inter_iff, and_iff_left (mem_image_of_mem _ hq')] at h1
  rw [h1]
  constructor
  · rintro ⟨q', hq₁, he⟩
    obtain ⟨h2, h3⟩ := (InstantonFloer.CubeExample.mem_image_innerArcs _ _).1 hq₁
    rwa [← hi (mem_closedBall_zero_iff.2 h2) hq' he]
  · exact fun h => mem_image_of_mem _
      ((InstantonFloer.CubeExample.mem_image_innerArcs _ _).2 ⟨hq, h⟩)

/-- Links that are standard in balls are carried to each other if one of them is. -/
private theorem image_smoothing {m : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {ψ : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hψ : IsChartSystem L ψ) (hs : IsStandard link φ)
    (hL : L.carrier = (link fun _ => 2).carrier)
    (hφ : ∀ i, InjOn (φ i) (closedBall 0 1))
    (hout : ∀ v w, (link v).carrier \ ⋃ i, φ i '' closedBall 0 1 =
      (link w).carrier \ ⋃ i, φ i '' closedBall 0 1)
    {Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {c : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hΦL : Φ '' L.toSphere.carrier = L.toSphere.carrier)
    (hΦψ : ∀ i q, ‖q‖ ≤ 2 → Φ (Knot.stereoInv (ψ i q)) = Knot.stereoInv (φ i (c q • q)))
    (hc0 : ∀ q, 0 < c q) (hc1 : ∀ q, ‖q‖ ≤ 15 / 16 → c q = 1)
    (hc2 : ∀ q, 15 / 16 ≤ ‖q‖ → 15 / 16 ≤ ‖c q • q‖)
    (hc3 : ∀ q, ‖q‖ ≤ 2 → ‖c q • q‖ ≤ 31 / 32) (v : P.Crossing → ZMod 3) :
    Φ '' (Knot.stereoInv '' smoothing L ψ v) = (link v).toSphere.carrier := by
  have hin : Function.Injective Φ := Φ.injective
  have hst := Knot.stereoInv_injective
  have h1 (i q) (hq : ‖q‖ ≤ 15 / 16) : Φ (Knot.stereoInv (ψ i q)) = Knot.stereoInv (φ i q) := by
    rw [hΦψ i q (by linarith), hc1 q hq, one_smul]
  -- a point of the top link away from the inner balls lies in all the links
  have h2 (v w) (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ (link v).carrier)
      (hx' : ∀ i q, ‖q‖ ≤ 15 / 16 → φ i q ≠ x) : x ∈ (link w).carrier := by
    by_cases hb : x ∈ ⋃ i, φ i '' closedBall 0 1
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hb
      have hq1 := mem_closedBall_zero_iff.1 hq
      have hq2 : 15 / 16 ≤ ‖q‖ := by
        by_contra h
        exact hx' i q (not_le.1 h).le rfl
      rw [hs.mem_iff (hφ i) _ hq1, saddleTurn_symm_mem_longArcs_iff _ hq2] at hx ⊢
      exact hx
    · exact ((hout v w).subset ⟨hx, hb⟩).1
  rw [Knot.Link.carrier_toSphere] at hΦL
  rw [Knot.Link.carrier_toSphere]
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    by_cases hb : ∃ i q, ‖q‖ ≤ 1 ∧ ψ i q = x
    · obtain ⟨i, q, hq, rfl⟩ := hb
      rw [hψ.mem_smoothing_iff] at hx
      rw [hΦψ i q (by linarith)]
      refine mem_image_of_mem _
        ((hs.mem_iff (hφ i) _ ((hc3 q (by linarith)).trans (by norm_num))).2 ?_)
      rcases le_total ‖q‖ (15 / 16) with h | h
      · rwa [hc1 q h, one_smul]
      · rw [saddleTurn_symm_mem_longArcs_iff _ (hc2 q h),
          InstantonFloer.CubeExample.isRayPoint_smul (hc0 q)]
        exact (saddleTurn_symm_mem_longArcs_iff _ h).1 hx
    · have hx' : x ∈ L.carrier := by
        refine (mem_smoothing_iff_of_notMem v fun h => hb ?_).1 hx
        obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 h
        exact ⟨i, q, mem_closedBall_zero_iff.1 hq, rfl⟩
      obtain ⟨x', hx₁, he⟩ := hΦL.subset (mem_image_of_mem Φ (mem_image_of_mem Knot.stereoInv hx'))
      rw [← he]
      refine mem_image_of_mem _ (h2 _ v x' (hL ▸ hx₁) ?_)
      rintro i q hq rfl
      rw [← h1 i q hq] at he
      exact hb ⟨i, q, hq.trans (by norm_num), hst (hin he)⟩
  · rintro ⟨x', hx', rfl⟩
    by_cases hb : ∃ i q, ‖q‖ ≤ 15 / 16 ∧ φ i q = x'
    · obtain ⟨i, q, hq, rfl⟩ := hb
      rw [← h1 i q hq]
      refine mem_image_of_mem _ (mem_image_of_mem _ ((hψ.mem_smoothing_iff _ _ _).2 ?_))
      exact (hs.mem_iff (hφ i) _ (hq.trans (by norm_num))).1 hx'
    · have hx₁ : x' ∈ L.carrier := hL ▸ h2 v _ x' hx' fun i q hq he => hb ⟨i, q, hq, he⟩
      obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := hΦL.superset (mem_image_of_mem Knot.stereoInv hx₁)
      refine ⟨_, mem_image_of_mem _ ?_, he⟩
      by_cases hq : ∃ i q, ψ i q = x
      · obtain ⟨i, q, rfl⟩ := hq
        rw [hψ.mem_smoothing_iff]
        have h3 := ((hψ.isCrossingChart i).mem_iff q).1 hx
        have h4 : 15 / 16 ≤ ‖q‖ := by
          by_contra h
          exact hb ⟨i, q, (not_le.1 h).le, hst ((h1 i q (not_le.1 h).le).symm.trans he)⟩
        rw [saddleTurn_symm_mem_longArcs_iff _ h4, ← saddleTurn_symm_mem_longArcs_iff 2 h4]
        exact h3
      · refine (mem_smoothing_iff_of_notMem v fun h => hq ?_).2 hx
        obtain ⟨i, q, -, rfl⟩ := mem_iUnion.1 h
        exact ⟨i, q, rfl⟩

private theorem isCrossingBall (h : P.IsResolutionCube o link φ) (hs : IsStandard link φ)
    (i : P.Crossing) : IsCrossingBall (link fun _ => 2) (φ i) := by
  obtain ⟨D, comp, par, T, hM, hD, hcr, hφ, hdis, hT, hball, hout, hcol⟩ := h
  have hi : InjOn (φ i) (closedBall 0 1) := (hφ i).1.2.2.mono Knot.closedBall_subset_standardBall
  refine ⟨(hφ i).1, (hφ i).2, fun q hq => hs.mem_iff hi _ hq, fun x hx hxc => ?_⟩
  obtain ⟨-, q, hq, rfl⟩ := (hcol i).subset ⟨hx, hxc⟩
  exact ⟨q, mem_closedBall_zero_iff.1 hq, rfl⟩

private theorem vertProj_eq (h : P.IsResolutionCube o link φ) (hs : IsStandard link φ) :
    ∃ (D : PlaneDiagram (n fun _ => 2)) (comp : P.Dart → Fin (n fun _ => 2)) (par : P.Dart → ℝ),
      P.IsMarking o D comp par ∧ D.IsProjectionOf (link fun _ => 2) ∧
        ∀ i, vertProj (φ i 0) = D (comp (i, 0)) (par (i, 0)) := by
  have hcb := isCrossingBall h hs
  obtain ⟨D, comp, par, T, hM, hD, hcr, hφ, hdis, hT, hball, hout, hcol⟩ := h
  refine ⟨D, comp, par, hM, hD, fun i => ?_⟩
  set h₀ := pictureHeight 0
  have hpos : 0 < h₀ := pictureHeight_pos 0
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hmem : h₀ • e ∈ longArcs := (mem_longArcs_iff _).2 (Or.inl ⟨by simp [e], by simp [e, h₀]⟩)
  have hmem' : -h₀ • e ∈ longArcs := (mem_longArcs_iff _).2 (Or.inr ⟨by simp [e], by simp [e, h₀]⟩)
  have hn : ‖h₀ • e‖ ≤ 1 := (norm_le_one_iff_of_mem_longArcs hmem).2 (by simp [e])
  have hn' : ‖-h₀ • e‖ ≤ 1 := (norm_le_one_iff_of_mem_longArcs hmem').2 (by simp [e])
  have hv := ((hφ i).2 0 h₀ hpos).1
  have hv' := ((hφ i).2 (-h₀ • e) h₀ hpos).1
  rw [zero_add] at hv
  rw [neg_smul, neg_add_cancel, ← neg_smul] at hv'
  have hL := ((hcb i).mem_iff _ hn).2 hmem
  obtain ⟨k, s, hks⟩ := mem_iUnion.1 hL
  obtain ⟨k', s', hks'⟩ := mem_iUnion.1 (((hcb i).mem_iff _ hn').2 hmem')
  have hx : vertProj (φ i 0) ∈ D.crossings := by
    refine ⟨k, k', s, s', (hD.1 k s).trans ((congrArg vertProj hks).trans hv),
      (hD.1 k' s').trans ((congrArg vertProj hks').trans hv'.symm), fun hsame => ?_⟩
    have h1 : φ i (h₀ • e) = φ i (-h₀ • e) := hks.symm.trans
      ((PlaneDiagram.link_apply_eq_of_sameParam _ hsame).trans hks')
    have h2 := ((hφ i).2 0 h₀ hpos).2
    have h3 := ((hφ i).2 (-h₀ • e) h₀ hpos).2
    rw [zero_add] at h2
    rw [neg_smul, neg_add_cancel, ← neg_smul] at h3
    exact (h3.trans h2).ne (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h1.symm)
  obtain ⟨j, -, hj⟩ := hM.2.2.2.2.1.surjOn hx
  have hj' : D (comp (j, 0)) (par (j, 0)) = vertProj (φ i 0) := hj
  have hsh := hcr j
  rw [hj', ← hv] at hsh
  obtain ⟨-, hb⟩ := (hcol j).subset ⟨hL, hsh⟩
  by_cases hij : i = j
  · rw [← hj', hij]
  · exact (disjoint_left.1 (hdis hij) (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hn)) hb).elim

/-- The cube `Z` consists of the links of a cube of resolutions beside the Hopf link of the ball
`b`, with its arc.  Its balls agree with those of the crossings near their centres and lie in
them. -/
structure SaddleCube.IsCubeOf (Z : SaddleCube P.numCrossings)
    (link : ∀ v, Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n v))
    (φ : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (b : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop where
  ball_apply (i q) : ‖q‖ ≤ 15 / 16 → Z.ball i q = Knot.stereoInv (φ i q)
  image_ball_subset (i) : Z.ball i '' closedBall 0 2 ⊆ Knot.stereoInv '' (φ i '' closedBall 0 1)
  carrier_link (v) : (Z.link v).link.carrier = (link (cubeIndex v)).toSphere.carrier ∪
    ((range fun θ => b (ballCircle θ)) ∪ (fun w => b (ballDisk w)) '' sphere 0 1)
  image_arc (v) : (Z.link v).arc '' Icc 0 1 = (fun s : ℝ => b (ballDisk s)) '' Icc 0 1

/-- A ball away from the balls of the crossings that misses one link of the cube misses all. -/
private theorem apply_notMem_carrier (h : P.IsResolutionCube o link φ) {v₀ : P.Crossing → ZMod 3}
    (B : HopfBall (link v₀).toSphere)
    (hB : ∀ i, Disjoint (B '' closedBall 0 1) (Knot.stereoInv '' (φ i '' closedBall 0 1)))
    (v : P.Crossing → ZMod 3) {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ 1) :
    B p ∉ (link v).toSphere.carrier := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hout, -⟩ := h
  rw [Knot.Link.carrier_toSphere]
  rintro ⟨x, hx, he⟩
  by_cases hb : x ∈ ⋃ i, φ i '' closedBall 0 1
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hb
    exact disjoint_left.1 (hB i) (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hp)) ⟨x, hi, he⟩
  · obtain ⟨j, s, hjs⟩ := mem_iUnion.1 ((hout _ v₀).subset ⟨hx, hb⟩).1
    refine B.apply_ne hp j s (he.symm.trans ?_)
    rw [← hjs]
    rfl

/-- **The cube of links of a cube of resolutions** beside a Hopf link. -/
theorem exists_isCubeOf (h : P.IsResolutionCube o link φ) (hs : IsStandard link φ)
    {v₀ : P.Crossing → ZMod 3} (B : HopfBall (link v₀).toSphere)
    (hB : ∀ i, Disjoint (B '' closedBall 0 1) (Knot.stereoInv '' (φ i '' closedBall 0 1))) :
    ∃ Z : SaddleCube P.numCrossings, Z.IsCubeOf link φ B ∧ Z.ShowsResolutions P id id := by
  obtain ⟨D, comp, par, hM, hD, h0⟩ := vertProj_eq h hs
  have hcb := isCrossingBall h hs
  obtain ⟨hdis, hφ, hout⟩ : Pairwise (fun i j => Disjoint (φ i '' closedBall 0 1)
      (φ j '' closedBall 0 1)) ∧ (∀ i, InjOn (φ i) (closedBall 0 1)) ∧
      ∀ v w, (link v).carrier \ ⋃ i, φ i '' closedBall 0 1 =
        (link w).carrier \ ⋃ i, φ i '' closedBall 0 1 := by
    obtain ⟨-, -, -, -, -, -, -, h1, h2, -, -, h3, -⟩ := h
    exact ⟨h2, fun i => (h1 i).1.2.2.mono Knot.closedBall_subset_standardBall, h3⟩
  set L := link fun _ => 2 with hL
  obtain ⟨ε, hε, a, haL, hC⟩ := exists_planarCube_addLoop hD hM
  obtain ⟨ψ, hψ, hψ0, hψε, Φ, c, hΦ, hΦL, hΦψ, hc0, hc1, hc2, hc3⟩ :=
    exists_isChartSystem_of_isCrossingBall hD hcb hdis hε
  obtain ⟨haψ, C, rfl, hCv, hCs⟩ := hC ψ hψ (fun i => (hψ0 i).trans (h0 i)) hψε
  obtain ⟨X, hXb, hXl, hXa⟩ := (IsChartSystem.isBallSystem C.isChartSystem).exists_saddleCube
    C.isStrandChart fun i q _ w _ he => disjoint_left.1 (C.disjoint_range i) (mem_range_self _)
      ⟨q, he⟩
  have himage (v) : Φ '' (Knot.stereoInv '' smoothing L C.chart v) = (link v).toSphere.carrier :=
    image_smoothing hψ hs rfl hφ hout hΦL hΦψ hc0 hc1 hc2 hc3 v
  have hin : Function.Injective Φ := Φ.injective
  -- the ball of the Hopf link, before and after it is moved
  have hBL (p : EuclideanSpace ℝ (Fin 3)) (hp : ‖p‖ ≤ 1) : B p ∉ L.toSphere.carrier :=
    apply_notMem_carrier h B hB _ hp
  have hnear (p : EuclideanSpace ℝ (Fin 3)) (hp : ‖p‖ ≤ 1) :
      dist (vertProj (a + p)) (vertProj a) ≤ 1 := by
    have h1 : ‖p‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg p) hp
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
    rw [EuclideanSpace.dist_eq, Real.sqrt_le_one, Fin.sum_univ_two]
    simp only [vertProj, Real.dist_eq, Real.norm_eq_abs, sq_abs] at h1 ⊢
    simp
    nlinarith [sq_nonneg (p 2)]
  let B₂ : HopfBall L :=
    { toFun := fun p => a + p
      contMDiff' := (contDiff_const.add contDiff_id).contMDiff
      mfderiv_injective' := fun p _ => by
        rw [mfderiv_eq_fderiv, fderiv_const_add, fderiv_fun_id]
        exact Function.injective_id
      injOn' := (add_right_injective a).injOn
      apply_ne' := fun p hp j s he => (haL (L j s) (mem_iUnion.2 ⟨j, mem_range_self s⟩)).not_ge
        (he ▸ hnear p hp) }
  let B₀ := B₂.map Knot.stereoInv Knot.contMDiff_stereoInv Knot.stereoInv_injective
    Knot.mfderiv_stereoInv_injective
  let B₁ := B.map Φ.symm Φ.symm.contMDiff Φ.symm.injective fun x =>
    (Φ.symm.mfderivToContinuousLinearEquiv (by simp) x).injective
  set A := Knot.stereoInv '' (L.carrier ∪ ⋃ i, C.chart i '' closedBall 0 2) with hA
  have hAc : IsClosed A := by
    refine (IsCompact.image ?_ Knot.continuous_stereoInv).isClosed
    exact L.isCompact_carrier.union (isCompact_iUnion fun i => (isCompact_closedBall 0 2).image
      (hψ.isCrossingChart i).isOrientedBall.1.continuous)
  obtain ⟨Υ, hΥ, hΥA, hΥU, hΥD, hΥa⟩ := exists_diffeomorph_hopfBall B₀ B₁ hAc
    hψ.isPreconnected_compl (by
      rintro p hp ⟨x, hx, he⟩
      obtain rfl : x = a + p := Knot.stereoInv_injective he
      rcases hx with hx | hx
      · exact (haL _ hx).not_ge (hnear p hp)
      · obtain ⟨i, q, -, hq⟩ := mem_iUnion.1 hx
        exact (haψ i q).not_ge (hq ▸ hnear p hp)) (by
      rintro p hp ⟨x, hx, he⟩
      have he' : Φ (Knot.stereoInv x) = B p := he ▸ Φ.apply_symm_apply _
      rcases hx with hx | hx
      · exact hBL p hp (he' ▸ hΦL.subset (mem_image_of_mem _ (L.carrier_toSphere ▸
          mem_image_of_mem _ hx)))
      · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hx
        have hq' := mem_closedBall_zero_iff.1 hq
        exact disjoint_left.1 (hB i) (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hp))
          ⟨_, mem_image_of_mem _ (mem_closedBall_zero_iff.2 ((hc3 q hq').trans (by norm_num))),
            (hΦψ i q hq').symm.trans he'⟩)
  have hΦΥ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (Υ.trans Φ) := hΦ.comp hΥ (Φ.contMDiff.mdifferentiable (by simp))
        (Υ.contMDiff.mdifferentiable (by simp))
  have hfix (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ L.carrier ∪ ⋃ i, C.chart i '' closedBall 0 2) :
      Υ (Knot.stereoInv x) = Knot.stereoInv x := hΥA _ (mem_image_of_mem _ hx)
  have hsm (v) : smoothing L C.chart v ⊆ L.carrier ∪ ⋃ i, C.chart i '' closedBall 0 2 := by
    rintro x (hx | hx)
    · exact Or.inl hx.1
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hx
      exact Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ (mem_closedBall_zero_iff.2
        (((InstantonFloer.CubeExample.mem_image_innerArcs _ _).1 hq).1.trans (by norm_num)))⟩)
  have hball (i q) (hq : ‖q‖ ≤ 2) : (X.image (Υ.trans Φ) hΦΥ).ball i q =
      Knot.stereoInv (φ i (c q • q)) := by
    refine Eq.trans ?_ (hΦψ i q hq)
    show Φ (Υ (X.ball i q)) = _
    rw [hXb, hfix _ (Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ (mem_closedBall_zero_iff.2 hq)⟩))]
  have hB₁ (p : EuclideanSpace ℝ (Fin 3)) : Φ (B₁ p) = B p := Φ.apply_symm_apply _
  have hcross : crossDisk C.strand '' sphere 0 1 = (fun w => a + ballDisk w) '' sphere 0 1 := by
    rw [image_congr fun w hw => hCs w (mem_sphere_zero_iff_norm.1 hw).le,
      ← image_image (fun w => a + ballDisk w) (starRingEnd ℂ)]
    congr 1
    ext w
    exact ⟨fun ⟨z, hz, hzw⟩ => hzw ▸ by simpa using hz, fun hw => ⟨_, by simpa using hw,
      Complex.conj_conj w⟩⟩
  have hcar (v) : ((X.image (Υ.trans Φ) hΦΥ).link v).link.carrier =
      Υ.trans Φ '' (Knot.stereoInv '' ((C.link (cubeIndex v)).carrier ∪
        crossDisk C.strand '' sphere 0 1)) := by
    refine (ArcLink.carrier_image _ _).trans (congrArg (Υ.trans Φ '' ·) ((hXl v).trans ?_))
    rw [C.carrier_eq]
  refine ⟨X.image (Υ.trans Φ) hΦΥ, ⟨fun i q hq => ?_, fun i => ?_, fun v => ?_, fun v => ?_⟩,
    C, Υ.trans Φ, hΦΥ, fun i q _ => congrArg (Υ.trans Φ) (hXb i q), fun v => hcar v, fun v => ?_⟩
  · rw [hball i q (by linarith), hc1 q hq, one_smul]
  · rintro _ ⟨q, hq, rfl⟩
    have hq' := mem_closedBall_zero_iff.1 hq
    rw [hball i q hq']
    exact mem_image_of_mem _ (mem_image_of_mem _ (mem_closedBall_zero_iff.2
      ((hc3 q hq').trans (by norm_num))))
  · have e1 : Υ.trans Φ '' (Knot.stereoInv '' smoothing L C.chart (cubeIndex v)) =
        (link (cubeIndex v)).toSphere.carrier := by
      refine Eq.trans ?_ (himage (cubeIndex v))
      rw [image_image, image_image]
      exact image_congr fun x hx => congrArg Φ (hfix x (hsm _ hx))
    have e2 : Υ.trans Φ '' (Knot.stereoInv '' range fun θ => a + ballCircle θ) =
        range fun θ => B (ballCircle θ) := by
      have h1 : (Knot.stereoInv '' range fun θ => a + ballCircle θ) =
        range fun θ => B₀ (ballCircle θ) := (range_comp _ _).symm
      have h2 : Υ.trans Φ '' (range fun θ => B₀ (ballCircle θ)) =
          Φ '' (Υ '' range fun θ => B₀ (ballCircle θ)) := image_comp Φ Υ _
      rw [h1, h2, hΥU, ← range_comp]
      exact congrArg range (funext fun θ => hB₁ _)
    have e3 : Υ.trans Φ '' (Knot.stereoInv '' ((fun w => a + ballDisk w) '' sphere 0 1)) =
        (fun w => B (ballDisk w)) '' sphere 0 1 := by
      have h1 : Knot.stereoInv '' ((fun w => a + ballDisk w) '' sphere 0 1) =
        (fun w => B₀ (ballDisk w)) '' sphere 0 1 := image_image _ _ _
      have h2 : Υ.trans Φ '' ((fun w => B₀ (ballDisk w)) '' sphere 0 1) =
          Φ '' (Υ '' ((fun w => B₀ (ballDisk w)) '' sphere 0 1)) := image_comp Φ Υ _
      rw [h1, h2, hΥD, image_image]
      exact image_congr fun w _ => hB₁ _
    refine (hcar v).trans ?_
    rw [hCv, hcross, union_assoc, image_union, image_union, image_union, image_union, e2, e3]
    exact congrArg (· ∪ _) e1
  · refine (ArcLink.image_arc_image _ _ _).trans ?_
    rw [image_image]
    refine image_congr fun s hs => ?_
    have h1 : ‖(s : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact hs.2
    refine (congrArg (fun x => Φ (Υ x)) ((hXa v s).trans (congrArg Knot.stereoInv
      ((hCs _ h1).trans (by rw [Complex.conj_ofReal]))))).trans ?_
    exact (congrArg Φ (hΥa s hs)).trans (hB₁ _)
  · refine (ArcLink.image_arc_image _ _ _).trans ?_
    rw [image_image]
    exact image_congr fun s _ => congrArg (Υ.trans Φ) (hXa _ s)

/-- **The highest link** is that of the diagram beside a Hopf link. -/
theorem SaddleCube.IsCubeOf.exists_diffeomorph (h : P.IsResolutionCube o link φ)
    {v₀ : P.Crossing → ZMod 3} {B₀ : HopfBall (link v₀).toSphere}
    (hB₀ : ∀ i, Disjoint (B₀ '' closedBall 0 1) (Knot.stereoInv '' (φ i '' closedBall 0 1)))
    {Z : SaddleCube P.numCrossings} (hZ : Z.IsCubeOf link φ B₀) {m : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (hK : P.IsDiagramOfSphere o K) (B : HopfBall K) :
    ∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ ∧
      Φ '' (Z.link fun _ => 2).link.carrier = B.arcLink.link.carrier ∧
      Φ '' ((Z.link fun _ => 2).arc '' Icc 0 1) = B.arcLink.arc '' Icc 0 1 := by
  let B₂ : HopfBall (link fun _ => 2).toSphere :=
    { toFun := B₀
      contMDiff' := B₀.contMDiff'
      mfderiv_injective' := B₀.mfderiv_injective'
      injOn' := B₀.injOn'
      apply_ne' := fun p hp j s he => apply_notMem_carrier h B₀ hB₀ (fun _ => 2) hp
        (mem_iUnion.2 ⟨j, s, he.symm⟩) }
  have h₂ : P.IsDiagramOfSphere o (link fun _ => 2).toSphere := by
    obtain ⟨D, comp, par, -, hM, hD, -⟩ := h
    exact ⟨_, .refl _, D, ⟨comp, par, hM⟩, _, .refl _, hD⟩
  obtain ⟨Φ, hΦ, hl, ha⟩ := exists_diffeomorph_hopfBall_of_isDiagramOfSphere h₂ hK B₂ B
  refine ⟨Φ, hΦ, ?_, ?_⟩
  · rw [← hl, carrier_arcLink_hopfBall]
    exact congrArg (Φ '' ·) (hZ.carrier_link _)
  · rw [← ha]
    exact congrArg (Φ '' ·) (hZ.image_arc _)

end FurtherProofs.SingularCube
