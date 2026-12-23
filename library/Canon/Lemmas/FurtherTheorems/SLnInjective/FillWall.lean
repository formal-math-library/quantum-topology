/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FillBottom
import Canon.Lemmas.FurtherTheorems.SLnInjective.LocalWebs
import Canon.Lemmas.FurtherTheorems.SLnInjective.PictureLift

/-!
# The ends of the strands at the port of a boundary edge

## Main results

* `FurtherTheorems.SLnInjective.exists_star_halfPortPicture`: at the boundary of the half-plane the
  picture at a port consists of ends with upward framing.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Skein Skein.WebPicture

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {k : Fin 3} {w : List Bool} {a r : ℝ} {b : Bool}
  {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)}

/-- The differential of the map of the thickened half-plane to the space. -/
theorem mfderiv_toSpace (p : EuclideanHalfSpace 2 × ℝ) (u : EuclideanSpace ℝ (Fin 2) × ℝ) :
    @Eq Space (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) toSpace p u) (toSpaceL u) :=
  congrArg (fun L => L u) (hasMFDerivAt_toSpace p).mfderiv

/-- The differential is injective. -/
theorem injective_toSpaceL : Injective toSpaceL := fun u v h => by
  refine Prod.ext (PiLp.ext fun i => ?_) (congrArg (fun v : Space => v 2) h)
  fin_cases i
  exacts [congrArg (fun v : Space => v 0) h, congrArg (fun v : Space => v 1) h]

/-- Pairs of tangent vectors of the thickened half-plane are pairs of the space. -/
theorem injective_tangentPairMap_toSpace : Injective (tangentPairMap
    (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := 𝓡 3) toSpace) := by
  rintro ⟨p, u, v⟩ ⟨q, u', v'⟩ h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj h
  obtain rfl := injective_toSpace h1
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (eq_of_heq h2)
  exact tangentPair_ext rfl
    (injective_toSpaceL ((mfderiv_toSpace p u).symm.trans (h3.trans (mfderiv_toSpace p u'))))
    (injective_toSpaceL ((mfderiv_toSpace p v).symm.trans (h4.trans (mfderiv_toSpace p v'))))

/-- The strands at a port of the half-plane are those of the space. -/
theorem mem_halfPortPicture_iff :
    x ∈ halfPortPicture k w ↔ tangentPairMap (J' := 𝓡 3) toSpace x ∈ portPicture k w := by
  have h := image_halfPortPicture k w univ
  constructor
  · exact fun hx => (h.subset ⟨x, ⟨hx, mem_univ _⟩, rfl⟩).1
  · intro hx
    obtain ⟨y, hy, he⟩ := h.superset ⟨hx, x.1, mem_univ _, rfl⟩
    exact injective_tangentPairMap_toSpace he ▸ hy.1

/-- A strand at the place `a` of the boundary of the half-plane, which leaves it if `b`. -/
def wallArm (a : ℝ) (b : Bool) :
    ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ) :=
  halfCurve (fun r => endTime (!b) + dirSign b * r) (fun _ => a) fun _ => 0

/-- The distance from the boundary. -/
theorem wallArm_mem (b : Bool) (hr : r ∈ Icc (0 : ℝ) 1) :
    endTime (!b) + dirSign b * r ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp only [endTime, dirSign, cond_true, cond_false, Bool.not_true, Bool.not_false] <;>
    constructor <;> linarith [hr.1, hr.2]

/-- The velocity of the strand. -/
theorem curveVelocity_wallArm (a : ℝ) (b : Bool) (hr : r ∈ Icc (0 : ℝ) 1) :
    @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (curveVelocity (wallArm a b) (Icc 0 1) r)
      (!₂[dirSign b, 0], 0) := by
  have h : HasDerivAt (fun r : ℝ => endTime (!b) + dirSign b * r) (dirSign b) r := by
    simpa using ((hasDerivAt_id r).const_mul (dirSign b)).const_add (endTime (!b))
  exact curveVelocity_halfCurve (uniqueDiffOn_Icc_zero_one r hr) hr h.hasDerivWithinAt
    (hasDerivWithinAt_const r _ a) (hasDerivWithinAt_const r _ 0) fun u hu => (wallArm_mem b hu).1

/-- The oriented framed points of the strand. -/
theorem mem_framedPointsAt_wallArm (hr : r ∈ Icc (0 : ℝ) 1) :
    x ∈ framedPointsAt (wallArm a b) (Icc 0 1) r ↔ tangentPairMap (J' := 𝓡 3) toSpace x ∈
      graphRay (fun _ => a) b (endTime (!b) + dirSign b * r) := by
  have hv := curveVelocity_wallArm a b hr
  have hL1 : toSpaceL (!₂[dirSign b, 0], 0) =
      dirSign b • !₂[1, deriv (fun _ : ℝ => a) (endTime (!b) + dirSign b * r), 0] := by
    ext i
    fin_cases i <;> simp [toSpaceL]
  have hL2 : toSpaceL (0, 1) = upVector := by
    ext i
    fin_cases i <;> simp [toSpaceL]
  have key : ∀ α β c : ℝ, tangentPairMap (J' := 𝓡 3) toSpace
      ⟨(wallArm a b r).proj, α • curveVelocity (wallArm a b) (Icc 0 1) r,
        β • (wallArm a b r).2 + c • curveVelocity (wallArm a b) (Icc 0 1) r⟩ =
      ⟨!₂[endTime (!b) + dirSign b * r, a, 0],
        α • dirSign b • !₂[1, deriv (fun _ : ℝ => a) (endTime (!b) + dirSign b * r), 0],
        β • upVector +
          c • dirSign b • !₂[1, deriv (fun _ : ℝ => a) (endTime (!b) + dirSign b * r), 0]⟩ :=
      fun α β c => by
    have hv' := (congrArg toSpaceL hv).trans hL1
    refine tangentPair_ext ?_ ((mfderiv_toSpace _ _).trans ?_) ((mfderiv_toSpace _ _).trans ?_)
    · show !₂[(halfPoint (endTime (!b) + dirSign b * r) a).1 0,
        (halfPoint (endTime (!b) + dirSign b * r) a).1 1, 0] = _
      rw [coe_halfPoint (wallArm_mem b hr).1 a]
      rfl
    · exact (toSpaceL.map_smul α _).trans (congrArg (α • ·) hv')
    · exact (toSpaceL.map_add _ _).trans (congrArg₂ (· + ·)
        ((toSpaceL.map_smul β _).trans (congrArg (β • ·) hL2))
        ((toSpaceL.map_smul c _).trans (congrArg (c • ·) hv')))
  constructor
  · rintro ⟨α, β, c, hα, hβ, rfl⟩
    exact ⟨α, β, c, hα, hβ, key α β c⟩
  · rintro ⟨α, β, c, hα, hβ, h⟩
    exact ⟨α, β, c, hα, hβ, injective_tangentPairMap_toSpace (h.trans (key α β c).symm)⟩

/-- The strand is regular. -/
theorem isRegularCurve_wallArm (a : ℝ) (b : Bool) :
    IsRegularCurve (wallArm a b) (Icc (0 : ℝ) 1) := by
  have h : ContDiff ℝ ∞ fun r : ℝ => endTime (!b) + dirSign b * r := by fun_prop
  refine ⟨contMDiffOn_halfCurve h.contDiffOn contDiffOn_const contDiffOn_const fun r hr =>
    (wallArm_mem b hr).1, continuousOn_halfCurve h.continuous.continuousOn continuousOn_const
      continuousOn_const, fun r hr => ?_⟩
  have hv := curveVelocity_wallArm a b hr
  have key : ∀ v u : EuclideanSpace ℝ (Fin 2) × ℝ, v = (!₂[dirSign b, 0], 0) → u = (0, 1) →
      LinearIndependent ℝ ![v, u] := by
    rintro _ _ rfl rfl
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) × ℝ => v.1 0) hst
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) × ℝ => v.2) hst
    simp at h1 h2
    refine ⟨h1.resolve_right fun h => ?_, h2⟩
    have := dirSign_mul_self b
    rw [h] at this
    norm_num at this
  exact key _ _ hv rfl

/-- **At the boundary of the half-plane the picture at a port consists of ends** with upward
framing. -/
theorem exists_star_halfPortPicture (hx : x ∈ halfPortPicture k w) (h0 : x.1.1.1 0 = 0) :
    ∃ s : Star (halfPortPicture k w) x.1, s.IsWallEnd := by
  rw [mem_halfPortPicture_iff, mem_portPicture_iff_graph] at hx
  obtain ⟨j, hj⟩ := hx
  set a := strandPlace k w.length j
  have hp : toSpace x.1 = !₂[0, a, 0] := by
    have h1 : toSpace x.1 = !₂[x.1.1.1 0, a, 0] := fst_of_mem_graphRay hj
    rwa [h0] at h1
  clear hj
  have hs : ∀ r, dirSign (w.get j) * (dirSign (w.get j) * r) = r := fun r => by
    rw [← mul_assoc, dirSign_mul_self, one_mul]
  have hend : endTime (!w.get j) + dirSign (w.get j) * endTime (!w.get j) = 0 := by
    cases w.get j <;> simp [endTime, dirSign]
  have hproj : ∀ r ∈ Icc (0 : ℝ) 1, toSpace (wallArm a (w.get j) r).proj =
      !₂[endTime (!w.get j) + dirSign (w.get j) * r, a, 0] := fun r hr => by
    show !₂[(halfPoint _ a).1 0, (halfPoint _ a).1 1, 0] = _
    rw [coe_halfPoint (wallArm_mem _ hr).1 a]
    rfl
  refine ⟨{
    num := 1
    side := fun _ => !w.get j
    arm := fun _ => wallArm a (w.get j)
    regular := fun _ => isRegularCurve_wallArm a _
    proj_end := fun _ => injective_toSpace (by rw [hproj _ (endTime_mem_Icc _), hend, hp])
    arm_end := fun _ _ => rfl
    embedded := fun i i' r hr r' hr' he => Or.inl ⟨Subsingleton.elim i i', ?_⟩
    near := ?_ }, rfl, fun _ => ⟨1, one_pos, rfl⟩⟩
  · have h1 := congrArg (fun v : Space => v 0) ((hproj r hr).symm.trans
      ((congrArg toSpace he).trans (hproj r' hr')))
    have h2 := congrArg (dirSign (w.get j) * ·) (add_left_cancel h1)
    simpa only [hs] using h2
  · have hc : ∀ i, Continuous fun q : EuclideanHalfSpace 2 × ℝ => toSpace q i := fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
          (continuous_subtype_val.comp continuous_fst)
      · exact (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
          (continuous_subtype_val.comp continuous_fst)
      · exact continuous_snd
    have h1 : ∀ j' ≠ j, ∀ᶠ q in 𝓝 x.1, toSpace q 1 ≠ strandPlace k w.length j' := fun j' hj =>
      (hc 1).continuousAt.eventually_ne (by
        rw [hp]
        exact fun h => hj (strandPlace_injective k _ h).symm)
    have h2 : ∀ᶠ q in 𝓝 x.1, toSpace q 0 < 1 :=
      (hc 0).continuousAt.eventually_lt continuousAt_const (by
        rw [hp]
        exact one_pos)
    filter_upwards [eventually_all.2 fun j' => eventually_imp_distrib_left.2 (h1 j'), h2]
      with q hq1 hq2
    rintro y rfl
    rw [mem_halfPortPicture_iff, mem_portPicture_iff_graph, iUnion_const, framedPoints_eq_iUnion]
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨j', h⟩
      obtain rfl : j' = j := by_contra fun hj => hq1 j' hj (by
        have h3 := congrArg (fun v : Space => v 1) (fst_of_mem_graphRay h)
        exact h3)
      have h3 : 0 ≤ toSpace y.1 0 := y.1.1.2
      have h4 : dirSign (w.get j') * (toSpace y.1 0 - endTime (!w.get j')) ∈ Icc (0 : ℝ) 1 := by
        cases w.get j' <;> simp only [endTime, dirSign, cond_true, cond_false, Bool.not_true,
          Bool.not_false] <;> constructor <;> linarith
      refine ⟨_, h4, (mem_framedPointsAt_wallArm h4).2 ?_⟩
      rwa [hs, add_sub_cancel]
    · rintro ⟨r, hr, h⟩
      have h3 := (mem_framedPointsAt_wallArm hr).1 h
      refine ⟨j, ?_⟩
      have h4 : (tangentPairMap (J' := 𝓡 3) toSpace y).1 0 =
          endTime (!w.get j) + dirSign (w.get j) * r :=
        congrArg (fun v : Space => v 0) (fst_of_mem_graphRay h3)
      rwa [h4]

section Image

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S']
  [ChartedSpace H' S'] [IsManifold I' ∞ S'] [T2Space S]
  {A : Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))} {p : S × ℝ} {φ : S × ℝ → S' × ℝ}
  {U : Set (S × ℝ)}

/-- The image of an end on a wall under a chart which keeps the upward vector. -/
theorem Star.IsWallEnd.exists_image {s : Star A p} (hs : s.IsWallEnd)
    (h : IsOpenChart (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) φ U) (hp : p ∈ U)
    (hv : @Eq (E' × ℝ) (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) φ p ((0 : E), (1 : ℝ))) (0, 1))
    {B : Set (TangentPair (I'.prod 𝓘(ℝ, ℝ)) (S' × ℝ))}
    (hB : AgreeNear B (tangentPairMap φ '' (A ∩ pairsOver U)) (φ p)) :
    ∃ s' : Star B (φ p), s'.IsWallEnd := by
  obtain ⟨δ, h0, h1, hU⟩ := s.exists_shrink (h.isOpen.mem_nhds hp)
  refine ⟨((s.shrink h0 h1).image h hp hU).congr hB.symm, hs.num_eq, fun k => ?_⟩
  obtain ⟨r, hr, he⟩ := hs.vertical k
  refine ⟨r, hr, ?_⟩
  set L : S × ℝ → E × ℝ →L[ℝ] E' × ℝ := fun q =>
    mfderiv (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) φ q with hL
  have h2 : ((s.shrink h0 h1).image h hp hU).framing k = L p ((s.shrink h0 h1).framing k) :=
    congrArg (fun q => L q ((s.shrink h0 h1).framing k)) ((s.shrink h0 h1).proj_end k)
  have h3 : L p (0, r) = (0, r) := by
    have h4 : ((0 : E), r) = r • ((0 : E), (1 : ℝ)) := by simp
    rw [h4, map_smul]
    refine (congrArg (r • ·) hv).trans ?_
    simp
  exact h2.trans ((congrArg (L p) ((s.framing_shrink h0 h1 k).trans he)).trans h3)

end Image

/-- The coordinates at the port of a boundary edge keep the upward vector. -/
theorem mfderiv_halfThickChart_up {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {c : EuclideanSpace ℝ (Fin 2) → S} {ε : Fin 3 → ℝ}
    {p : EuclideanHalfSpace 2 × ℝ}
    (h : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (halfThickChart c ε) p) :
    @Eq (EuclideanSpace ℝ (Fin 2) × ℝ)
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (halfThickChart c ε) p
        ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))) (0, 1) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun s : ℝ => (p.1, s)) p.2
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const p.1 p.2).prodMk (hasMFDerivAt_id p.2)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (halfThickChart c ε ∘ fun s : ℝ => (p.1, s)) p.2
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const (c p.1.1) p.2).prodMk
      ((hasFDerivAt_id p.2).add_const (heightTilt ε (p.1.1 1))).hasMFDerivAt
  have h3 := (h.hasMFDerivAt.comp p.2 h1).mfderiv.symm.trans h2.mfderiv
  exact congr($h3 (1 : ℝ))

end FurtherTheorems.SLnInjective
