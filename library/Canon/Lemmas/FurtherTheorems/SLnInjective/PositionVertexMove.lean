/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionVertexStar
import Canon.Lemmas.Skein.SLnCut.SweepBend
import Canon.Lemmas.Skein.SLnCut.VertexFrames

/-!
# Moving the edges at a vertex

Near a vertex the edges of a web can be replaced by straight lines, in given coordinates, with
velocities and a framing near those of the edges.  This is an isotopy which changes nothing
outside a given neighbourhood of the vertex.

## Main definitions

* `FurtherTheorems.SLnInjective.endCurve`, `endField`: an edge near one of its ends, in coordinates.
* `FurtherTheorems.SLnInjective.HasStar`: the framing and the velocities at a vertex.
* `FurtherTheorems.SLnInjective.IsLinearAt`: the edges are straight lines near a vertex.
* `FurtherTheorems.SLnInjective.IsEdgeMove`: isotopies which change the edges in a given set.

## Main results

* `FurtherTheorems.SLnInjective.exists_isEdgeMove`: small changes of the velocities and the framing.
* `FurtherTheorems.SLnInjective.exists_isEdgeMove_path`: changes along a path.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Bundle

universe u

noncomputable section

namespace FurtherTheorems.SLnInjective

open Skein Skein.SLnCut Skein.KRel Skein.Fibred Skein.WallTangle Skein.WebPicture

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {n nC nE : ℕ}

/-- An edge near its end `y` in the coordinates `ψ`, at the time measured from the end. -/
def endCurve (ψ : Coords → S × ℝ)
    (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (y : Fin nE × Bool) (u : ℝ) :
    Coords :=
  fibreInv ψ (e y.1 (depth y.2 u)).proj

/-- The framing of an edge near its end `y` in the coordinates `ψ`, at the time measured from the
end. -/
def endField (ψ : Coords → S × ℝ)
    (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (y : Fin nE × Bool) (u : ℝ) :
    Coords :=
  fibreCoord ψ (e y.1 (depth y.2 u)).proj (e y.1 (depth y.2 u)).2

/-- The ends at the point with the coordinates `q` are those in `Y`, and there the framing has the
coordinates `F` and the edges leave with the velocities `v`. -/
structure HasStar (ψ : Coords → S × ℝ) (q : Coords)
    (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (Y : Set (Fin nE × Bool))
    (F : Coords) (v : Fin nE × Bool → Coords) : Prop where
  /-- The ends. -/
  endsAt_eq : endsAt e (ψ q) = Y
  /-- The framing. -/
  framing : ∀ y ∈ Y, endField ψ e y 0 = F
  /-- The velocities. -/
  velocity : ∀ y ∈ Y, HasDerivWithinAt (endCurve ψ e y) (v y) (Icc 0 1) 0

/-- The ends at the point with the coordinates `q` are those in `Y`, and near it the edges are
straight lines with the velocities `v` and the constant framing `F`, in coordinates. -/
def IsLinearAt (ψ : Coords → S × ℝ) (q : Coords)
    (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (Y : Set (Fin nE × Bool))
    (F : Coords) (v : Fin nE × Bool → Coords) : Prop :=
  endsAt e (ψ q) = Y ∧ ∃ r > 0, ∀ y ∈ Y, ∀ u ∈ Icc 0 r,
    e y.1 (depth y.2 u) = coordFrame ψ (q + u • v y) F

/-- At the time `0` measured from an end the edge is at the end. -/
theorem depth_zero (b : Bool) : depth b 0 = endTime b := by
  rw [depth_eq_add, mul_zero, add_zero]

variable [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {q F G : Coords} {v w : Fin nE × Bool → Coords} {Y : Set (Fin nE × Bool)}

/-- Straight lines leave the vertex with their velocities. -/
theorem IsLinearAt.hasStar (hψ : IsWallChart o A ch ψ) (h : IsLinearAt ψ q e Y F v) :
    HasStar ψ q e Y F v := by
  obtain ⟨hY, r, hr, hlin⟩ := h
  have hF := hψ.isFibreChart
  have hcurve : ∀ y ∈ Y, ∀ u ∈ Icc 0 r, endCurve ψ e y u = q + u • v y := fun y hy u hu => by
    rw [endCurve, hlin y hy u hu]
    exact hF.fibreInv_apply _
  refine ⟨hY, fun y hy => ?_, fun y hy => ?_⟩
  · rw [endField, hlin y hy 0 ⟨le_rfl, hr.le⟩]
    exact fibreCoord_coordFrame hF _ _
  · have hd : HasDerivWithinAt (fun u : ℝ => q + u • v y) (v y) (Icc 0 1) 0 :=
      ((hasDerivWithinAt_id (0 : ℝ) _).smul_const (v y)).const_add q |>.congr_deriv (one_smul ℝ _)
    refine hd.congr_of_eventuallyEq ?_ (hcurve y hy 0 ⟨le_rfl, hr.le⟩)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with u hu hur
    exact hcurve y hy u ⟨hu.1, le_of_lt hur⟩

/-- **The edges near a vertex.**  Up to a small time the edges are curves with velocities and
framings near those at the vertex. -/
theorem HasStar.exists_isStar (hψ : IsWallChart o A ch ψ) (hp : IsWebParam n c e)
    (h : HasStar ψ q e Y F v) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ρ < 1 / 2 ∧ IsStar Y q F v ε ρ (endCurve ψ e) (endField ψ e) ∧
      ∀ y ∈ Y, ∀ u ∈ Ico 0 ρ, (e y.1 (depth y.2 u)).proj ∈ range ψ := by
  have hF := hψ.isFibreChart
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hmaps : ∀ b, MapsTo (depth b) (Icc (0 : ℝ) 1) (Icc 0 1) := fun b u hu => depth_mem hu
  have hpt : ∀ y ∈ Y, (e y.1 (depth y.2 0)).proj = ψ q := fun y hy => by
    rw [depth_zero]
    exact (h.endsAt_eq.ge hy : y ∈ endsAt e (ψ q))
  have hcont : ∀ y : Fin nE × Bool, ContinuousOn (fun u => e y.1 (depth y.2 u)) (Icc 0 1) :=
    fun y => (hp.2.1 y.1).1.2.1.comp (contDiff_depth y.2).continuous.continuousOn (hmaps y.2)
  have hreg : ∀ (y : Fin nE × Bool), ∀ u ∈ Icc (0 : ℝ) 1, (e y.1 (depth y.2 u)).proj ∈ range ψ →
      ContDiffWithinAt ℝ ∞ (endCurve ψ e y) (Icc 0 1) u ∧
      ContinuousWithinAt (endField ψ e y) (Icc 0 1) u := fun y u hu hr => by
    refine ⟨?_, continuousWithinAt_fibreCoord hF (P := fun r => (e y.1 (depth y.2 r)).proj)
      (g := fun r => (e y.1 (depth y.2 r)).2) (hcont y u hu) hr⟩
    refine ContDiffWithinAt.comp u ?_ (contDiff_depth y.2).contDiffWithinAt (hmaps y.2)
      (g := fun t => fibreInv ψ (e y.1 t).proj)
    exact ((hF.contMDiffAt_fibreInv hr).comp_contMDiffWithinAt (depth y.2 u)
      ((hp.2.1 y.1).1.1 _ (depth_mem hu))).contDiffWithinAt
  -- the times in the chart
  have hev : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] 0, ∀ y ∈ Y, (e y.1 (depth y.2 u)).proj ∈ range ψ := by
    refine eventually_all.2 fun y => eventually_imp_distrib_left.2 fun hy => ?_
    exact ((FiberBundle.continuous_proj _ _).continuousAt.comp_continuousWithinAt
      (hcont y 0 h01)).preimage_mem_nhdsWithin (hF.isOpen_range.mem_nhds (by
        rw [Function.comp_apply, hpt y hy]; exact mem_range_self q))
  obtain ⟨r₁, hr₁, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set ρ₁ := min (1 / 4) r₁
  have hρ₁ : 0 < ρ₁ := lt_min (by norm_num) hr₁
  have hsub : Ico 0 ρ₁ ⊆ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨hu.1, by linarith [hu.2, min_le_left (1 / 4) r₁]⟩
  have hin : ∀ u ∈ Ico 0 ρ₁, ∀ y ∈ Y, (e y.1 (depth y.2 u)).proj ∈ range ψ := fun u hu =>
    hball ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
              exact hu.2.trans_le (min_le_right _ _), hsub hu⟩
  have h0 : (0 : ℝ) ∈ Ico 0 ρ₁ := ⟨le_rfl, hρ₁⟩
  have hsm : ∀ y ∈ Y, ContDiffOn ℝ ∞ (endCurve ψ e y) (Ico 0 ρ₁) := fun y hy u hu =>
    ((hreg y u (hsub hu) (hin u hu y hy)).1).mono hsub
  have hfr : ∀ y ∈ Y, ContinuousOn (endField ψ e y) (Ico 0 ρ₁) := fun y hy u hu =>
    ((hreg y u (hsub hu) (hin u hu y hy)).2).mono hsub
  -- the times at which the velocities and framings are near those at the vertex
  have hev' : ∀ᶠ u in 𝓝[Ico 0 ρ₁] (0 : ℝ), ∀ y ∈ Y,
      ‖derivWithin (endCurve ψ e y) (Ico 0 ρ₁) u - v y‖ ≤ ε ∧ ‖endField ψ e y u - F‖ ≤ ε := by
    refine eventually_all.2 fun y => eventually_imp_distrib_left.2 fun hy => ?_
    have h1 := (hsm y hy).continuousOn_derivWithin (uniqueDiffOn_Ico 0 ρ₁) (by simp) 0 h0
    have h2 := hfr y hy 0 h0
    rw [ContinuousWithinAt, ((h.velocity y hy).mono hsub).derivWithin (uniqueDiffOn_Ico 0 ρ₁ 0 h0)]
      at h1
    rw [ContinuousWithinAt, h.framing y hy] at h2
    filter_upwards [h1.eventually (Metric.closedBall_mem_nhds _ hε),
      h2.eventually (Metric.closedBall_mem_nhds _ hε)] with u hu hu'
    exact ⟨by rwa [dist_eq_norm] at hu, by rwa [dist_eq_norm] at hu'⟩
  obtain ⟨r₂, hr₂, hball'⟩ := Metric.mem_nhdsWithin_iff.1 hev'
  set ρ := min ρ₁ r₂
  have hρ : 0 < ρ := lt_min hρ₁ hr₂
  have hρρ : Ico 0 ρ ⊆ Ico 0 ρ₁ := Ico_subset_Ico_right (min_le_left _ _)
  have hnear : ∀ u ∈ Ico 0 ρ, ∀ y ∈ Y,
      ‖derivWithin (endCurve ψ e y) (Ico 0 ρ₁) u - v y‖ ≤ ε ∧ ‖endField ψ e y u - F‖ ≤ ε :=
    fun u hu => hball' ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
                           exact hu.2.trans_le (min_le_right _ _), hρρ hu⟩
  refine ⟨ρ, hρ, ?_, ⟨fun y hy => (hsm y hy).mono hρρ, fun y hy => (hfr y hy).mono hρρ,
    fun y hy => ?_, fun y hy z hz => (h.framing y hy).trans (h.framing z hz).symm,
    fun y hy u hu => ?_, fun y hy u hu => (hnear u hu y hy).2⟩,
    fun y hy u hu => hin u (hρρ hu) y hy⟩
  · have := (min_le_left ρ₁ r₂).trans (min_le_left (1 / 4) r₁)
    exact this.trans_lt (by norm_num)
  · rw [endCurve, hpt y hy, hF.fibreInv_apply]
  · have hd := (((hsm y hy).differentiableOn (by simp) u (hρρ hu)).hasDerivWithinAt.mono hρρ)
    rw [hd.derivWithin (uniqueDiffOn_Ico 0 ρ u hu)]
    exact (hnear u hu y hy).1

/-- The framed curves `Γ`, `Φ` given in coordinates and in the time measured from the ends `b`. -/
def starPatch (ψ : Coords → S × ℝ) (b : Bool) (Γ Φ : Fin nE × Bool → ℝ → Coords) (j : Fin nE)
    (t : ℝ) : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  coordFrame ψ (Γ (j, b) (depth b t)) (Φ (j, b) (depth b t))

variable {b : Bool} {η ρ R : ℝ} {N : Set (S × ℝ)} {Γ Φ : Fin nE × Bool → ℝ → Coords}

/-- **Curves near a configuration can be put into a web** at a vertex, if they agree with the edges
from the time `R` on. -/
theorem IsStar.isVertexPatch (hψ : IsWallChart o A ch ψ) (h : IsStar Y q F v η ρ Γ Φ)
    (hgen : IsGeneral Y F v η) (hη : 0 ≤ η) (hρ : ρ ≤ 1) (hR : R ∈ Ioo 0 ρ)
    (hY : ∀ j, (endFrame e (j, b)).proj = ψ q → (j, b) ∈ Y)
    (hout : ∀ y ∈ Y, ∀ u ∈ Ico 0 ρ, R ≤ u →
      coordFrame ψ (Γ y u) (Φ y u) = e y.1 (depth y.2 u))
    (hin : ∀ y ∈ Y, ∀ u ∈ Ico 0 R, ψ (Γ y u) ∈ N) :
    IsVertexPatch e (ψ q) b ρ R N (starPatch ψ b Γ Φ) := by
  have hF := hψ.isFibreChart
  have h0 : endTime b ∈ endTimes b ρ :=
    ⟨endTime_mem_Icc b, show depth b (endTime b) < ρ by
      rw [depth_endTime]; exact hR.1.trans hR.2⟩
  have hsm : ∀ y ∈ Y, ContDiffOn ℝ ∞ (fun r => Γ y (depth b r)) (endTimes b ρ) := fun y hy =>
    (h.contDiffOn y hy).comp (contDiff_depth b).contDiffOn fun r hr => depth_mem_Ico hr
  have hder : ∀ y ∈ Y, ∀ t ∈ endTimes b ρ,
      derivWithin (fun r => Γ y (depth b r)) (endTimes b ρ) t =
        endSign b • derivWithin (Γ y) (Ico 0 ρ) (depth b t) := fun y hy t ht =>
    ((h.hasDerivWithinAt hy (depth_mem_Ico ht)).scomp t
      (hasDerivAt_depth_endSign b t).hasDerivWithinAt fun r hr => depth_mem_Ico hr).derivWithin
      (uniqueDiffOn_endTimes hρ t ht)
  refine ⟨hR.2, hR.1, fun j hj => ?_, fun j hj t ht htR => ?_, fun j hj t ht htR => ?_,
    fun j j' hj hj' t ht t' ht' he => ?_, fun j j' hj hj' => ?_,
    fun j j' hj hj' hne x r hx he => ?_⟩
  · refine isFramedCurve_coordFrame_within hψ (uniqueDiffOn_endTimes hρ) (hsm _ (hY j hj))
      ((h.continuousOn _ (hY j hj)).comp (contDiff_depth b).continuous.continuousOn
        fun r hr => depth_mem_Ico hr) fun t ht => ?_
    rw [hder _ (hY j hj) t ht]
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    rw [smul_smul] at hxy
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1
      (h.linearIndependent hgen hη (hY j hj) (depth_mem_Ico ht)) _ _ hxy
    exact ⟨(mul_eq_zero.1 h1).resolve_right (endSign_ne_zero b), h2⟩
  · have h1 := hout _ (hY j hj) _ (depth_mem_Ico ht) htR
    rw [depth_depth] at h1
    exact h1
  · exact hin _ (hY j hj) _ ⟨(depth_mem ht.1).1, htR⟩
  · rcases h.eq_or_eq_zero hgen hη (hY j hj) (hY j' hj') (depth_mem_Ico ht) (depth_mem_Ico ht')
      (hF.injective he) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨congrArg Prod.fst h1, depth_injective b h2⟩
    · exact .inr ⟨depth_injective b (h1.trans (depth_endTime b).symm),
        depth_injective b (h2.trans (depth_endTime b).symm)⟩
  · simp only [starPatch, depth_endTime, h.apply_zero _ (hY j hj), h.apply_zero _ (hY j' hj'),
      h.framing_zero _ (hY j hj) _ (hY j' hj')]
  · have hvel : ∀ k, (k, b) ∈ Y → @Eq (EuclideanSpace ℝ (Fin 2) × ℝ)
        (curveVelocity (starPatch ψ b Γ Φ k) (endTimes b ρ) (endTime b))
        (fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q
          (endSign b • derivWithin (Γ (k, b)) (Ico 0 ρ) 0)) := fun k hk => by
      have h1 := curveVelocity_coordFrame_within hF (φ := fun r => Φ (k, b) (depth b r))
        (uniqueDiffOn_endTimes hρ _ h0) (((hsm _ hk).differentiableOn (by simp)) _ h0)
      rw [hder _ hk _ h0, depth_endTime, h.apply_zero _ hk] at h1
      exact h1
    have hfr : @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (starPatch ψ b Γ Φ j' (endTime b)).2
        (fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q (Φ (j', b) 0)) := by
      rw [← h.apply_zero _ (hY j' hj'), ← depth_endTime b]
      rfl
    rw [hvel j (hY j hj), hvel j' (hY j' hj'), hfr] at he
    have h1 : fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q
          (endSign b • derivWithin (Γ (j, b)) (Ico 0 ρ) 0) =
        fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q
          (x • (endSign b • derivWithin (Γ (j', b)) (Ico 0 ρ) 0) + r • Φ (j', b) 0) :=
      he.trans (((map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ x _) (map_smul _ r _))).symm)
    have h2 := congrArg (fun w => fibreCoord (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ (ψ q) w) h1
    simp only [fibreVec, fibreCoord_mfderiv hF] at h2
    refine (h.isVertexConfig_zero hgen (hY j' hj') (hR.1.trans hR.2)).ne_smul_add (hY j' hj')
      (hY j hj) (fun hjj => hne (congrArg Prod.fst hjj)) hx (r := (endSign b)⁻¹ * r) ?_
    have h3 := congrArg ((endSign b)⁻¹ • ·) h2
    simp only [smul_add, smul_smul, inv_mul_cancel₀ (endSign_ne_zero b), one_smul] at h3
    rw [h3, show (endSign b)⁻¹ * (x * endSign b) = x by field_simp [endSign_ne_zero b]]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Where edges are not over `O` and agree near the time with others, these have the same framed
points. -/
theorem webFrames_diff_subset {O : Set (S × ℝ)}
    {e' : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (h : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e' j t).proj ∈ O ∨ e' j =ᶠ[𝓝 t] e j) :
    webFrames c e' \ pairsOver O ⊆ webFrames c e \ pairsOver O := by
  rintro x ⟨hx | hx, hxO⟩
  · exact ⟨.inl hx, hxO⟩
  obtain ⟨j, t, ht, α, β, δ, hα, hβ, rfl⟩ := mem_iUnion.1 hx
  rcases h j t ht with hO | heq
  · exact absurd hO hxO
  have hv := curveVelocity_congr_nhds (s := Icc (0 : ℝ) 1) heq
  refine ⟨.inr (mem_iUnion.2 ⟨j, t, ht, α, β, δ, hα, hβ, tangentPair_ext
    (congrArg TotalSpace.proj heq.self_of_nhds) (congrArg (α • · : ModelVec → ModelVec) hv) ?_⟩),
    hxO⟩
  exact congrArg₂ (fun x y : ModelVec => β • x + δ • y)
    (congrArg (fun z : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) => (z.2 : ModelVec))
      heq.self_of_nhds) hv

/-- The edges `e'` come from the edges `e` of a web by an isotopy, and outside `O` nothing has
changed, nor have the vertices and the states. -/
structure IsEdgeMove (n : ℕ) (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (O : Set (S × ℝ)) (e e' : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    Prop where
  /-- The edges form a web. -/
  isWebParam : IsWebParam n c e'
  /-- The webs are isotopic. -/
  isotopic : ∀ (s : Fin nE → Bool → Fin n) (W W' : FramedWeb (𝓡∂ 2) S n),
    W.frames = webFrames c e → W.vertices = webVertices e → W.states = webStates e s →
    W'.frames = webFrames c e' → W'.vertices = webVertices e' → W'.states = webStates e' s →
    W.Isotopic W'
  /-- The framed points outside the set. -/
  webFrames_eq : webFrames c e' \ pairsOver O = webFrames c e \ pairsOver O
  /-- The vertices. -/
  webVertices_eq : webVertices e' = webVertices e
  /-- The states. -/
  webStates_eq : ∀ s : Fin nE → Bool → Fin n, webStates e' s = webStates e s

/-- Two moves compose. -/
theorem IsEdgeMove.trans {O : Set (S × ℝ)}
    {e' e'' : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (h : IsEdgeMove n c O e e') (h' : IsEdgeMove n c O e' e'') : IsEdgeMove n c O e e'' :=
  ⟨h'.isWebParam, fun s W W'' h1 h2 h3 h4 h5 h6 =>
    have W' : {W : FramedWeb (𝓡∂ 2) S n // W.frames = webFrames c e' ∧
        W.vertices = webVertices e' ∧ W.states = webStates e' s} :=
      ⟨⟨_, _, _, nC, nE, c, e', s, h.isWebParam, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    .trans _ _ _ (h.isotopic s W W'.1 h1 h2 h3 W'.2.1 W'.2.2.1 W'.2.2.2)
      (h'.isotopic s W'.1 W'' W'.2.1 W'.2.2.1 W'.2.2.2 h4 h5 h6),
    h'.webFrames_eq.trans h.webFrames_eq, h'.webVertices_eq.trans h.webVertices_eq,
    fun s => (h'.webStates_eq s).trans (h.webStates_eq s)⟩

/-- **Small changes of the velocities and the framing at a vertex.**  Around a configuration in
general position the edges at a vertex can be made straight near it, with any velocities and
framing, by isotopies near the vertex. -/
theorem exists_isEdgeMove [T2Space S] (hψ : IsWallChart o A ch ψ) {x : Fin nE × Bool} (hx : x ∈ Y)
    {F₀ : Coords} {v₀ : Fin nE × Bool → Coords} (h₀ : IsVertexConfig Y F₀ v₀) :
    ∃ δ > 0, ∀ (F G : Coords) (v w : Fin nE × Bool → Coords), ‖F - F₀‖ ≤ δ → ‖G - F₀‖ ≤ δ →
      (∀ y ∈ Y, ‖v y - v₀ y‖ ≤ δ) → (∀ y ∈ Y, ‖w y - v₀ y‖ ≤ δ) →
      ∀ e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ), IsWebParam n c e →
        HasStar ψ q e Y F v → ∀ O : Set (S × ℝ), IsOpen O → ψ q ∈ O →
          ∃ e', IsEdgeMove n c O e e' ∧ IsLinearAt ψ q e' Y G w := by
  have hFc := hψ.isFibreChart
  obtain ⟨η₀, hη₀, hgen₀⟩ := exists_isGeneral h₀
  obtain ⟨C, hC0, hC⟩ := exists_deriv_foldBump_bound
  set η := η₀ / 2
  have hη : 0 < η := half_pos hη₀
  set δ := η / (4 * (1 + C))
  have hδ : 0 < δ := by positivity
  have hδη : δ ≤ η := div_le_self hη.le (by linarith)
  refine ⟨δ, hδ, fun F G v w hF hG hv hw e hp hs O hO hqO => ?_⟩
  have hgen : IsGeneral Y F v η := IsGeneral.of_near (η := η) (by rwa [add_halves])
    (hF.trans hδη) fun y hy => (hv y hy).trans hδη
  obtain ⟨ρ, hρ, hρ2, hstar, hrange⟩ := hs.exists_isStar hψ hp hδ
  have h0ρ : (0 : ℝ) ∈ Ico 0 ρ := ⟨le_rfl, hρ⟩
  -- the window
  have hxq : (endFrame e x).proj = ψ q := hs.endsAt_eq.ge hx
  obtain ⟨N, hN, hNO, hW⟩ := exists_isVertexWindow
    ((𝓡∂ 2).isOpen_interior (M := S) (n := ∞) (by simp)) hp
    (x := x) (by rw [hxq]; exact fst_mem_interior hψ q) hρ hρ2 hO (hxq ▸ hqO)
  rw [hxq] at hW
  set b := x.2
  have hb : ∀ y ∈ Y, y = (y.1, b) := fun y hy =>
    Prod.ext rfl (hW.dir y (hs.endsAt_eq.ge hy))
  have hY : ∀ j, (endFrame e (j, b)).proj = ψ q → (j, b) ∈ Y := fun j hj => hs.endsAt_eq.le hj
  -- the radius of the changes
  obtain ⟨R₀, hR₀, hball⟩ := Metric.mem_nhds_iff.1
    (hFc.contMDiff.continuous.continuousAt.preimage_mem_nhds (hN.mem_nhds hW.mem))
  have hev : ∀ᶠ u in 𝓝[Ico 0 ρ] (0 : ℝ), ∀ y ∈ Y,
      endCurve ψ e y u ∈ Metric.ball q R₀ ∧ q + u • w y ∈ Metric.ball q R₀ := by
    refine eventually_all.2 fun y => eventually_imp_distrib_left.2 fun hy => .and ?_ ?_
    · refine ((hstar.contDiffOn y hy).continuousOn 0 h0ρ).eventually
        (Metric.isOpen_ball.mem_nhds ?_)
      rw [hstar.apply_zero y hy]
      exact Metric.mem_ball_self hR₀
    · refine ((continuous_const.add (continuous_id.smul
        continuous_const)).continuousWithinAt).eventually (Metric.isOpen_ball.mem_nhds ?_)
      simpa using hR₀
  obtain ⟨r₀, hr₀, hball'⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set r := min (r₀ / 2) (ρ / 2)
  have hr : 0 < r := lt_min (half_pos hr₀) (half_pos hρ)
  have hrρ : r < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  have hinB : ∀ y ∈ Y, ∀ u ∈ Icc 0 r,
      endCurve ψ e y u ∈ Metric.ball q R₀ ∧ q + u • w y ∈ Metric.ball q R₀ := fun y hy u hu =>
    hball' ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
               exact (hu.2.trans (min_le_left _ _)).trans_lt (half_lt_self hr₀),
      hu.1, hu.2.trans_lt hrρ⟩ y hy
  -- the patches
  set Γ : ℝ → Fin nE × Bool → ℝ → Coords := fun τ => starCurve q w r τ (endCurve ψ e)
  set Φ : ℝ → Fin nE × Bool → ℝ → Coords := fun τ => starFraming G r τ (endField ψ e)
  have hstar' : ∀ τ ∈ Icc (0 : ℝ) 1, IsStar Y q F v ((1 + C) * (δ + 2 * δ)) ρ (Γ τ) (Φ τ) :=
    fun τ hτ => hstar.replace hδ.le (by positivity) (fun y hy => by
      rw [← sub_sub_sub_cancel_right (w y) (v y) (v₀ y), two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hw y hy) (hv y hy))) (by
      rw [← sub_sub_sub_cancel_right G F F₀, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add hG hF)) hr (fun s => (hC r hr s).2) hτ
  have hbound : (1 + C) * (δ + 2 * δ) ≤ η := by
    have : (1 + C) * δ = η / 4 := by
      simp only [δ]
      field_simp
    linarith
  have hgen' : IsGeneral Y F v ((1 + C) * (δ + 2 * δ)) := fun F' v' hF' hv' =>
    hgen F' v' (hF'.trans hbound) fun y hy => (hv' y hy).trans hbound
  have hold : ∀ y ∈ Y, ∀ u ∈ Ico 0 ρ,
      coordFrame ψ (endCurve ψ e y u) (endField ψ e y u) = e y.1 (depth y.2 u) := fun y hy u hu =>
    coordFrame_fibreCoord hFc (hrange y hy u hu)
  have hNin : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ Y, ∀ u ∈ Icc 0 r, ψ (Γ τ y u) ∈ N :=
      fun τ hτ y hy u hu => by
    have hbu := foldBump_mem r u
    have hβ : τ * foldBump r u ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hτ.1 hbu.1, mul_le_one₀ hτ.2 hbu.1 hbu.2⟩
    have h1 := convex_ball q R₀ (hinB y hy u hu).1 (hinB y hy u hu).2 (sub_nonneg.2 hβ.2) hβ.1
      (sub_add_cancel 1 _)
    refine hball (Eq.mp (congrArg (· ∈ Metric.ball q R₀) ?_) h1)
    simp only [Γ, starCurve]
    module
  have hpatch : ∀ τ ∈ Icc (0 : ℝ) 1,
      IsVertexPatch e (ψ q) b ρ r N (starPatch ψ b (Γ τ) (Φ τ)) := fun τ hτ => by
    refine (hstar' τ hτ).isVertexPatch hψ hgen' (by positivity) (by linarith) ⟨hr, hrρ⟩ hY
      (fun y hy u hu hru => ?_) fun y hy u hu => hNin τ hτ y hy u (Ico_subset_Icc_self hu)
    obtain ⟨h1, h2⟩ := starCurve_eq_of_le (q := q) (w := w) (G := G) (τ := τ)
      (Γ := endCurve ψ e) (Φ := endField ψ e) hr (hru.trans (le_abs_self u)) y
    exact (congrArg₂ (coordFrame ψ) h1 h2).trans (hold y hy u hu)
  have hsplice : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      ((spliceEnds e (ψ q) b r (starPatch ψ b (Γ τ) (Φ τ)) j t).proj ∈ O ∧ (e j t).proj ∈ O) ∨
        spliceEnds e (ψ q) b r (starPatch ψ b (Γ τ) (Φ τ)) j =ᶠ[𝓝 t] e j := fun τ hτ j t ht => by
    by_cases hc : (endFrame e (j, b)).proj = ψ q ∧ depth b t ≤ r
    · have hu : depth b t ∈ Icc 0 r := ⟨(depth_mem ht).1, hc.2⟩
      have hy := hY j hc.1
      have h1 := hold _ hy _ ⟨hu.1, hu.2.trans_lt hrρ⟩
      rw [depth_depth] at h1
      refine .inl ⟨hNO ?_, hNO ?_⟩
      · rw [(hpatch τ hτ).spliceEnds_of_mem hc.1 ⟨ht, hu.2.trans_lt hrρ⟩]
        exact hNin τ hτ _ hy _ hu
      · rw [← h1]
        exact hball (hinB _ hy _ hu).1
    · refine .inr ?_
      by_cases hj : (endFrame e (j, b)).proj = ψ q
      · filter_upwards [(isOpen_Ioi.preimage (IsBase.continuous_depth b)).mem_nhds
          (show r < depth b t from not_le.1 fun h => hc ⟨hj, h⟩)] with z hz
        exact if_neg fun h => absurd (show depth b z < r from h.2.2) (not_lt.2 (le_of_lt hz))
      · exact Eventually.of_forall fun z => if_neg fun h => hj h.1
  have hzero : spliceEnds e (ψ q) b r (starPatch ψ b (Γ 0) (Φ 0)) = e := by
    funext j t
    unfold spliceEnds
    split_ifs with hj
    · have h1 := hold _ (hY j hj.1) (depth b t) ⟨(depth_mem hj.2.1).1, hj.2.2.trans hrρ⟩
      rw [depth_depth] at h1
      simpa [starPatch, Γ, Φ, starCurve, starFraming] using h1
    · rfl
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  set D : ℝ → Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) := fun u =>
    spliceEnds e (ψ q) b r (starPatch ψ b (Γ (σ u)) (Φ (σ u)))
  have hD0 : D 0 = e := by simpa [D, σ, Real.smoothTransition.zero] using hzero
  have hD1 : D 1 = spliceEnds e (ψ q) b r (starPatch ψ b (Γ 1) (Φ 1)) := by
    simp [D, σ, Real.smoothTransition.one]
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hfam : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × ℝ => (D z.1 j z.2).proj) (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun z : ℝ × ℝ => D z.1 j z.2) (univ ×ˢ Icc 0 1) := by
    refine fun j => contMDiffOn_spliceEnds hp (fun u => hpatch _ (hσ u)) j fun hj => ?_
    have hy := hY j hj
    have hmaps : MapsTo (fun z : ℝ × ℝ => depth b z.2) (univ ×ˢ endTimes b ρ) (Ico 0 ρ) :=
      fun z hz => depth_mem_Ico hz.2
    have hdep : ContDiff ℝ ∞ fun z : ℝ × ℝ => depth b z.2 := (contDiff_depth b).comp contDiff_snd
    have hwt : ContDiff ℝ ∞ fun z : ℝ × ℝ => σ z.1 * foldBump r (depth b z.2) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).mul ((contDiff_foldBump r).comp hdep)
    have hΓ := (hstar.contDiffOn _ hy).comp hdep.contDiffOn hmaps
    have hΦ := (hstar.continuousOn _ hy).comp hdep.continuous.continuousOn hmaps
    have hsm : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => Γ (σ z.1) (j, b) (depth b z.2))
        (univ ×ˢ endTimes b ρ) :=
      hΓ.add (hwt.contDiffOn.smul
        ((contDiff_const.add (hdep.smul contDiff_const)).contDiffOn.sub hΓ))
    have hcont : ContinuousOn (fun z : ℝ × ℝ => Φ (σ z.1) (j, b) (depth b z.2))
        (univ ×ˢ endTimes b ρ) :=
      hΦ.add (hwt.continuous.continuousOn.smul (continuousOn_const.sub hΦ))
    exact ⟨hFc.contMDiff.comp_contMDiffOn hsm.contMDiffOn,
      continuousOn_coordFrame hFc hsm.continuousOn hcont⟩
  have hxb : (endFrame e (x.1, b)).proj = ψ q := hxq
  have hends : endsAt (D 1) (ψ q) = Y := by
    rw [← hs.endsAt_eq]
    have h2 : (endFrame (D 1) x).proj = ψ q := by
      rw [hD1, ((hpatch 1 h1mem).endFrame_of_eq hW hxq).1]
      show ψ (Γ 1 _ (depth b (endTime b))) = ψ q
      rw [depth_endTime, (hstar' 1 h1mem).apply_zero _ (hY _ hxb)]
    ext y
    have h3 := (hpatch 1 h1mem).endFrame_eq_iff hW x y
    rw [← hD1, h2, hxq] at h3
    exact h3
  refine ⟨D 1, ⟨?_, fun s W W' h1 h2 h3 h4 h5 h6 => .rel _ _ ⟨nC, nE, fun _ => c, D, s,
    fun i => ⟨(contMDiffOn_univ.1 (hp.1 i).1.1).comp contDiff_snd.contMDiff,
      (continuousOn_univ.1 (hp.1 i).1.2.1).comp continuous_snd⟩, hfam,
    fun u _ => (hpatch _ (hσ u)).isWebParam hW hp, by rw [hD0, h1], by rw [hD0, h2],
    by rw [hD0, h3], h4, h5, h6⟩, ?_, ?_, fun s => ?_⟩, hends, r / 2, half_pos hr,
    fun y hy u hu => ?_⟩
  · rw [hD1]
    exact (hpatch 1 h1mem).isWebParam hW hp
  · rw [hD1]
    exact (webFrames_diff_subset fun j t ht => (hsplice 1 h1mem j t ht).imp_left And.left).antisymm
      (webFrames_diff_subset fun j t ht => (hsplice 1 h1mem j t ht).imp And.right EventuallyEq.symm)
  · have h2 : (starPatch ψ b (Γ 1) (Φ 1) x.1 (endTime b)).proj = ψ q := by
      show ψ (Γ 1 _ (depth b (endTime b))) = ψ q
      rw [depth_endTime, (hstar' 1 h1mem).apply_zero _ (hY _ hxb)]
    rw [hD1, (hpatch 1 h1mem).webVertices_spliceEnds hW hxb, h2]
    exact sdiff_union_of_subset (singleton_subset_iff.2 ⟨fst_mem_interior hψ q, x, hxq⟩)
  · rw [hD1]
    exact (hpatch 1 h1mem).webStates_spliceEnds hW s
  · have hu0 : |u| ≤ r / 2 := by rw [abs_of_nonneg hu.1]; exact hu.2
    have huρ : u ∈ Ico 0 ρ := ⟨hu.1, by linarith [hu.2]⟩
    obtain ⟨h1, h2⟩ := starCurve_one_eq (q := q) (w := w) (G := G) (Γ := endCurve ψ e)
      (Φ := endField ψ e) hr hu0 y
    have hyb := hb y hy
    have hdir : y.2 = b := by rw [hyb]
    rw [hD1, hdir, (hpatch 1 h1mem).spliceEnds_of_mem (by rw [← hyb]; exact hs.endsAt_eq.ge hy)
      ⟨depth_mem ⟨hu.1, by linarith [huρ.2]⟩, by
        show depth b (depth b u) < ρ
        rw [depth_depth]; exact huρ.2⟩, starPatch, depth_depth, ← hyb]
    exact congrArg₂ (coordFrame ψ) h1 h2

/-- **The edges at a vertex follow a path** of configurations in general position, by isotopies
near the vertex. -/
theorem exists_isEdgeMove_path [T2Space S] (hψ : IsWallChart o A ch ψ) {x : Fin nE × Bool}
    (hx : x ∈ Y) {p : ℝ → Coords × (Fin nE × Bool → Coords)} (hp : ContinuousOn p (Icc 0 1))
    (hconf : ∀ u ∈ Icc (0 : ℝ) 1, IsVertexConfig Y (p u).1 (p u).2) (he : IsWebParam n c e)
    (h0 : HasStar ψ q e Y (p 0).1 (p 0).2) {O : Set (S × ℝ)} (hO : IsOpen O) (hqO : ψ q ∈ O) :
    ∃ e', IsEdgeMove n c O e e' ∧ IsLinearAt ψ q e' Y (p 1).1 (p 1).2 := by
  let R : ℝ → ℝ → Prop := fun u u' =>
    ∀ e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ), IsWebParam n c e →
      HasStar ψ q e Y (p u).1 (p u).2 →
      ∃ e', IsEdgeMove n c O e e' ∧ IsLinearAt ψ q e' Y (p u').1 (p u').2
  refine (isPreconnected_Icc.induction₂' R (fun u hu => ?_)
    (fun a b d _ _ _ hab hbd e he hs => ?_) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)) e he h0
  · obtain ⟨δ, hδ, hmove⟩ := exists_isEdgeMove (n := n) (c := c) (q := q) hψ hx (hconf u hu)
    filter_upwards [(hp u hu).eventually (Metric.closedBall_mem_nhds _ hδ)] with u' hu'
    rw [Prod.dist_eq, max_le_iff, dist_pi_le_iff hδ.le, dist_eq_norm] at hu'
    have h1 : ∀ y ∈ Y, ‖(p u').2 y - (p u).2 y‖ ≤ δ := fun y _ => by
      rw [← dist_eq_norm]; exact hu'.2 y
    have h2 : ∀ y ∈ Y, ‖(p u).2 y - (p u).2 y‖ ≤ δ := fun y _ => by simpa using hδ.le
    have h3 : ‖(p u).1 - (p u).1‖ ≤ δ := by simpa using hδ.le
    exact ⟨fun e he hs => hmove _ _ _ _ h3 hu'.1 h2 h1 e he hs O hO hqO,
      fun e he hs => hmove _ _ _ _ hu'.1 h3 h1 h2 e he hs O hO hqO⟩
  · obtain ⟨e₁, h1, hl⟩ := hab e he hs
    obtain ⟨e₂, h2, hl'⟩ := hbd e₁ h1.isWebParam (hl.hasStar hψ)
    exact ⟨e₂, h1.trans h2, hl'⟩

end FurtherTheorems.SLnInjective
