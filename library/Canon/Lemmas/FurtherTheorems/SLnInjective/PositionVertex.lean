/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionDefs
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionVertexFan
import Canon.Lemmas.SLnSkein.SinkSourceWebs
import Canon.Lemmas.Skein.SLnCut.VertexStandard
import Canon.Lemmas.Skein.Wall.LevelChart

/-!
# Straight edges at the vertices of a web

By an isotopy near its vertices every web becomes one whose edges are straight at the vertices, in
suitable coordinates.

## Main results

* `FurtherTheorems.SLnInjective.exists_isotopic_hasLinearVertices`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Bundle

universe u

noncomputable section

namespace FurtherTheorems.SLnInjective

open Skein Skein.SLnCut Skein.KRel Skein.Fibred Skein.WallTangle Skein.WebPicture

variable {n : ℕ}

/-- The framed points of the standard fan. -/
theorem mem_oriented_linearFan {b : Bool} {x : TangentPair (𝓡 3) Coords} :
    x ∈ oriented (!b) (linearFan n) ↔ ∃ j : Fin n, ∃ u : ℝ, 0 ≤ u ∧ ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧
      x = ⟨u • fanVec n j, (α * endSign b) • fanVec n j,
        β • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) + γ • fanVec n j⟩ := by
  have key : ∀ x : TangentPair (𝓡 3) Coords, x ∈ linearFan n ↔ ∃ j : Fin n, ∃ u : ℝ, 0 ≤ u ∧
      ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ x = ⟨u • fanVec n j, α • fanVec n j,
        β • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) + γ • fanVec n j⟩ := fun x => by
    refine mem_iUnion.trans (exists_congr fun j => ?_)
    have hg : ContDiff ℝ ∞ fun t : ℝ => strandPos n j * t := contDiff_const.mul contDiff_id
    have hv : ∀ t, @Eq Coords
        (curveVelocity (graphCurve (fun t => strandPos n j * t) fun _ => 0) univ t)
        (fanVec n j) := fun t =>
      curveVelocity_graph (((hasDerivAt_id t).const_mul (strandPos n j)).congr_deriv (mul_one _))
        (hasDerivAt_const t 0)
    refine (mem_framedPoints_graph hg contDiff_const (uniqueDiffOn_Ici 0)).trans
      (exists_congr fun u => and_congr_right fun _ => exists_congr fun α => exists_congr fun β =>
        exists_congr fun γ => and_congr_right fun _ => and_congr_right fun _ => ?_)
    refine iff_of_eq (congrArg (x = ·) (tangentPair_ext ?_ ?_ ?_))
    · show !₂[u, strandPos n j * u, 0] = u • fanVec n j
      ext k
      fin_cases k <;> simp [fanVec, mul_comm]
    · exact congrArg (α • · : Coords → Coords) (hv u)
    · exact congrArg (fun v : Coords => β • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) + γ • v)
        (hv u)
  cases b
  · simpa [oriented, endSign, endTime] using key x
  · refine (key ⟨x.1, -x.2.1, x.2.2⟩).trans (exists_congr fun j => exists_congr fun u =>
      and_congr_right fun _ => exists_congr fun α => exists_congr fun β => exists_congr fun γ =>
        and_congr_right fun _ => and_congr_right fun _ => ?_)
    have h1 : endSign true = -1 := by norm_num [endSign, endTime]
    rw [h1, mul_neg_one, neg_smul]
    constructor
    · obtain ⟨p, v, w⟩ := x
      intro h
      obtain ⟨rfl, h⟩ := Sigma.mk.inj h
      have h2 := Prod.mk.inj (eq_of_heq h)
      exact tangentPair_ext rfl (neg_eq_iff_eq_neg.1 h2.1) h2.2
    · rintro rfl
      exact tangentPair_ext rfl (neg_neg _) rfl

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {nC nE : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {q : Coords}

/-- The framed points of the standard fan in coordinates. -/
theorem mem_image_linearFan (hψ : IsWallChart o A ch ψ) {b : Bool} {B : Set Coords}
    {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} :
    x ∈ tangentPairMap (fun z => ψ (q + z)) '' (oriented (!b) (linearFan n) ∩ pairsOver B) ↔
      ∃ j : Fin n, ∃ u : ℝ, 0 ≤ u ∧ u • fanVec n j ∈ B ∧ x ∈ coordRays ψ (q + u • fanVec n j)
        (endSign b • fanVec n j) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
  have hd : ∀ z v : Coords, @Eq ModelVec (mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun z => ψ (q + z)) z v) (fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ (q + z) v) := fun z v => by
    have h1 : HasMFDerivAt (𝓡 3) (𝓡 3) (fun z => q + z) z (ContinuousLinearMap.id ℝ Coords) :=
      hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id z).const_add q)
    have h2 := ((hψ.isFibreChart.contMDiff.mdifferentiable (by simp) (q + z)).hasMFDerivAt.comp z
      h1).mfderiv
    exact congrArg (fun L : Coords →L[ℝ] ModelVec => L v) h2
  have hs : endSign b * endSign b = 1 := endSign_mul_self b
  have hlin : ∀ (z v w : Coords) (α β : ℝ),
      fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ z (α • v + β • w) =
        α • fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ z v + β • fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ z w :=
    fun z v w α β => (map_add (mfderiv 𝓘(ℝ, Coords) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ z) _ _).trans
      (congrArg₂ (· + ·) (map_smul _ α v) (map_smul _ β w))
  have hsmul : ∀ (z w : Coords) (α : ℝ), fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ z (α • w) =
      α • fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ z w := fun z w α => map_smul _ α w
  have key : ∀ (j : Fin n) (u α β γ : ℝ), tangentPairMap (fun z => ψ (q + z))
      (⟨u • fanVec n j, (α * endSign b) • fanVec n j,
        β • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) + (γ * endSign b) • fanVec n j⟩ :
          TangentPair (𝓡 3) Coords) =
      (⟨ψ (q + u • fanVec n j),
        α • fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ (q + u • fanVec n j) (endSign b • fanVec n j),
        β • fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ (q + u • fanVec n j)
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) +
        γ • fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ (q + u • fanVec n j)
          (endSign b • fanVec n j)⟩ : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) :=
    fun j u α β γ => tangentPair_ext rfl
      ((hd _ _).trans (by rw [hsmul, hsmul, smul_smul]))
      ((hd _ _).trans (by rw [hlin, hsmul _ _ (endSign b), smul_smul]))
  constructor
  · rintro ⟨z, ⟨hz, hzB⟩, rfl⟩
    obtain ⟨j, u, hu, α, β, γ, hα, hβ, rfl⟩ := mem_oriented_linearFan.1 hz
    refine ⟨j, u, hu, hzB, α, β, γ * endSign b, hα, hβ, ?_⟩
    rw [← key, mul_assoc, hs, mul_one]
  · rintro ⟨j, u, hu, huB, α, β, γ, hα, hβ, rfl⟩
    exact ⟨_, ⟨mem_oriented_linearFan.2 ⟨j, u, hu, α, β, γ * endSign b, hα, hβ, rfl⟩, huB⟩,
      key j u α β γ⟩

/-- In a window at a vertex with straight edges the framed points of the web are those of the
lines. -/
theorem mem_webFrames_iff_of_linear (hψ : IsWallChart o A ch ψ) {b : Bool} {ρ a : ℝ}
    {N : Set (S × ℝ)} (hW : IsVertexWindow c e (ψ q) b ρ N) (ha : 0 < a)
    {w : Fin nE × Bool → Coords} (hlin : ∀ y ∈ endsAt e (ψ q), ∀ u ∈ Ico 0 ρ,
      e y.1 (depth y.2 u) =
        coordFrame ψ (q + u • w y) (a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
    {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hx : x.1 ∈ N) :
    x ∈ webFrames c e ↔ ∃ y ∈ endsAt e (ψ q), ∃ u ∈ Ico 0 ρ, x ∈ coordRays ψ (q + u • w y)
      (endSign b • w y) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
  have hρ : ρ ≤ 1 := by linarith [hW.lt_half]
  have hpts : ∀ j, (j, b) ∈ endsAt e (ψ q) → framedPoints (e j) (endTimes b ρ) =
      ⋃ u ∈ Ico 0 ρ, coordRays ψ (q + u • w (j, b)) (endSign b • w (j, b))
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := fun j hj => by
    have he : ∀ t ∈ endTimes b ρ, e j t = coordFrame ψ (q + depth b t • w (j, b))
        (a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := fun t ht => by
      have h1 := hlin _ hj _ (depth_mem_Ico ht)
      rwa [depth_depth] at h1
    have hd : ∀ u ∈ Ico 0 ρ, HasDerivWithinAt (fun u : ℝ => q + u • w (j, b)) (w (j, b))
        (Ico 0 ρ) u := fun u _ =>
      (((hasDerivWithinAt_id u _).smul_const (w (j, b))).const_add q).congr_deriv (one_smul ℝ _)
    refine (framedPoints_eq_of_framing (F := fun t => coordFrame ψ (q + depth b t • w (j, b))
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) (a := 0) (b := fun _ => a) (fun _ _ => ha)
      (fun t ht => by rw [he t ht]; rfl) fun t ht => ?_).trans
      ((framedPoints_coordFrame_depth hψ hρ (Γ := fun u => q + u • w (j, b))
        (Φ := fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
        fun u hu => (hd u hu).differentiableWithinAt).trans ?_)
    · refine (congrArg (fun z : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) => (z.2 : ModelVec))
        (he t ht)).trans ?_
      refine (map_smul (mfderiv 𝓘(ℝ, Coords) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ (q + depth b t • w (j, b))) a
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).trans ?_
      exact (add_zero _).symm.trans (congrArg (_ + ·) (zero_smul ℝ _).symm)
    · refine iUnion₂_congr fun u hu => ?_
      rw [(hd u hu).derivWithin (uniqueDiffOn_Ico 0 ρ u hu)]
      cases b <;> norm_num [endSign, endTime]
  constructor
  · rintro (h | h)
    · obtain ⟨i, t, -, α, β, γ, -, -, rfl⟩ := mem_iUnion.1 h
      exact absurd hx (hW.circle i t)
    · obtain ⟨j, t, ht, α, β, γ, hα, hβ, rfl⟩ := mem_iUnion.1 h
      obtain ⟨hj, htρ⟩ := hW.only j t ht hx
      have hv := curveVelocity_endTimes (e j) (b := b) (ρ := ρ) ⟨ht, htρ⟩
      have h1 : (⟨(e j t).proj, α • curveVelocity (e j) (Icc 0 1) t,
          β • (e j t).2 + γ • curveVelocity (e j) (Icc 0 1) t⟩ :
            TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) ∈ framedPoints (e j) (endTimes b ρ) :=
        ⟨t, ⟨ht, htρ⟩, α, β, γ, hα, hβ, tangentPair_ext rfl
          (congrArg (α • · : ModelVec → ModelVec) hv.symm)
          (congrArg (fun v : ModelVec => β • (show ModelVec from (e j t).2) + γ • v) hv.symm)⟩
      rw [hpts j hj] at h1
      obtain ⟨u, hu, h2⟩ := mem_iUnion₂.1 h1
      exact ⟨(j, b), hj, u, hu, h2⟩
  · rintro ⟨⟨j, b'⟩, hy, u, hu, h⟩
    obtain rfl : b' = b := hW.dir (j, b') hy
    obtain ⟨t, ht, α, β, γ, hα, hβ, rfl⟩ := (hpts j hy).ge (mem_iUnion₂.2 ⟨u, hu, h⟩)
    have hv := curveVelocity_endTimes (e j) ht
    exact .inr (mem_iUnion.2 ⟨j, t, ht.1, α, β, γ, hα, hβ, tangentPair_ext rfl
      (congrArg (α • · : ModelVec → ModelVec) hv)
      (congrArg (fun v : ModelVec => β • (show ModelVec from (e j t).2) + γ • v) hv)⟩)

/-- **The picture at a vertex with straight edges** is the standard fan. -/
theorem exists_hasPicture_of_linear [T2Space S] (hψ : IsWallChart o A ch ψ)
    (hp : IsWebParam n c e) {W : FramedWeb (𝓡∂ 2) S n} {s : Fin nE → Bool → Fin n}
    (hf : W.frames = webFrames c e) (hv : W.vertices = webVertices e)
    (hs : W.states = webStates e s) {x : Fin nE × Bool} (hx : (endFrame e x).proj = ψ q) {a : ℝ}
    (ha : 0 < a) {σ : Fin nE × Bool → Fin n} (hσ : BijOn σ (endsAt e (ψ q)) univ)
    (hlin : IsLinearAt ψ q e (endsAt e (ψ q)) (a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      fun y => fanVec n (σ y)) {O : Set (S × ℝ)} (hO : IsOpen O) (hqO : ψ q ∈ O) :
    ∃ r > 0, r ≤ 1 ∧ (fun z => ψ (q + z)) '' Metric.ball 0 r ⊆ O ∧
      W.HasPicture (fun z => ψ (q + z)) (Metric.ball 0 r) (oriented (!x.2) (linearFan n)) {0}
        fun _ => ∅ := by
  obtain ⟨-, ρ₀, hρ₀, hlin⟩ := hlin
  set ρ := min ρ₀ (1 / 4)
  have hρ : 0 < ρ := lt_min hρ₀ (by norm_num)
  have hρ2 : ρ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨N, hN, hNO, hW⟩ := exists_isVertexWindow
    ((𝓡∂ 2).isOpen_interior (M := S) (n := ∞) (by simp)) hp
    (x := x) (by rw [hx]; exact fst_mem_interior hψ q) hρ hρ2 hO (hx ▸ hqO)
  rw [hx] at hW
  have hc : Continuous fun z => ψ (q + z) :=
    hψ.isFibreChart.contMDiff.continuous.comp (continuous_const.add continuous_id)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds
    (hN.mem_nhds (show ψ (q + 0) ∈ N by rw [add_zero]; exact hW.mem)))
  set r := min r₀ ρ
  have hr : 0 < r := lt_min hr₀ hρ
  have hBN : (fun z => ψ (q + z)) '' Metric.ball 0 r ⊆ N := by
    rintro _ ⟨z, hz, rfl⟩
    exact hball (Metric.ball_subset_ball (min_le_left _ _) hz)
  have hinj : Injective fun z => ψ (q + z) := hψ.isFibreChart.injective.comp (add_right_injective q)
  refine ⟨r, hr, (min_le_right _ _).trans (by linarith), hBN.trans hNO, ?_, ?_, fun k => ?_⟩
  · ext z
    rw [mem_image_linearFan hψ, hf]
    constructor
    · rintro ⟨hz, hzB⟩
      obtain ⟨y, hy, u, hu, h1⟩ := (mem_webFrames_iff_of_linear hψ hW ha
        (fun y hy u hu => hlin y hy u ⟨hu.1, hu.2.le.trans (min_le_left _ _)⟩) (hBN hzB)).1 hz
      refine ⟨σ y, u, hu.1, ?_, h1⟩
      obtain ⟨z', hz', h2⟩ := hzB
      rwa [← hinj (h2.trans (fst_of_mem_coordRays h1))]
    · rintro ⟨j, u, hu, huB, h1⟩
      obtain ⟨y, hy, rfl⟩ := hσ.surjOn (mem_univ j)
      have hzB : z.1 ∈ (fun z => ψ (q + z)) '' Metric.ball 0 r :=
        ⟨_, huB, (fst_of_mem_coordRays h1).symm⟩
      refine ⟨(mem_webFrames_iff_of_linear hψ hW ha
        (fun y hy u hu => hlin y hy u ⟨hu.1, hu.2.le.trans (min_le_left _ _)⟩) (hBN hzB)).2
          ⟨y, hy, u, ⟨hu, ?_⟩, h1⟩, hzB⟩
      have h2 : |u| ≤ ‖u • fanVec n (σ y)‖ := by
        have := PiLp.norm_apply_le (u • fanVec n (σ y)) 0
        simpa [fanVec] using this
      rw [mem_ball_zero_iff] at huB
      exact (le_abs_self u).trans_lt (h2.trans_lt (huB.trans_le (min_le_right _ _)))
  · rw [hv, inter_eq_self_of_subset_left (singleton_subset_iff.2 (Metric.mem_ball_self hr)),
      image_singleton, add_zero]
    ext z
    constructor
    · rintro ⟨⟨-, y, rfl⟩, hzB⟩
      obtain ⟨hj, hd⟩ := hW.only y.1 _ (endTime_mem_Icc y.2) (hBN hzB)
      rwa [← eq_of_ne_endTime (by linarith) hd] at hj
    · rintro rfl
      exact ⟨⟨fst_mem_interior hψ q, x, hx⟩, 0, Metric.mem_ball_self hr, by simp⟩
  · rw [hs, empty_inter, image_empty]
    refine eq_empty_of_forall_notMem fun z hz => ?_
    exact Set.disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := S))
      (hW.interior z (hBN hz.2)) hz.1.1

/-- **One vertex.**  By an isotopy near a vertex its edges become the standard fan near it. -/
theorem exists_isotopic_fan [T2Space S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (W : FramedWeb (𝓡∂ 2) S n) {p : S × ℝ} (hp : p ∈ W.vertices) {O : Set (S × ℝ)} (hO : IsOpen O)
    (hpO : p ∈ O) :
    ∃ W' : FramedWeb (𝓡∂ 2) S n, W.Isotopic W' ∧ W'.vertices = W.vertices ∧
      W'.states = W.states ∧ W'.frames \ pairsOver O = W.frames \ pairsOver O ∧
      ∃ (b : Bool) (φ : Coords → S × ℝ) (r : ℝ), IsOrientedBall (thickenedOrientation o) φ ∧
        φ 0 = p ∧ 0 < r ∧ r ≤ 1 ∧ φ '' Metric.ball 0 r ⊆ O ∧
        W'.HasPicture φ (Metric.ball 0 r) (oriented b (linearFan n)) {0} fun _ => ∅ := by
  obtain ⟨nC, nE, c, e, s, hweb, hf, hv, hs⟩ := W.exists_param
  obtain ⟨hpi, x, hx⟩ := hv.le hp
  obtain ⟨ch, ψ, hF, hheight, hsource, -⟩ :=
    exists_isFibreChart_height (by simp) o hpi univ_mem
  set A : Set S := (ch.source ∩ ch ⁻¹' {v | v 0 ≠ 0})ᶜ
  have hA : IsClosed A := (ch.isOpen_inter_preimage (isOpen_ne.preimage
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous)).isClosed_compl
  have hψ : IsWallChart o A ch ψ := ⟨hF, hheight, fun y hy => by simp [A, hy]⟩
  obtain ⟨q, rfl⟩ := hF.mem_range p
    (show p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).interior (S × ℝ) by
      rw [ModelWithCorners.interior_prod]
      exact ⟨hpi, BoundarylessManifold.isInteriorPoint⟩) hsource
  obtain ⟨e', a, σ, hm, ha, hσ, hl⟩ := exists_isEdgeMove_fan hψ hA hweb hx hO hpO
  let W' : FramedWeb (𝓡∂ 2) S n := ⟨_, _, _, nC, nE, c, e', s, hm.isWebParam, rfl, rfl, rfl⟩
  have hx' : (endFrame e' x).proj = ψ q := hl.1.ge hx
  rw [← hl.1] at hσ hl
  obtain ⟨r, hr, hr1, hrO, hpic⟩ := exists_hasPicture_of_linear hψ hm.isWebParam (W := W') rfl rfl
    rfl hx' ha hσ hl hO hpO
  have hball : IsOrientedBall (thickenedOrientation o) fun z => ψ (q + z) := by
    have h1 := IsOrientedBall.comp_affine_of_injective
      ⟨hF.contMDiff, hF.preserves, hF.injective.injOn⟩ hF.injective q one_pos
    simpa only [one_smul] using h1
  exact ⟨W', hm.isotopic s W W' hf hv hs rfl rfl rfl, hm.webVertices_eq.trans hv.symm,
    (funext fun k => by rw [hs]; exact congrFun (hm.webStates_eq s) k),
    by rw [hf]; exact hm.webFrames_eq, !x.2, _, r, hball, by simp, hr, hr1, hrO, hpic⟩

/-- **Straight vertices.**  Every web becomes by an isotopy near its vertices, which keeps them and
the states, one whose edges are straight at the vertices. -/
theorem exists_isotopic_hasLinearVertices [T2Space S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (W : FramedWeb (𝓡∂ 2) S n) {U : Set (S × ℝ)} (hU : IsOpen U) (hWU : W.vertices ⊆ U) :
    ∃ W' : FramedWeb (𝓡∂ 2) S n, W.Isotopic W' ∧ HasLinearVertices o W' ∧
      W'.vertices = W.vertices ∧ W'.states = W.states ∧
      W'.frames \ pairsOver U = W.frames \ pairsOver U := by
  have hfin : W.vertices.Finite := by
    obtain ⟨nC, nE, c, e, s, hweb, hf, hv, hs⟩ := W.exists_param
    rw [hv]
    exact (finite_range fun x => (endFrame e x).proj).subset fun p hp => hp.2
  obtain ⟨O, hO, hdisj⟩ := hfin.t2_separation
  suffices key : ∀ Z : Set (S × ℝ), Z.Finite → Z ⊆ W.vertices → ∃ W' : FramedWeb (𝓡∂ 2) S n,
      W.Isotopic W' ∧ W'.vertices = W.vertices ∧ W'.states = W.states ∧
      W'.frames \ pairsOver U = W.frames \ pairsOver U ∧
      ∀ p ∈ Z, ∃ (b : Bool) (φ : Coords → S × ℝ) (r : ℝ),
        IsOrientedBall (thickenedOrientation o) φ ∧ φ 0 = p ∧ 0 < r ∧ r ≤ 1 ∧
        φ '' Metric.ball 0 r ⊆ O p ∧
        W'.HasPicture φ (Metric.ball 0 r) (oriented b (linearFan n)) {0} fun _ => ∅ by
    obtain ⟨W', h1, h2, h3, h4, h5⟩ := key _ hfin subset_rfl
    exact ⟨W', h1, fun p hp => by
      obtain ⟨b, φ, r, hb, h0, hr, hr1, -, hpic⟩ := h5 p (h2 ▸ hp)
      exact ⟨b, φ, r, hb, h0, hr, hr1, hpic⟩, h2, h3, h4⟩
  intro Z hZ
  induction Z, hZ using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨W, .refl _, rfl, rfl, rfl, by simp⟩
  | @insert p Z hpZ hZ ih =>
    intro hsub
    obtain ⟨W₁, h1, h2, h3, h4, h5⟩ := ih fun p hp => hsub (mem_insert_of_mem _ hp)
    have hp : p ∈ W.vertices := hsub (mem_insert _ _)
    obtain ⟨W₂, k1, k2, k3, k4, k5⟩ := exists_isotopic_fan o W₁ (p := p) (h2 ▸ hp)
      ((hO p).2.inter hU) ⟨(hO p).1, hWU hp⟩
    have hout : ∀ z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ), z.1 ∉ O p ∩ U →
        (z ∈ W₂.frames ↔ z ∈ W₁.frames) := fun z hz =>
      ⟨fun h => (k4.le ⟨h, hz⟩).1, fun h => (k4.ge ⟨h, hz⟩).1⟩
    refine ⟨W₂, h1.trans _ _ _ k1, k2.trans h2, k3.trans h3, ?_, fun p' hp' => ?_⟩
    · rw [← h4]
      ext z
      exact and_congr_left fun hz => hout z fun h => hz h.2
    rcases hp' with rfl | hp'
    · obtain ⟨b, φ, r, hb, h0, hr, hr1, hB, hpic⟩ := k5
      exact ⟨b, φ, r, hb, h0, hr, hr1, hB.trans inter_subset_left, hpic⟩
    · obtain ⟨b, φ, r, hb, h0, hr, hr1, hB, hpic, hv, hs⟩ := h5 p' hp'
      refine ⟨b, φ, r, hb, h0, hr, hr1, hB, ?_, by rw [k2]; exact hv, by rw [k3]; exact hs⟩
      rw [← hpic]
      ext z
      exact and_congr_left fun hz => hout z fun h => Set.disjoint_left.1
        (hdisj (hsub (mem_insert_of_mem _ hp')) hp fun h => hpZ (h ▸ hp')) (hB hz) h.1

end FurtherTheorems.SLnInjective
