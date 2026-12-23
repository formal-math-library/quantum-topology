/-
Level moves of framed links in a chart of the sphere.
-/
import Canon.Lasagna.FramedLink
import Canon.Lemmas.Lasagna.TwoHandle.Twist.LevelSurface

/-!
# Level moves

In a chart `q`, defined on an open set `V` of `ℂ × ℝ`, a framed link is a planar level if there it
is the zero set of a function `f` in the plane `z = 0`, framed vertically.  A level move joins two
links which are equal off the chart and are the levels of the two ends of a family `G` that moves
only over a compact part of the plane and is regular as a function of time and point.  Strands
which pass the plane where `G` is not zero are left out of `V`.

## Main definitions and results

* `Lasagna.SphereLink.IsPlanarLevel K q V f`: the picture.
* `Lasagna.SphereLink.IsLevelMove q V G K K'`: the move.
* `Lasagna.SphereLink.IsLevelMove.symm`: the move back.
* `Lasagna.SphereLink.IsLevelMove.eq_of_stationary`: nothing moves off the compact set.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function
open Lasagna.LevelSheet (Slice)

noncomputable section

namespace Lasagna.SphereLink

/-- In the chart `q` on `V` the link is the level `f = 0` of the plane `z = 0`, directed so that
`f` increases to the left, and framed by the vertical unit vector. -/
structure IsPlanarLevel (K : SphereLink)
    (q : Slice → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (V : Set Slice) (f : ℂ → ℝ) :
    Prop where
  /-- The points of the link in the chart. -/
  mem_carrier : ∀ p ∈ V, q p ∈ K.carrier ↔ p.2 = 0 ∧ f p.1 = 0
  /-- Its directions. -/
  mem_tangents : ∀ v : TangentBundle (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    v.proj ∈ q '' V → (v ∈ K.tangents ↔ ∃ w u : ℂ, ((w, 0) : Slice) ∈ V ∧ f w = 0 ∧
      fderiv ℝ f w u = 0 ∧ 0 < fderiv ℝ f w (Complex.I * u) ∧
      v = tangentMap 𝓘(ℝ, Slice) (𝓡 3) q
        (⟨(w, (0 : ℝ)), (u, (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, Slice) Slice))
  /-- Its framing. -/
  mem_framing : ∀ v : TangentBundle (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    v.proj ∈ q '' V → (v ∈ K.framing ↔ ∃ w : ℂ, ((w, 0) : Slice) ∈ V ∧ f w = 0 ∧
      v = tangentMap 𝓘(ℝ, Slice) (𝓡 3) q
        (⟨(w, (0 : ℝ)), ((0 : ℂ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, Slice) Slice))

/-- The links `K` and `K'` are the first and last levels of the family `G` in the chart `q` on
`V` and are equal off it.  The family is regular as a function of time and point at its zeros, and
off a compact set of the plane its zeros are stationary. -/
structure IsLevelMove (q : Slice → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (V : Set Slice) (G : ℝ × ℂ → ℝ) (K K' : SphereLink) : Prop where
  /-- The domain of the chart is open. -/
  isOpen : IsOpen V
  /-- The chart is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, Slice) (𝓡 3) ∞ q V
  /-- The chart is injective. -/
  injOn : InjOn q V
  /-- The chart is an immersion. -/
  mfderiv_injective : ∀ p ∈ V, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q p)
  /-- The family is smooth. -/
  contDiff : ContDiff ℝ ∞ G
  /-- The first link. -/
  source : IsPlanarLevel K q V fun w => G (0, w)
  /-- The last link. -/
  target : IsPlanarLevel K' q V fun w => G (1, w)
  /-- The family is regular at its zeros. -/
  regular : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, ((w, 0) : Slice) ∈ V → G (s, w) = 0 →
    fderiv ℝ G (s, w) ≠ 0
  /-- The zeros move only over a compact set of the plane. -/
  stationary : ∃ D : Set ℂ, IsCompact D ∧ (∀ w ∈ D, ((w, 0) : Slice) ∈ V) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∉ D, ((w, 0) : Slice) ∈ V → G (s, w) = 0 →
      ∀ᶠ x in 𝓝 (s, w), fderiv ℝ G x (1, 0) = 0
  /-- Off the chart the links agree. -/
  mem_iff : ∀ v : TangentBundle (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    v.proj ∉ q '' V → (v ∈ K.tangents ↔ v ∈ K'.tangents) ∧ (v ∈ K.framing ↔ v ∈ K'.framing)

variable {q : Slice → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {V : Set Slice}
  {G : ℝ × ℂ → ℝ} {K K' : SphereLink} {f : ℂ → ℝ}

/-- A planar level is regular at its points. -/
theorem IsPlanarLevel.fderiv_ne_zero (h : K.IsPlanarLevel q V f) (hq : InjOn q V) {w : ℂ}
    (hw : ((w, 0) : Slice) ∈ V) (hf : f w = 0) : fderiv ℝ f w ≠ 0 := by
  obtain ⟨v, hv, hvp⟩ := (h.mem_carrier _ hw).2 ⟨rfl, hf⟩
  obtain ⟨w', u, hw', -, -, hpos, rfl⟩ := (h.mem_tangents v ⟨_, hw, hvp.symm⟩).1 hv
  obtain rfl : w' = w := congrArg Prod.fst (hq hw' hw hvp)
  exact fun h0 => absurd hpos (by simp [h0])

/-- Where the derivative in time vanishes near a zero for one time, it does so for all times. -/
theorem IsLevelMove.eq_of_stationary (h : IsLevelMove q V G K K') {D : Set ℂ}
    (hD : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∉ D, ((w, 0) : Slice) ∈ V → G (s, w) = 0 →
      ∀ᶠ x in 𝓝 (s, w), fderiv ℝ G x (1, 0) = 0)
    {w : ℂ} (hw : w ∉ D) (hwV : ((w, 0) : Slice) ∈ V) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (h0 : G (s₀, w) = 0) : ∀ᶠ w' in 𝓝 w, ∀ s ∈ Icc (0 : ℝ) 1, G (s, w') = G (s₀, w') := by
  have hd : ∀ (w' : ℂ) (t : ℝ), HasDerivAt (fun t => G (t, w')) (fderiv ℝ G (t, w') (1, 0)) t :=
    fun w' t => ((h.contDiff.differentiable (by simp)) (t, w')).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t w'))
  -- the zero at `w` persists
  have hall : ∀ s ∈ Icc (0 : ℝ) 1, G (s, w) = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨s₁, hs₁, hne⟩ := hne
    have hcont : Continuous fun s => G (s, w) := h.contDiff.continuous.comp (by fun_prop)
    obtain ⟨t, ht, htne⟩ : ∃ t ∈ {s ∈ Icc (0 : ℝ) 1 | G (s, w) = 0},
        ∀ ε > 0, ∃ s ∈ Icc (0 : ℝ) 1, |s - t| < ε ∧ G (s, w) ≠ 0 := by
      by_contra hcl
      push Not at hcl
      have hopen : IsClopen ({s | G (s.1, w) = 0} : Set (Icc (0 : ℝ) 1)) := by
        refine ⟨isClosed_eq (hcont.comp continuous_subtype_val) continuous_const,
          Metric.isOpen_iff.2 fun s hs => ?_⟩
        obtain ⟨ε, hε, hεs⟩ := hcl s.1 ⟨s.2, hs⟩
        exact ⟨ε, hε, fun x hx => hεs x x.2 (by rwa [← Real.dist_eq])⟩
      have := hopen.eq_univ ⟨⟨s₀, hs₀⟩, h0⟩
      exact hne (this.ge (mem_univ ⟨s₁, hs₁⟩))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hD t ht.1 w hw hwV ht.2)
    obtain ⟨s, -, hst, hsne⟩ := htne ε hε
    refine hsne ((Convex.is_const_of_fderivWithin_eq_zero (f := fun t => G (t, w))
      (convex_ball t ε)
      (fun x _ => (hd w x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
      (by rwa [Metric.mem_ball, Real.dist_eq]) (Metric.mem_ball_self hε)).trans ht.2)
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hx]
    refine ContinuousLinearMap.ext_ring ?_
    rw [(hd w x).hasFDerivAt.fderiv]
    simpa using hball (y := (x, w)) (by simpa [Prod.dist_eq] using hx)
  filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun w' t => fderiv ℝ G (t, w') (1, 0) = 0) fun t ht =>
      ((continuous_swap (X := ℂ) (Y := ℝ)).continuousAt (x := (w, t))).eventually
        (hD t ht w hw hwV (hall t ht))] with w' hw' s hs
  refine (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero (f := fun t => G (t, w'))
    (fun x _ => (hd w' x).differentiableAt.differentiableWithinAt) (fun x hx => ?_) hs hs₀
  rw [(hd w' x).differentiableAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one x hx)]
  refine ContinuousLinearMap.ext_ring ?_
  rw [(hd w' x).hasFDerivAt.fderiv]
  simpa using hw' x hx

/-- **The move back.** -/
theorem IsLevelMove.symm (h : IsLevelMove q V G K K') :
    IsLevelMove q V (fun x => G (1 - x.1, x.2)) K' K := by
  have hR : ContDiff ℝ ∞ fun x : ℝ × ℂ => ((1 - x.1, x.2) : ℝ × ℂ) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  have hd : ∀ (x : ℝ × ℂ) (v : ℝ × ℂ), fderiv ℝ (fun x : ℝ × ℂ => G (1 - x.1, x.2)) x v =
      fderiv ℝ G (1 - x.1, x.2) (-v.1, v.2) := fun x v => by
    have e := ((h.contDiff.differentiable (by simp)) (1 - x.1, x.2)).hasFDerivAt.comp x
      (((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_sub 1).prodMk
        (hasFDerivAt_snd (𝕜 := ℝ) (p := x)))
    rw [show fderiv ℝ (fun x : ℝ × ℂ => G (1 - x.1, x.2)) x = _ from e.fderiv]
    rfl
  obtain ⟨D, hDc, hDV, hD⟩ := h.stationary
  have hmem : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → 1 - s ∈ Icc (0 : ℝ) 1 := fun hs =>
    ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩
  refine ⟨h.isOpen, h.contMDiffOn, h.injOn, h.mfderiv_injective, h.contDiff.comp hR,
    by simpa using h.target, by simpa using h.source, fun s hs w hw h0 he => ?_,
    ⟨D, hDc, hDV, fun s hs w hw hwV h0 => ?_⟩,
    fun v hv => ⟨(h.mem_iff v hv).1.symm, (h.mem_iff v hv).2.symm⟩⟩
  · refine h.regular _ (hmem hs) w hw h0 (ContinuousLinearMap.ext fun v => ?_)
    simpa [hd] using DFunLike.congr_fun he (-v.1, v.2)
  · filter_upwards [hR.continuous.continuousAt.eventually (hD _ (hmem hs) w hw hwV h0)] with x hx
    rw [hd, show ((-(1 : ℝ), (0 : ℂ)) : ℝ × ℂ) = -(1, 0) by simp, map_neg, hx, neg_zero]

end Lasagna.SphereLink

end
