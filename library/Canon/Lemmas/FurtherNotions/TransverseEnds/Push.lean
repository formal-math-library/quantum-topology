/-
Pushes of a region into its interior.
-/
import Canon.Lemmas.Manifold.ChartMix
import Canon.Lemmas.Skein.Relative.BandSystem
import Canon.Lemmas.Skein.Relative.EndCollar
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Pushes of a region into its interior

A region `N` of a manifold `W` is pushed inwards, near a compact part `K` of its boundary, by maps
`P (τ, ·)`, `0 ≤ τ ≤ 1`, of `W` into itself: the map of time `0` is the identity, no point off the
boundary of `N` reaches the boundary, and every point of `K` leaves the boundary with a velocity
which points strictly into `N`.  The last condition is stated with functions, so that it makes
sense at corners: a function which is smooth near a point `p`, vanishes at `p` with nonzero
differential and is not negative on `N` near `p` grows with positive speed along the path of `p`.

## Main definitions

* `FurtherNotions.TransverseEnds.IsSupportFunction I N p f`: the function `f` supports the region `N`
  at the point `p`.
* `FurtherNotions.TransverseEnds.LeavesInwards I N a`: the rectangles `a j` leave the boundary of `N`
  strictly inwards.
* `FurtherNotions.TransverseEnds.IsInwardPush I N K P`: the maps `P (τ, ·)` push the region `N` inwards
  near `K`.

## Main results

* `FurtherNotions.TransverseEnds.IsInwardPush.comp`: one push followed by another.
* `FurtherNotions.TransverseEnds.IsInwardPush.derivWithin_pos`: a curve of `N` that is pushed with
  growing time leaves the boundary strictly inwards.
* `FurtherNotions.TransverseEnds.exists_isInwardPush`: a manifold, with or without corners, can be
  pushed inwards near every compact set.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.TransverseEnds

open Skein Manifold

/-! ### One-sided derivatives -/

/-- A function of `[0, 1]` which is not negative near `0` and vanishes at `0` has a nonnegative
derivative there. -/
theorem derivWithin_nonneg_of_eventually {g : ℝ → ℝ} (h0 : g 0 = 0)
    (hg : ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), 0 ≤ g s) : 0 ≤ derivWithin g (Icc 0 1) 0 := by
  by_cases hd : DifferentiableWithinAt ℝ g (Icc 0 1) 0
  · have hmin : IsLocalMinOn g (Icc 0 1) 0 := by
      filter_upwards [hg] with s hs
      rwa [h0]
    have hcone : (1 : ℝ) ∈ posTangentConeAt (Icc (0 : ℝ) 1) 0 :=
      mem_posTangentConeAt_of_segment_subset (by rw [zero_add, segment_eq_Icc zero_le_one])
    have := hmin.hasFDerivWithinAt_nonneg hd.hasDerivWithinAt.hasFDerivWithinAt hcone
    simpa using this
  · rw [derivWithin_zero_of_not_differentiableWithinAt hd]

/-- **The derivative along a curve in a square.**  A function `G` of two variables in `[0, 1]`,
taken along the curve `s ↦ (r s, s)` with `r 0 = 0`, has at `s = 0` the sum of the derivatives of
`G` in the two variables, the first times the speed of `r`. -/
theorem derivWithin_curve {G : ℝ × ℝ → ℝ}
    (hG : DifferentiableWithinAt ℝ G (Icc 0 1 ×ˢ Icc 0 1) (0, 0)) {r : ℝ → ℝ} {r' : ℝ}
    (hr : HasDerivWithinAt r r' (Icc 0 1) 0) (hr0 : r 0 = 0) (hr01 : MapsTo r (Icc 0 1) (Icc 0 1)) :
    derivWithin (fun s => G (r s, s)) (Icc 0 1) 0 =
      r' * derivWithin (fun σ => G (σ, 0)) (Icc 0 1) 0 +
        derivWithin (fun s => G (0, s)) (Icc 0 1) 0 := by
  obtain ⟨G', hG'⟩ := hG
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 0 :=
    uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have key : ∀ {ρ σ : ℝ → ℝ} {ρ' σ' : ℝ}, HasDerivWithinAt ρ ρ' (Icc 0 1) 0 →
      HasDerivWithinAt σ σ' (Icc 0 1) 0 → ρ 0 = 0 → σ 0 = 0 → MapsTo ρ (Icc 0 1) (Icc 0 1) →
      MapsTo σ (Icc 0 1) (Icc 0 1) →
      derivWithin (fun s => G (ρ s, σ s)) (Icc 0 1) 0 = ρ' * G' (1, 0) + σ' * G' (0, 1) := by
    intro ρ σ ρ' σ' hρ hσ hρ0 hσ0 hρI hσI
    have hG0 : HasFDerivWithinAt G G' (Icc 0 1 ×ˢ Icc 0 1) (ρ 0, σ 0) := by rwa [hρ0, hσ0]
    have h := hG0.comp_hasDerivWithinAt (f := fun s => (ρ s, σ s)) 0 (hρ.prodMk hσ)
      fun s hs => ⟨hρI hs, hσI hs⟩
    have h1 : ((ρ', σ') : ℝ × ℝ) = ρ' • (1, 0) + σ' • (0, 1) := by simp
    rw [show (fun s => G (ρ s, σ s)) = G ∘ fun s => (ρ s, σ s) from rfl, h.derivWithin hu, h1,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hid : HasDerivWithinAt (fun s : ℝ => s) 1 (Icc 0 1) 0 := hasDerivWithinAt_id _ _
  have hc : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Icc 0 1) 0 := hasDerivWithinAt_const _ _ _
  rw [key hr hid hr0 rfl hr01 fun _ hs => hs, key hid hc rfl rfl (fun _ hs => hs) fun _ _ => h0,
    key hc hid rfl rfl (fun _ _ => h0) fun _ hs => hs]
  ring

/-! ### Pushes -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- The function `f` *supports* the region `N` at the point `p`: it is smooth at `p`, vanishes there
with nonzero differential, and is not negative on `N` near `p`. -/
structure IsSupportFunction (N : Set W) (p : W) (f : W → ℝ) : Prop where
  /-- The function is smooth at the point. -/
  contMDiffAt : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f p
  /-- The function vanishes at the point. -/
  apply_eq : f p = 0
  /-- The function is not negative on the region near the point. -/
  nonneg : ∀ᶠ x in 𝓝[N] p, 0 ≤ f x
  /-- The differential at the point is not zero. -/
  mfderiv_ne : mfderiv I 𝓘(ℝ, ℝ) f p ≠ 0

/-- The rectangles `a j` *leave the boundary* of the region `N` *strictly inwards*: every function
that supports `N` at an end point of a rectangle grows with positive speed along the rectangle. -/
def LeavesInwards (N : Set W) {m : ℕ} (a : Fin m → ℝ × ℝ → W) : Prop :=
  ∀ j e, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ f, IsSupportFunction I N (endGerm (a j) e (0, t)) f →
    0 < derivWithin (fun s => f (endGerm (a j) e (s, t))) (Icc 0 1) 0

/-- The maps `P (τ, ·)`, `0 ≤ τ ≤ 1`, of `W` *push the region `N` inwards* near `K`: they depend
smoothly on all variables and map the region into itself and its part off the boundary into this
part, the map of time `0` is the identity, and the points of `K` leave the boundary strictly
inwards. -/
structure IsInwardPush (N K : Set W) (P : ℝ × W → W) : Prop where
  /-- The maps depend smoothly on all variables. -/
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ P (Icc 0 1 ×ˢ univ)
  /-- The map of time `0` is the identity. -/
  zero : ∀ x, P (0, x) = x
  /-- The region is mapped into itself. -/
  mapsTo : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ N, P (τ, x) ∈ N
  /-- No point off the boundary reaches the boundary. -/
  notMem : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ N, x ∉ regionBoundary I N → P (τ, x) ∉ regionBoundary I N
  /-- The points of `K` leave the boundary strictly inwards. -/
  derivWithin_pos : ∀ p ∈ K, ∀ f, IsSupportFunction I N p f →
    0 < derivWithin (fun τ => f (P (τ, p))) (Icc 0 1) 0

variable {I} {N K K' : Set W} {P Q : ℝ × W → W}

/-- A push near a set is a push near every smaller set. -/
theorem IsInwardPush.mono (h : IsInwardPush I N K P) (hK : K' ⊆ K) : IsInwardPush I N K' P :=
  { h with derivWithin_pos := fun p hp => h.derivWithin_pos p (hK hp) }

/-- A function of a region which supports it at `p` has a nonnegative derivative along every curve
of the region that starts at `p`. -/
theorem IsSupportFunction.derivWithin_nonneg {p : W} {f : W → ℝ} (hf : IsSupportFunction I N p f)
    {c : ℝ → W} (hc : ContinuousWithinAt c (Icc 0 1) 0) (hc0 : c 0 = p)
    (hcN : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ N) : 0 ≤ derivWithin (fun s => f (c s)) (Icc 0 1) 0 := by
  refine derivWithin_nonneg_of_eventually (by rw [hc0, hf.apply_eq]) ?_
  have h : Tendsto c (𝓝[Icc 0 1] (0 : ℝ)) (𝓝[N] p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hc0 ▸ hc, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs using hcN s hs
  exact h.eventually hf.nonneg

/-- A function that supports the region, read along pushed points of a curve, is differentiable in
the time of the push and the parameter of the curve. -/
theorem differentiableWithinAt_push (hP : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ P (Icc 0 1 ×ˢ univ))
    (hP0 : ∀ x, P (0, x) = x) {p : W} {f : W → ℝ} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f p) {c : ℝ → W}
    (hc : ContMDiffWithinAt 𝓘(ℝ, ℝ) I ∞ c (Icc 0 1) 0) (hc0 : c 0 = p) :
    DifferentiableWithinAt ℝ (fun q : ℝ × ℝ => f (P (q.1, c q.2))) (Icc 0 1 ×ˢ Icc 0 1) (0, 0) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hfst : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × ℝ => q.1)
      (Icc 0 1 ×ˢ Icc 0 1) (0, 0) := contDiff_fst.contMDiff.contMDiffAt.contMDiffWithinAt
  have hsnd : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q : ℝ × ℝ => c q.2)
      (Icc 0 1 ×ˢ Icc 0 1) (0, 0) :=
    ContMDiffWithinAt.comp (t := Icc (0 : ℝ) 1) ((0, 0) : ℝ × ℝ) hc
      contDiff_snd.contMDiff.contMDiffAt.contMDiffWithinAt fun q hq => hq.2
  have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q : ℝ × ℝ => P (q.1, c q.2))
      (Icc 0 1 ×ˢ Icc 0 1) (0, 0) :=
    ContMDiffWithinAt.comp (t := Icc (0 : ℝ) 1 ×ˢ univ) ((0, 0) : ℝ × ℝ)
      (hP (0, c 0) ⟨h0, mem_univ _⟩) (hfst.prodMk hsnd) fun q hq => ⟨hq.1, mem_univ _⟩
  have h2 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × ℝ => f (P (q.1, c q.2)))
      (Icc 0 1 ×ˢ Icc 0 1) (0, 0) :=
    ContMDiffAt.comp_contMDiffWithinAt ((0, 0) : ℝ × ℝ) (by
      show ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f (P (0, c 0))
      rwa [hP0, hc0]) h1
  exact (contMDiffWithinAt_iff_contDiffWithinAt.1 h2).differentiableWithinAt (by simp)

/-- **Pushing a curve with growing time.**  A curve of the region that starts at a point of `K`,
pushed with a time that grows from `0` with positive speed, leaves the boundary strictly inwards. -/
theorem IsInwardPush.derivWithin_curve_pos [IsManifold I ∞ W] (h : IsInwardPush I N K P) {p : W}
    (hp : p ∈ K) {f : W → ℝ} (hf : IsSupportFunction I N p f) {c : ℝ → W}
    (hc : ContMDiffWithinAt 𝓘(ℝ, ℝ) I ∞ c (Icc 0 1) 0) (hc0 : c 0 = p)
    (hcN : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ N) {r : ℝ → ℝ} {r' : ℝ}
    (hr : HasDerivWithinAt r r' (Icc 0 1) 0) (hr0 : r 0 = 0) (hr01 : MapsTo r (Icc 0 1) (Icc 0 1))
    (hr' : 0 < r') : 0 < derivWithin (fun s => f (P (r s, c s))) (Icc 0 1) 0 := by
  have hd := derivWithin_curve (differentiableWithinAt_push h.contMDiffOn h.zero hf.contMDiffAt
    hc hc0) hr hr0 hr01
  simp only [hc0, h.zero] at hd
  rw [hd]
  exact add_pos_of_pos_of_nonneg (mul_pos hr' (h.derivWithin_pos p hp f hf))
    (hf.derivWithin_nonneg hc.continuousWithinAt hc0 hcN)

/-- **One push followed by another** pushes the region inwards near the union of the two sets, if
these lie in the region. -/
theorem IsInwardPush.comp [IsManifold I ∞ W] (hP : IsInwardPush I N K P)
    (hQ : IsInwardPush I N K' Q) (hK : K ⊆ N) (hK' : K' ⊆ N) :
    IsInwardPush I N (K ∪ K') fun q => Q (q.1, P q) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hid : HasDerivWithinAt (fun s : ℝ => s) 1 (Icc 0 1) 0 := hasDerivWithinAt_id _ _
  refine ⟨hQ.contMDiffOn.comp (contMDiff_fst.contMDiffOn.prodMk hP.contMDiffOn)
    fun q hq => ⟨hq.1, mem_univ _⟩, fun x => ?_, fun τ hτ x hx => ?_, fun τ hτ x hx hxb => ?_,
    fun p hp f hf => ?_⟩
  · show Q (0, P (0, x)) = x
    rw [hP.zero, hQ.zero]
  · exact hQ.mapsTo τ hτ _ (hP.mapsTo τ hτ x hx)
  · exact hQ.notMem τ hτ _ (hP.mapsTo τ hτ x hx) (hP.notMem τ hτ x hx hxb)
  · have hpN : p ∈ N := hp.elim (fun h => hK h) fun h => hK' h
    have hc : ∀ {R : ℝ × W → W}, ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ R (Icc 0 1 ×ˢ univ) →
        ContMDiffWithinAt 𝓘(ℝ, ℝ) I ∞ (fun s => R (s, p)) (Icc 0 1) 0 := fun hR =>
      ContMDiffWithinAt.comp (t := Icc (0 : ℝ) 1 ×ˢ univ) (0 : ℝ) (hR (0, p) ⟨h0, mem_univ _⟩)
        (contMDiffWithinAt_id.prodMk contMDiffWithinAt_const) fun s hs => ⟨hs, mem_univ _⟩
    have hd := derivWithin_curve (differentiableWithinAt_push hQ.contMDiffOn hQ.zero hf.contMDiffAt
      (hc hP.contMDiffOn) (hP.zero p)) hid rfl fun _ hs => hs
    simp only [hP.zero, hQ.zero, one_mul] at hd
    show 0 < derivWithin (fun τ => f (Q (τ, P (τ, p)))) (Icc 0 1) 0
    rw [hd]
    have hPn := hf.derivWithin_nonneg (hc hP.contMDiffOn).continuousWithinAt (hP.zero p)
      fun s hs => hP.mapsTo s hs p hpN
    have hQn := hf.derivWithin_nonneg (hc hQ.contMDiffOn).continuousWithinAt (hQ.zero p)
      fun s hs => hQ.mapsTo s hs p hpN
    rcases hp with hp | hp
    · exact add_pos_of_nonneg_of_pos hQn (hP.derivWithin_pos p hp f hf)
    · exact add_pos_of_pos_of_nonneg (hQ.derivWithin_pos p hp f hf) hPn

/-! ### Existence -/

/-- A function that vanishes at a point `z` of a convex set, is not negative on the set near `z`
and has a nonzero differential at `z` grows in the direction of every interior point. -/
theorem apply_sub_pos_of_mem_interior {C : Set E} (hC : Convex ℝ C) {z c : E} (hz : z ∈ C)
    (hc : c ∈ interior C) {g : E → ℝ} {g' : E →L[ℝ] ℝ} (hg : HasFDerivWithinAt g g' C z)
    (hg0 : g z = 0) (hgn : ∀ᶠ x in 𝓝[C] z, 0 ≤ g x) (hne : g' ≠ 0) : 0 < g' (c - z) := by
  have hmin : IsLocalMinOn g C z := by
    filter_upwards [hgn] with x hx
    rwa [hg0]
  have hnn : ∀ y ∈ C, 0 ≤ g' (y - z) := fun y hy =>
    hmin.hasFDerivWithinAt_nonneg hg (mem_posTangentConeAt_of_segment_subset (by
      rw [add_sub_cancel]
      exact hC.segment_subset hz hy))
  refine lt_of_le_of_ne (hnn c (interior_subset hc)) fun h0 => hne ?_
  ext v
  have hcv : ∀ w : E, ∃ δ : ℝ, 0 < δ ∧ c + δ • w ∈ C := fun w => by
    have h1 : Tendsto (fun δ : ℝ => c + δ • w) (𝓝[>] 0) (𝓝 c) := by
      have : Continuous fun δ : ℝ => c + δ • w := by fun_prop
      exact (this.tendsto' 0 c (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨δ, hδ, hδ0⟩ := ((h1.eventually (mem_interior_iff_mem_nhds.1 hc)).and
      self_mem_nhdsWithin).exists
    exact ⟨δ, hδ0, hδ⟩
  have hw : ∀ w : E, 0 ≤ g' w := fun w => by
    obtain ⟨δ, hδ, hδC⟩ := hcv w
    have h1 := hnn _ hδC
    rw [show c + δ • w - z = (c - z) + δ • w by abel, map_add, ← h0, zero_add, map_smul,
      smul_eq_mul] at h1
    exact (mul_nonneg_iff_of_pos_left hδ).1 h1
  have h1 := hw v
  have h2 := hw (-v)
  rw [map_neg] at h2
  rw [zero_apply]
  linarith

variable [IsManifold I ∞ W]

/-- A function with a nonzero differential, read in a chart, has a nonzero differential. -/
theorem exists_hasFDerivWithinAt_comp_symm {p₀ p : W} (hp : p ∈ (extChartAt I p₀).source)
    {f : W → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p) (hne : mfderiv I 𝓘(ℝ, ℝ) f p ≠ 0) :
    ∃ g' : E →L[ℝ] ℝ, g' ≠ 0 ∧
      HasFDerivWithinAt (fun y => f ((extChartAt I p₀).symm y)) g' (range I)
        (extChartAt I p₀ p) := by
  set φ := extChartAt I p₀ with hφ
  have hz : φ p ∈ φ.target := φ.map_source hp
  have hinv : φ.symm (φ p) = p := φ.left_inv hp
  have hf' : HasMFDerivAt I 𝓘(ℝ, ℝ) f (φ.symm (φ p)) (mfderiv I 𝓘(ℝ, ℝ) f (φ.symm (φ p))) := by
    rw [hinv]
    exact hf.hasMFDerivAt
  have h1 := hf'.comp_hasMFDerivWithinAt (φ p)
    (mdifferentiableWithinAt_extChartAt_symm hz).hasMFDerivWithinAt
  refine ⟨_, fun h0 => ?_, h1.hasFDerivWithinAt⟩
  obtain ⟨L, hL⟩ := isInvertible_mfderivWithin_extChartAt_symm (I := I) hz
  have hne' : mfderiv I 𝓘(ℝ, ℝ) f (φ.symm (φ p)) ≠ 0 := by
    rw [hinv]
    exact hne
  refine hne' (ContinuousLinearMap.ext fun v => ?_)
  have h2 : mfderiv I 𝓘(ℝ, ℝ) f (φ.symm (φ p)) (L (L.symm v)) = 0 := by
    have := DFunLike.congr_fun h0 (L.symm v)
    rw [← hL] at this
    exact this
  rwa [L.apply_symm_apply] at h2

variable [FiniteDimensional ℝ E] [T2Space W]

variable (I) in
open Classical in
/-- The push in the preferred chart at `p₀` towards the point `c`, with the speed `χ`: the points of
the chart disc of radius `r` move along the segments to `c`, the others stay. -/
def chartPush (p₀ : W) (r : ℝ) (c : W) (χ : W → ℝ) (q : ℝ × W) : W :=
  if q.2 ∈ chartDisc I p₀ r then chartMix I p₀ (q.1 * χ q.2) q.2 c else q.2

/-- **Every manifold can be pushed inwards near every point,** so that every point which moves, in
particular every point near the given one, goes to the interior. -/
theorem exists_isInwardPush_nhds (p₀ : W) :
    ∃ U ∈ 𝓝 p₀, ∃ P : ℝ × W → W, IsInwardPush I univ U P ∧ ∀ τ ∈ Ioc (0 : ℝ) 1,
      (∀ x, P (τ, x) = x ∨ I.IsInteriorPoint (P (τ, x))) ∧
        ∀ x ∈ U, I.IsInteriorPoint (P (τ, x)) := by
  classical
  obtain ⟨r, hr, hrt⟩ := exists_pos_ball_inter_range_subset_target (J := I) p₀
  set φ := extChartAt I p₀ with hφ
  -- an interior point of the model near the image of `p₀`
  obtain ⟨c₀, hc₀b, hc₀i⟩ : (Metric.ball (φ p₀) r ∩ interior (range I)).Nonempty := by
    have h1 : φ p₀ ∈ closure (interior (range I)) :=
      I.range_subset_closure_interior (extChartAt_target_subset_range p₀
        (φ.map_source (mem_extChartAt_source p₀)))
    exact mem_closure_iff.1 h1 _ Metric.isOpen_ball (Metric.mem_ball_self hr)
  have hc₀t : c₀ ∈ φ.target := hrt ⟨hc₀b, interior_subset hc₀i⟩
  set c := φ.symm c₀ with hc
  have hφc : φ c = c₀ := φ.right_inv hc₀t
  have hcD : c ∈ chartDisc I p₀ r := ⟨φ.map_target hc₀t, by
    rw [mem_preimage, ← hφ, hφc]
    exact hc₀b⟩
  -- a bump function supported in the disc
  have hDo := isOpen_chartDisc (J := I) p₀ r
  obtain ⟨χ, -, hχD⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) p₀).mem_iff.1
    (hDo.mem_nhds (mem_chartDisc_self p₀ hr))
  have hχs : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ := χ.contMDiff
  have hχ01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1 := fun x => ⟨χ.nonneg, χ.le_one⟩
  have hmul : ∀ {τ : ℝ}, τ ∈ Icc (0 : ℝ) 1 → ∀ x, τ * χ x ∈ Icc (0 : ℝ) 1 := fun hτ x =>
    ⟨mul_nonneg hτ.1 (hχ01 x).1, mul_le_one₀ hτ.2 (hχ01 x).1 (hχ01 x).2⟩
  have hout : ∀ q : ℝ × W, q.2 ∉ tsupport χ → chartPush I p₀ r c χ q = q.2 := by
    intro q hq
    unfold chartPush
    split_ifs with hD
    · rw [image_eq_zero_of_notMem_tsupport hq, mul_zero, chartMix_zero hD.1]
    · rfl
  -- the points where the speed is positive go to the interior
  have hmove : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Function.support χ,
      I.IsInteriorPoint (chartPush I p₀ r c χ (τ, x)) := by
    intro τ hτ x hx
    have hD : x ∈ chartDisc I p₀ r := hχD (subset_tsupport _ hx)
    have h01 := hmul (Ioc_subset_Icc_self hτ) x
    unfold chartPush
    rw [if_pos hD, isInteriorPoint_iff_extChartAt (chartMix_mem_chartDisc hrt hD hcD h01).1,
      extChartAt_chartMix hrt hD hcD h01, ← hφ, hφc]
    exact I.convex_range.combo_closure_interior_mem_interior
      (subset_closure (extChartAt_target_subset_range p₀ (φ.map_source hD.1))) hc₀i
      (sub_nonneg.2 h01.2) (mul_pos hτ.1 (lt_of_le_of_ne (hχ01 x).1 (Ne.symm hx))) (by ring)
  refine ⟨Function.support χ, ?_, chartPush I p₀ r c χ, ⟨?_, fun x => ?_, fun _ _ _ _ => mem_univ _,
    fun τ hτ x _ hx => ?_, fun p hp f hf => ?_⟩, fun τ hτ => ⟨fun x => ?_, hmove τ hτ⟩⟩
  · exact χ.support_mem_nhds
  · -- smoothness
    rintro ⟨τ, x⟩ ⟨hτ, -⟩
    by_cases hx : x ∈ chartDisc I p₀ r
    · have hsrc : MapsTo (Prod.snd : ℝ × W → W) (Icc (0 : ℝ) 1 ×ˢ chartDisc I p₀ r)
          (chartAt H p₀).source := fun q hq => by
        have := hq.2.1
        rwa [extChartAt_source] at this
      have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞ (fun q : ℝ × W => φ q.2)
          (Icc (0 : ℝ) 1 ×ˢ chartDisc I p₀ r) :=
        contMDiffOn_extChartAt.comp contMDiff_snd.contMDiffOn hsrc
      have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × W => q.1 * χ q.2)
          (Icc (0 : ℝ) 1 ×ˢ chartDisc I p₀ r) :=
        contMDiff_fst.contMDiffOn.mul (hχs.comp contMDiff_snd).contMDiffOn
      have h3 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞
          (fun q : ℝ × W => (1 - q.1 * χ q.2) • φ q.2 + (q.1 * χ q.2) • φ c)
          (Icc (0 : ℝ) 1 ×ˢ chartDisc I p₀ r) :=
        ((contMDiffOn_const.sub h2).smul h1).add (h2.smul contMDiffOn_const)
      have h4 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
          (fun q : ℝ × W => chartMix I p₀ (q.1 * χ q.2) q.2 c)
          (Icc (0 : ℝ) 1 ×ˢ chartDisc I p₀ r) :=
        (contMDiffOn_extChartAt_symm p₀).comp h3 fun q hq =>
          hrt (combo_mem_ball_inter_range hq.2 hcD (hmul hq.1 q.2))
      have h5 : Icc (0 : ℝ) 1 ×ˢ chartDisc I p₀ r ∈ 𝓝[Icc 0 1 ×ˢ univ] (τ, x) := by
        rw [show Icc (0 : ℝ) 1 ×ˢ chartDisc I p₀ r =
          (Icc 0 1 ×ˢ univ) ∩ (univ ×ˢ chartDisc I p₀ r) by ext q; simp [and_comm]]
        exact inter_mem_nhdsWithin _ ((isOpen_univ.prod hDo).mem_nhds ⟨mem_univ _, hx⟩)
      refine ((h4 (τ, x) ⟨hτ, hx⟩).congr (fun q hq => ?_) ?_).mono_of_mem_nhdsWithin h5
      · exact if_pos hq.2
      · exact if_pos hx
    · have hx' : x ∉ tsupport χ := fun h => hx (hχD h)
      refine (contMDiffAt_snd.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [(isOpen_univ.prod (isClosed_tsupport χ).isOpen_compl).mem_nhds
        (show ((τ, x) : ℝ × W) ∈ univ ×ˢ (tsupport χ)ᶜ from ⟨mem_univ _, hx'⟩)] with q hq
      exact hout q hq.2
  · unfold chartPush
    split_ifs with hD
    · rw [zero_mul, chartMix_zero hD.1]
    · rfl
  · -- interior points stay in the interior
    rw [regionBoundary_univ_eq_boundary] at hx ⊢
    have hxi : I.IsInteriorPoint x := (I.isInteriorPoint_iff_not_isBoundaryPoint x).2 hx
    refine (I.isInteriorPoint_iff_not_isBoundaryPoint _).1 ?_
    unfold chartPush
    split_ifs with hD
    · refine isInteriorPoint_chartMix hrt hD hcD (hmul hτ x) hxi ?_
      rw [isInteriorPoint_iff_extChartAt hcD.1, ← hφ, hφc]
      exact hc₀i
    · exact hxi
  · -- the speed at a boundary point
    have hpD : p ∈ chartDisc I p₀ r := hχD (subset_tsupport _ hp)
    have hz : φ p ∈ range I := extChartAt_target_subset_range p₀ (φ.map_source hpD.1)
    obtain ⟨g', hg'0, hg'⟩ := exists_hasFDerivWithinAt_comp_symm hpD.1
      (hf.contMDiffAt.mdifferentiableAt (by simp)) hf.mfderiv_ne
    have hχp : 0 < χ p := lt_of_le_of_ne (hχ01 p).1 (Ne.symm hp)
    have hpos : 0 < g' (c₀ - φ p) := by
      refine apply_sub_pos_of_mem_interior I.convex_range hz hc₀i hg' ?_ ?_ hg'0
      · show f (φ.symm (φ p)) = 0
        rw [φ.left_inv hpD.1, hf.apply_eq]
      · have h1 : Tendsto φ.symm (𝓝[range I] (φ p)) (𝓝 p) := by
          have h2 : Tendsto φ.symm (𝓝 (φ p)) (𝓝 (φ.symm (φ p))) :=
            continuousAt_extChartAt_symm' hpD.1
          rw [φ.left_inv hpD.1] at h2
          exact h2.mono_left nhdsWithin_le_nhds
        have h2 := hf.nonneg
        rw [nhdsWithin_univ] at h2
        exact h1.eventually h2
    have hcurve : HasDerivWithinAt (fun τ : ℝ => φ p + (τ * χ p) • (c₀ - φ p))
        (χ p • (c₀ - φ p)) (Icc 0 1) 0 := by
      have h1 : HasDerivAt (fun τ : ℝ => τ * χ p) (χ p) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (χ p)
      exact ((h1.smul_const (c₀ - φ p)).const_add (φ p)).hasDerivWithinAt
    have h0 : φ p + ((0 : ℝ) * χ p) • (c₀ - φ p) = φ p := by rw [zero_mul, zero_smul, add_zero]
    have h3 := HasFDerivWithinAt.comp_hasDerivWithinAt (0 : ℝ)
      (f := fun τ : ℝ => φ p + (τ * χ p) • (c₀ - φ p)) (t := range I)
      (l := fun y => f (φ.symm y)) (by rw [h0]; exact hg') hcurve fun τ hτ => ?_
    · have h4 : (fun τ : ℝ => f (chartPush I p₀ r c χ (τ, p))) =
          (fun y => f (φ.symm y)) ∘ fun τ : ℝ => φ p + (τ * χ p) • (c₀ - φ p) := by
        funext τ
        show f (chartPush I p₀ r c χ (τ, p)) = f (φ.symm (φ p + (τ * χ p) • (c₀ - φ p)))
        unfold chartPush
        rw [if_pos hpD, chartMix, ← hφ, hφc]
        congr 2
        module
      rw [h4, h3.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one)),
        map_smul, smul_eq_mul]
      exact mul_pos hχp hpos
    · have h5 := (combo_mem_ball_inter_range hpD hcD (hmul hτ p)).2
      rw [← hφ, hφc] at h5
      convert h5 using 1
      module
  · by_cases hx : x ∈ tsupport χ
    · by_cases hx' : χ x = 0
      · left
        unfold chartPush
        rw [if_pos (hχD hx), hx', mul_zero, chartMix_zero (hχD hx).1]
      · exact Or.inr (hmove τ hτ x hx')
    · exact Or.inl (hout (τ, x) hx)

/-- **Every manifold can be pushed inwards near every compact set,** so that the points of the set
go to the interior. -/
theorem exists_isInwardPush (hK : IsCompact K) : ∃ P : ℝ × W → W, IsInwardPush I univ K P ∧
    ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ x ∈ K, I.IsInteriorPoint (P (τ, x)) := by
  obtain ⟨P, hP, hPK⟩ : ∃ P : ℝ × W → W, IsInwardPush I univ K P ∧ ∀ τ ∈ Ioc (0 : ℝ) 1,
      (∀ x, P (τ, x) = x ∨ I.IsInteriorPoint (P (τ, x))) ∧
        ∀ x ∈ K, I.IsInteriorPoint (P (τ, x)) := by
    refine hK.induction_on (p := fun K => ∃ P : ℝ × W → W, IsInwardPush I univ K P ∧
      ∀ τ ∈ Ioc (0 : ℝ) 1, (∀ x, P (τ, x) = x ∨ I.IsInteriorPoint (P (τ, x))) ∧
        ∀ x ∈ K, I.IsInteriorPoint (P (τ, x))) ?_ ?_ ?_ ?_
    · exact ⟨fun q => q.2, ⟨contMDiff_snd.contMDiffOn, fun _ => rfl, fun _ _ _ _ => mem_univ _,
        fun _ _ _ _ hx => hx, fun p hp => absurd hp (notMem_empty p)⟩,
        fun _ _ => ⟨fun _ => Or.inl rfl, fun x hx => absurd hx (notMem_empty x)⟩⟩
    · exact fun s t hst ⟨P, hP, h⟩ => ⟨P, hP.mono hst, fun τ hτ =>
        ⟨(h τ hτ).1, fun x hx => (h τ hτ).2 x (hst hx)⟩⟩
    · rintro s t ⟨P, hP, h⟩ ⟨Q, hQ, h'⟩
      have hkeep : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ x, I.IsInteriorPoint x → I.IsInteriorPoint (Q (τ, x)) :=
        fun τ hτ x hx => by
          have h1 := hQ.notMem τ (Ioc_subset_Icc_self hτ) x (mem_univ x)
          rw [regionBoundary_univ_eq_boundary] at h1
          exact (I.isInteriorPoint_iff_not_isBoundaryPoint _).2
            (h1 ((I.isInteriorPoint_iff_not_isBoundaryPoint x).1 hx))
      refine ⟨_, hP.comp hQ (subset_univ _) (subset_univ _),
        fun τ hτ => ⟨fun x => ?_, fun x hx => ?_⟩⟩
      · show Q (τ, P (τ, x)) = x ∨ _
        rcases (h τ hτ).1 x with h1 | h1
        · rw [h1]
          exact (h' τ hτ).1 x
        · exact Or.inr (hkeep τ hτ _ h1)
      · show I.IsInteriorPoint (Q (τ, P (τ, x)))
        rcases (h τ hτ).1 x with h1 | h1
        · rcases hx with hx | hx
          · exact hkeep τ hτ _ ((h τ hτ).2 x hx)
          · rw [h1]
            exact (h' τ hτ).2 x hx
        · exact hkeep τ hτ _ h1
    · exact fun x _ => (exists_isInwardPush_nhds x).imp fun U hU =>
        ⟨mem_nhdsWithin_of_mem_nhds hU.1, hU.2⟩
  exact ⟨P, hP, fun τ hτ => (hPK τ hτ).2⟩

omit [FiniteDimensional ℝ E] in
/-- **A convex region of a vector space is pushed inwards** by the homotheties towards an interior
point. -/
theorem isInwardPush_of_convex {N : Set E} (hN : Convex ℝ N) {c : E} (hc : c ∈ interior N) :
    IsInwardPush 𝓘(ℝ, E) N N fun q : ℝ × E => q.2 + q.1 • (c - q.2) := by
  have hcombo : ∀ (τ : ℝ) (x : E), x + τ • (c - x) = (1 - τ) • x + τ • c := fun τ x => by module
  have hb : ∀ x ∈ N, x ∉ regionBoundary 𝓘(ℝ, E) N ↔ x ∈ interior N := fun x hx => by
    rw [regionBoundary, ModelWithCorners.Boundaryless.boundary_eq_empty, inter_empty, union_empty,
      frontier, Set.mem_sdiff]
    exact ⟨fun h => by_contra fun h' => h ⟨subset_closure hx, h'⟩, fun h h' => h'.2 h⟩
  have hmap : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ N, x + τ • (c - x) ∈ N := fun τ hτ x hx => by
    rw [hcombo]
    exact hN hx (interior_subset hc) (sub_nonneg.2 hτ.2) hτ.1 (by ring)
  refine ⟨?_, fun x => by simp, hmap, fun τ hτ x hx hxb => ?_, fun p hp f hf => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun q : ℝ × E => q.2 + q.1 • (c - q.2) := by fun_prop
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h1.contMDiff.contMDiffOn
  · rw [hb _ (hmap τ hτ x hx), hcombo]
    rw [hb x hx] at hxb
    exact hN.interior hxb hc (sub_nonneg.2 hτ.2) hτ.1 (by ring)
  · have hd : HasFDerivAt f (fderiv ℝ f p) p :=
      ((contMDiffAt_iff_contDiffAt.1 hf.contMDiffAt).differentiableAt (by simp)).hasFDerivAt
    have hne : fderiv ℝ f p ≠ 0 := fun h0 => hf.mfderiv_ne (by rw [mfderiv_eq_fderiv, h0]; rfl)
    have hpos := apply_sub_pos_of_mem_interior hN hp hc hd.hasFDerivWithinAt hf.apply_eq hf.nonneg
      hne
    have hcurve : HasDerivAt (fun τ : ℝ => p + τ • (c - p)) (c - p) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (c - p)).const_add p
    have h3 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun τ : ℝ => p + τ • (c - p)) (l := f)
      (by simpa using hd) hcurve
    have h4 := (h3.hasDerivWithinAt (s := Icc 0 1)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one))
    exact h4 ▸ hpos

end FurtherNotions.TransverseEnds
