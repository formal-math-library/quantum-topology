/-
Limits of gauge transformations along which bifold connections converge.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.GaugeLimitFrame
import Canon.Lemmas.GaugeAnalysis.CritFinite.GaugeLimitLift
import Canon.Lemmas.GaugeAnalysis.WebFrameAlgebra
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Limits of gauge transformations

Isomorphisms `τ k` of bifold bundles that extend to lifts over an open set `T` and carry a
connection to connections that tend to `B` uniformly on compact subsets of the charts have a limit
along an ultrafilter, which carries the connection to `B` and extends to the lifts over `T`.  So a
gauge orbit is closed, also for the gauge group of determinant one on `T`.

## Main results

* `GaugeAnalysis.exists_gaugeLimit`: the limit.
-/

open Set Filter Metric InstantonWeb
open scoped Manifold ContDiff Quaternion Topology
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

/-- The rotations are compact. -/
theorem isCompact_setOf_isRotation : IsCompact {h : End3 | IsRotation h} := by
  refine isCompact_of_isClosed_isBounded ?_ (isBounded_closedBall.subset
    (fun h hh => ?_ : {h : End3 | IsRotation h} ⊆ closedBall 0 1))
  · simp only [IsRotation, Set.ofPred_and]
    exact (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
      (isClosed_eq ContinuousLinearMap.continuous_det continuous_const)
  · rw [mem_closedBall_zero_iff,
      CStarRing.norm_of_mem_unitary (Unitary.mem_iff.2 ⟨hh.1, mul_star_of_isRotation hh⟩)]

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P Q : BifoldBundle A}
  {R R' T : Set M} {L : SpinLift P R} {L' : SpinLift Q R'}

/-- The extended lifts of a limit of equicontinuous isomorphisms are continuous. -/
theorem continuousAt_limit_lift (hT : IsOpen T) {ι : Type*} {l : Filter ι} [l.NeBot]
    {τs : ι → FrameZeroForm A} (hrot : ∀ k i, ∀ x ∈ A.domain i, IsRotation (τs k i x))
    {u : ι → A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ]}
    (hu : ∀ k, ∀ p ∈ L.pieces, ∀ q ∈ L'.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2,
      A.chart p.1 x = A.chart q.1 y → A.chart p.1 x ∈ T →
        LiftsRotation (u k p q x y) (Q.transition p.1 q.1 x y * τs k p.1 x))
    (hcont : ∀ k, ∀ p ∈ L.pieces, ∀ q ∈ L'.pieces, ∀ U ψ, A.IsLift p.1 q.1 U ψ →
      ContinuousOn (fun r => u k p q r (ψ r)) {r ∈ U ∩ p.2 | ψ r ∈ q.2 ∧ A.chart p.1 r ∈ T})
    (hlip : ∀ i, ∀ x ∈ A.domain i, ∃ r K : ℝ, 0 < r ∧ closedBall x r ⊆ A.domain i ∧
      ∀ᶠ k in l, ∀ y ∈ closedBall x r, ‖τs k i y - τs k i x‖ ≤ K * ‖y - x‖)
    {p q : A.Index × Set (Coord n)} (hp : p ∈ L.pieces) (hq : q ∈ L'.pieces) {U : Set (Coord n)}
    {ψ : Coord n → Coord n} (hψ : A.IsLift p.1 q.1 U ψ) {v : Coord n → ℍ[ℝ]}
    (hv : ∀ r ∈ {r ∈ U ∩ p.2 | ψ r ∈ q.2 ∧ A.chart p.1 r ∈ T},
      Tendsto (fun k => u k p q r (ψ r)) l (𝓝 (v r)))
    {x : Coord n} (hx : x ∈ {r ∈ U ∩ p.2 | ψ r ∈ q.2 ∧ A.chart p.1 r ∈ T}) :
    ContinuousAt v x := by
  set D := {r ∈ U ∩ p.2 | ψ r ∈ q.2 ∧ A.chart p.1 r ∈ T}
  have hD : D ∈ 𝓝 x := by
    have h1 : ∀ᶠ r in 𝓝 x, ψ r ∈ q.2 :=
      (hψ.2.2.2.1.continuousOn.continuousAt (hψ.1.mem_nhds hx.1.1)).eventually_mem
        ((L'.isOpen_piece q hq).1.mem_nhds hx.2.1)
    have h2 : ∀ᶠ r in 𝓝 x, A.chart p.1 r ∈ T :=
      ((A.continuousOn_chart p.1).continuousAt
        ((A.isOpen_domain p.1).mem_nhds (hψ.2.1 hx.1.1))).eventually_mem (hT.mem_nhds hx.2.2)
    filter_upwards [hψ.1.mem_nhds hx.1.1, (L.isOpen_piece p hp).1.mem_nhds hx.1.2, h1, h2]
      with r a b c d using ⟨⟨a, b⟩, c, d⟩
  obtain ⟨F, hF, hFe⟩ := Q.exists_extension p.1 q.1 U ψ hψ
  obtain ⟨r₀, K, hr₀, hsub, hK⟩ := hlip p.1 x (hψ.2.1 hx.1.1)
  set φ : Coord n → ℝ := fun y => ‖F y - F x‖ + ‖F x‖ * (K * ‖y - x‖)
  have hφ : ContinuousAt φ x :=
    (((hF.continuousOn.continuousAt (hψ.1.mem_nhds hx.1.1)).sub continuousAt_const).norm).add
      (continuousAt_const.mul
        (continuousAt_const.mul (continuousAt_id.sub continuousAt_const).norm))
  have hφ0 : φ x = 0 := by simp [φ]
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    (Filter.inter_mem hD (closedBall_mem_nhds x hr₀))
    (hφ.eventually_le_const (show φ x < 1 by rw [hφ0]; exact one_pos)))
  have hb : ∀ᶠ k in l, ∀ y ∈ ball x ρ, ‖u k p q y (ψ y) - u k p q x (ψ x)‖ ^ 2 ≤ 2 * φ y := by
    filter_upwards [hK] with k hk y hy
    have hl : ∀ z ∈ ball x ρ, LiftsRotation (u k p q z (ψ z)) (F z * τs k p.1 z) := fun z hz => by
      obtain ⟨⟨hzU, hzp⟩, hzq, hzT⟩ := (hball hz).1.1
      rw [hFe z hzU ((L.isOpen_piece p hp).2 z hzp).1.2]
      exact hu k p hp q hq z hzp _ hzq (hψ.2.2.2.2 z hzU).symm hzT
    have hle : ∀ z ∈ ball x ρ, ‖F z * τs k p.1 z - F x * τs k p.1 x‖ ≤ φ z := fun z hz => by
      have hu1 : ‖τs k p.1 z‖ = 1 := CStarRing.norm_of_mem_unitary (Unitary.mem_iff.2
        ⟨(hrot k _ z (hsub (hball hz).1.2)).1,
          mul_star_of_isRotation (hrot k _ z (hsub (hball hz).1.2))⟩)
      calc ‖F z * τs k p.1 z - F x * τs k p.1 x‖
          = ‖(F z - F x) * τs k p.1 z + F x * (τs k p.1 z - τs k p.1 x)‖ := by
            rw [sub_mul, mul_sub]; abel_nf
        _ ≤ ‖F z - F x‖ * ‖τs k p.1 z‖ + ‖F x‖ * ‖τs k p.1 z - τs k p.1 x‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ φ z := by
            rw [hu1, mul_one]
            exact add_le_add le_rfl
              (mul_le_mul_of_nonneg_left (hk z (hball hz).1.2) (norm_nonneg _))
    refine (norm_sub_sq_le_of_isPreconnected (convex_ball x ρ).isPreconnected
      ((hcont k p hp q hq U ψ hψ).mono fun z hz => (hball hz).1.1) hl (mem_ball_self hρ)
      (fun z hz => (hle z hz).trans (hball hz).2) hy).trans ?_
    linarith [hle y hy]
  have hlim : ∀ y ∈ ball x ρ, ‖v y - v x‖ ≤ √(2 * φ y) := fun y hy =>
    Real.le_sqrt_of_sq_le (le_of_tendsto (((hv y (hball hy).1.1).sub (hv x hx)).norm.pow 2)
      (hb.mono fun k hk => hk y hy))
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
    norm_nonneg _) (mem_of_superset (ball_mem_nhds x hρ) hlim) ?_)
  simpa [hφ0] using ((continuousAt_const.mul hφ).sqrt :
    ContinuousAt (fun y => √(2 * φ y)) x).tendsto

/-- **A limit of gauge transformations.**  If isomorphisms `τs k` from `P` to `Q`, which extend to
the lifts over the open set `T`, carry `B'` to connections that tend to `B` along `l` uniformly on
compact subsets of the charts, then some isomorphism which extends to the lifts over `T` carries
`B'` to `B`. -/
theorem exists_gaugeLimit (hT : IsOpen T) {B B' : FrameOneForm A}
    (hB : ∀ i μ, ContDiffOn ℝ ∞ (fun x => B i x μ) (A.domain i))
    (hB' : ∀ i μ, ContDiffOn ℝ ∞ (fun x => B' i x μ) (A.domain i))
    {ι : Type*} {l : Filter ι} [l.NeBot] {τs : ι → FrameZeroForm A}
    (hiso : ∀ k, P.IsBundleIso Q (τs k)) (hcompat : ∀ k, L.IsCompatible L' T (τs k))
    (hconv : ∀ i, ∀ C, IsCompact C → C ⊆ A.domain i → ∀ ε > 0, ∀ᶠ k in l, ∀ x ∈ C, ∀ μ,
      ‖τs k i x * B' i x μ * star (τs k i x) - pderiv μ (τs k i) x * star (τs k i x) -
        B i x μ‖ < ε) :
    ∃ τ, P.IsBundleIso Q τ ∧ Carries τ B' B ∧ L.IsCompatible L' T τ := by
  set 𝒰 := Ultrafilter.of l
  have hunit : ∀ k i, ∀ x ∈ A.domain i, τs k i x ∈ unitary End3 := fun k i x hx =>
    Unitary.mem_iff.2 ⟨((hiso k).2.1 i x hx).1, mul_star_of_isRotation ((hiso k).2.1 i x hx)⟩
  have hpar : ∀ i, IsNearlyParallel (𝒰 : Filter ι) (A.domain i) (B' i) (B i) fun k => τs k i := by
    refine fun i => ⟨fun k => (hiso k).1 i,
      fun k x hx => (CStarRing.norm_of_mem_unitary (hunit k i x hx)).le, fun C hC hCs ε hε => ?_⟩
    refine ((hconv i C hC hCs ε hε).filter_mono (Ultrafilter.of_le l)).mono
      fun k hk x hx μ => ?_
    have h := hk x hx μ
    rw [← CStarRing.norm_mul_mem_unitary _ (hunit k i x (hCs hx)), sub_mul, sub_mul] at h
    simp only [mul_assoc, (Unitary.mem_iff.1 (hunit k i x (hCs hx))).1, mul_one] at h
    rw [norm_sub_rev, sub_right_comm]
    exact h.le
  set τ : FrameZeroForm A := fun i x => limUnder (𝒰 : Filter ι) fun k => τs k i x
  have hlim : ∀ i, ∀ x ∈ A.domain i, IsRotation (τ i x) ∧
      Tendsto (fun k => τs k i x) (𝒰 : Filter ι) (𝓝 (τ i x)) := fun i x hx => by
    obtain ⟨a, -, ha⟩ := isCompact_setOf_isRotation.ultrafilter_le_nhds
      (𝒰.map fun k => τs k i x) (tendsto_principal.2 (Eventually.of_forall fun k =>
        (hiso k).2.1 i x hx))
    have h := tendsto_nhds_limUnder ⟨a, ha⟩
    exact ⟨isCompact_setOf_isRotation.isClosed.mem_of_tendsto h
      (Eventually.of_forall fun k => (hiso k).2.1 i x hx), h⟩
  choose u hu using hcompat
  set v : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ] :=
    fun p q x y => limUnder (𝒰 : Filter ι) fun k => u k p q x y
  have hv : ∀ p ∈ L.pieces, ∀ q ∈ L'.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2,
      A.chart p.1 x = A.chart q.1 y → A.chart p.1 x ∈ T →
        LiftsRotation (v p q x y) (Q.transition p.1 q.1 x y * τ p.1 x) ∧
          Tendsto (fun k => u k p q x y) (𝒰 : Filter ι) (𝓝 (v p q x y)) := by
    intro p hp q hq x hx y hy e eT
    have hl := fun k => (hu k).1 p hp q hq x hx y hy e eT
    obtain ⟨a, -, ha⟩ := (isCompact_sphere (0 : ℍ[ℝ]) 1).ultrafilter_le_nhds
      (𝒰.map fun k => u k p q x y) (tendsto_principal.2 (Eventually.of_forall fun k => by
        simpa using (hl k).1))
    have h := tendsto_nhds_limUnder ⟨a, ha⟩
    exact ⟨isClosed_setOf_liftsRotation.mem_of_tendsto (h.prodMk_nhds
      ((hlim p.1 x ((L.isOpen_piece p hp).2 x hx).1.1).2.const_mul _))
        (Eventually.of_forall hl), h⟩
  refine ⟨τ, ⟨fun i => contDiffOn_frameLimit (A.isOpen_domain i) (hB' i) (hB i) (hpar i)
    fun x hx => (hlim i x hx).2, fun i x hx => (hlim i x hx).1, fun i j x y hx hy e => ?_⟩,
    fun i x hx μ => ?_, v, fun p hp q hq x hx y hy e eT => (hv p hp q hq x hx y hy e eT).1,
    fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e₁ e₂ eT => ?_,
    fun p hp q hq U ψ hψ r hr => ?_⟩
  · exact tendsto_nhds_unique (((hlim i x hx.1).2.const_mul _).congr fun k =>
      (hiso k).2.2 i j x y hx hy e) ((hlim j y hy.1).2.mul_const _)
  · rw [pderiv, (hasFDerivAt_frameLimit (A.isOpen_domain i) (fun ν => (hB' i ν).continuousOn)
      (fun ν => (hB i ν).continuousOn) (hpar i) (fun y hy => (hlim i y hy).2) hx).fderiv,
      ofCoordValues_single, sub_sub_cancel]
  · refine tendsto_nhds_unique (((hv p' hp' q' hq' x' hx' y' hy' (e.symm.trans e₂)
      (e ▸ eT)).2.mul_const _).congr fun k => (hu k).2.1 p hp p' hp' q hq q' hq' x hx x' hx' y hy
        y' hy' e e₁ e₂ eT) ((hv p hp q hq x hx y hy e₁ eT).2.const_mul _)
  · exact (continuousAt_limit_lift hT (fun k => (hiso k).2.1) (fun k => (hu k).1)
      (fun k => (hu k).2.2) (fun i x hx => exists_eventually_lipschitz (A.isOpen_domain i)
        (fun ν => (hB' i ν).continuousOn) (fun ν => (hB i ν).continuousOn) (hpar i) hx)
      hp hq hψ (fun z hz => (hv p hp q hq z hz.1.2 _ hz.2.1 (hψ.2.2.2.2 z hz.1.1).symm hz.2.2).2)
      hr).continuousWithinAt

end GaugeAnalysis

end
