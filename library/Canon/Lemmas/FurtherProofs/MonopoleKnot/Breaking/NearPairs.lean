/-
The pairs near finitely many nondegenerate stationary pairs.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.IsolatedPairs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.HalfLine
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Gauge

/-!
# Near nondegenerate stationary pairs

The other stationary pairs may be degenerate.  Trajectories which stay near finitely many
nondegenerate ones, up to gauge transformations, tend to gauge transforms of them.

## Main definitions

* `FurtherProofs.MonopoleKnot.nearPairs he u x ρ`: the pairs near one of the pairs `x m`.

## Main results

* `FurtherProofs.MonopoleKnot.exists_isMorse_nearPairs`: the functional is Morse there.
* `FurtherProofs.MonopoleKnot.exists_tendsToField_of_mem_nearPairs`: the trajectories converge.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer
open SeibergWitten (contMDiff_direction spinorSMul)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The pairs whose distance from the pairs `x m` is at most `ρ` in square mean, up to gauge
transformations and limits. -/
def nearPairs (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) {G : Type*} (x : G → MonopoleFloer.Field Y) (ρ : ℝ) :
    Set (MonopoleFloer.Field Y) :=
  {y | ∀ ρ' > ρ, ∃ m, IsNearPair he u 0 ρ' y (x m)}

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {ρ : ℝ} {x y : MonopoleFloer.Field Y}

/-- Gauge transforms of pairs near `x` are near `x`. -/
theorem IsNearPair.gaugeField {k : ℕ} (h : IsNearPair he u k ρ y x) (hu0 : ∀ x, u x ≠ 0) {g : Y → ℂ}
    (hg : g ∈ gaugeGroup Y) : IsNearPair he u k ρ (gaugeField he u g y) x := by
  obtain ⟨g', hg', h⟩ := h
  have h1 := mul_mem_gaugeGroup (inv_mem_gaugeGroup hg) hg'
  refine ⟨_, h1, ?_⟩
  rw [gaugeField_gaugeField hu0 h1 hg]
  have h2 : (fun y => g y * ((g y)⁻¹ * g' y)) = g' := funext fun y =>
    mul_inv_cancel_left₀ (norm_ne_zero_iff.1 (by simp [hg.2 y])) _
  rwa [h2]

variable [CompactSpace Y] [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
include hu hu0

/-- **Paths which converge up to gauge transformations**, near the times `σ n`, are near the limit
at each time. -/
theorem TendsToPath.eventually_isNearPair {σ : ℕ → ℝ} {g : ℕ → Y → ℂ} (hg : ∀ n, g n ∈ gaugeGroup Y)
    {z : ℕ → ℝ → MonopoleFloer.Field Y} {w : ℝ → MonopoleFloer.Field Y}
    (h : TendsToPath e univ (fun n t => MonopoleFloer.gaugeField he u (g n) (z n (σ n + t))) w)
    (hz : ∀ n, IsSmoothFamily (z n)) (hw : IsSmoothFamily w) (k : ℕ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ∀ᶠ n in atTop, IsNearPair he u k r (z n (σ n + t)) (w t) := by
  filter_upwards [(h.tendsto_fieldNorm_gaugeField he hu hu0 hg hz hw (mem_univ t) (mem_univ (t + 1))
    le_rfl ⟨le_rfl, by linarith⟩ k).eventually_le_const hr] with n hn
  exact ⟨g n, hg n, hn⟩

omit [T2Space Y] in
/-- The pairs near given ones are a region. -/
theorem isRegion_nearPairs {G : Type*} {x : G → MonopoleFloer.Field Y}
    (hx : ∀ m, IsSmoothField (x m)) (ρ : ℝ) : IsRegion he u (nearPairs he u x ρ) where
  gaugeField_mem g hg y hy ρ' hρ' := (hy ρ' hρ').imp fun m hm => hm.gaugeField hu0 hg
  mem_of_near y hy h ρ' hρ' := by
    obtain ⟨z, hz, hzs, hzy⟩ := h 0 ((ρ' - ρ) / 2) (by linarith)
    obtain ⟨m, hm⟩ := hz (ρ + (ρ' - ρ) / 2) (by linarith)
    have h2 : IsNearPair he u 0 ((ρ' - ρ) / 2) z y :=
      ⟨_, const_mem_gaugeGroup norm_one, by rwa [gaugeField_one]⟩
    exact ⟨m, (h2.trans hu hu0 hm hzs hy (hx m)).mono le_rfl (by linarith)⟩

include hq

/-- The functional is Morse at gauge transforms. -/
protected theorem IsMorseAt.gaugeField (hx : IsMorseAt he u q x) {g : Y → ℂ}
    (hg : g ∈ gaugeGroup Y) : IsMorseAt he u q (gaugeField he u g x) := by
  have hn := contMDiff_direction he u hu hu0
  refine ⟨hx.toIsStationary.gaugeField hq hu0 hn hg, fun v hv h1 h2 => ?_⟩
  have hg' := inv_mem_gaugeGroup hg
  have hw := isSmoothField_turnField hn hg' hv
  have h3 := turnField_inv (he := he) hu0 hg v
  set w := turnField he u (fun y => (g y)⁻¹) v
  have h4 (w) : turnField he u g w = 0 → w = 0 := fun h => by
    have h5 := turnField_inv (he := he) hu0 hg' w
    simp only [inv_inv] at h5
    rw [← h5, h]
    exact Prod.ext rfl (funext fun y => by simp [turnField, spinorSMul])
  rw [← h3, orbitAdjoint_gaugeField hu0 hg] at h1
  rw [← h3, fieldDerivative_gradient_gaugeField hu0 hn hq hg hx.smooth hw] at h2
  rw [← h3, hx.eq_zero w hw h1 (h4 _ h2)]
  exact Prod.ext rfl (funext fun y => by simp [turnField, spinorSMul])

variable [ConnectedSpace Y] {G : Type*} [Finite G] {x : G → MonopoleFloer.Field Y}
  (hx : ∀ m, IsMorseAt he u q (x m))
include hx

/-- **The functional is Morse near nondegenerate stationary pairs**, and the stationary pairs there
are gauge transforms of them. -/
theorem exists_isMorse_nearPairs : ∃ ρ₀ > 0, (∀ y, IsStationary he u q y → ∀ m,
      IsNearPair he u 0 ρ₀ y (x m) → ∃ g ∈ gaugeGroup Y, gaugeField he u g y = x m) ∧
    ∀ ρ < ρ₀, IsMorse he u q (nearPairs he u x ρ) := by
  have hn := contMDiff_direction he u hu hu0
  choose r hr h using fun m => (hx m).exists_forall_isNearPair hu hu0 hq (hx m).smooth
  have hρr : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ m, ρ ∈ Ioc 0 (r m) :=
    eventually_all.2 fun m => Ioc_mem_nhdsGT (hr m)
  obtain ⟨ρ₀, hρr, hρ₀⟩ := (hρr.and self_mem_nhdsWithin).exists
  have h0 (y) (hy : IsStationary he u q y) (m) (hm : IsNearPair he u 0 ρ₀ y (x m)) :=
    h m y hy (hm.mono le_rfl (hρr m).2)
  refine ⟨ρ₀, hρ₀, h0, fun ρ hρ => ⟨isRegion_nearPairs hu hu0 (fun m => (hx m).smooth) ρ,
    fun y hy hy0 => ?_⟩⟩
  obtain ⟨m, hm⟩ := hy ρ₀ hρ
  obtain ⟨g, hg, h1⟩ := h0 y hy0 m hm
  rw [← gaugeField_inv_gaugeField (he := he) hu0 hg y, h1]
  exact (hx m).gaugeField hu hu0 hq (inv_mem_gaugeGroup hg)

omit [Finite G] hx in
/-- **Trajectories near nondegenerate stationary pairs** tend to gauge transforms of them. -/
theorem exists_tendsToField_of_mem_nearPairs {ρ₀ : ℝ} (hρ₀ : ∀ y, IsStationary he u q y → ∀ m,
      IsNearPair he u 0 ρ₀ y (x m) → ∃ g ∈ gaugeGroup Y, gaugeField he u g y = x m) {ρ : ℝ}
    (hρ : ρ < ρ₀) (hM : IsMorse he u q (nearPairs he u x ρ)) {I : Set ℝ}
    {w : ℝ → MonopoleFloer.Field Y} (hw : IsFlowOn he u (fun _ => q) I w) {E : ℝ}
    (hE : ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 w t) ^ 2 ≤ E) {l : Filter ℝ}
    (hl : l = atBot ∨ l = atTop) (hI : I ∈ l) (h : ∀ᶠ t in l, w t ∈ nearPairs he u x ρ) :
    ∃ m, ∃ g ∈ gaugeGroup Y, TendsToField e l w (gaugeField he u g (x m)) := by
  have hws := isSmoothField_slice hw.1
  obtain ⟨y, hy, hwy⟩ : ∃ y, IsStationary he u q y ∧ TendsToField e l w y := by
    rcases hl with rfl | rfl
    · obtain ⟨_, -, h1⟩ := hM.exists_tendsToField_atBot hu hu0 hq
      obtain ⟨b, hb⟩ := eventually_atBot.1 (h.and hI)
      obtain ⟨y, hy, hwy, -⟩ := h1 w b E fun a ha =>
        ⟨⟨hw.mono fun t ht => (hb t ht.2).2, fun t ht => (hb t ht.2).1⟩, hE a b ha⟩
      exact ⟨y, hy, hwy⟩
    · obtain ⟨_, -, h1⟩ := hM.exists_tendsToField_atTop hu hu0 hq
      obtain ⟨a, ha⟩ := eventually_atTop.1 (h.and hI)
      obtain ⟨y, hy, hwy, -⟩ := h1 w a E fun b hb =>
        ⟨⟨hw.mono fun t ht => (ha t ht.1).2, fun t ht => (ha t ht.1).1⟩, hE a b hb⟩
      exact ⟨y, hy, hwy⟩
  have hl' : l.NeBot := by
    rcases hl with rfl | rfl <;> infer_instance
  have h1 : y ∈ nearPairs he u x ρ := hM.mem_of_near y hy.smooth fun k ε hε =>
    let ⟨t, ht, hty⟩ := (h.and
      (((tendsToField_iff he hws hy.smooth).1 hwy k).eventually_le_const hε)).exists
    ⟨w t, ht, hws t, hty⟩
  obtain ⟨m, hm⟩ := h1 ρ₀ hρ
  obtain ⟨g, hg, h2⟩ := hρ₀ y hy m hm
  refine ⟨m, _, inv_mem_gaugeGroup hg, ?_⟩
  rwa [← h2, gaugeField_inv_gaugeField hu0 hg]

end FurtherProofs.MonopoleKnot
