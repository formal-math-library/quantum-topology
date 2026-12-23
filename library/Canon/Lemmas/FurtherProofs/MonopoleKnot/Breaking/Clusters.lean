/-
Paths of pairs which are near stationary pairs at each time stay near one cluster of them.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.QuietTimes
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Paths near clusters

A path of pairs that is near some pair of a set at each time, up to gauge transformations, cannot
jump from one cluster of these pairs to another one.

## Main results

* `FurtherProofs.MonopoleKnot.IsNearPair.trans`: pairs near the same pair are near each other.
* `FurtherProofs.MonopoleKnot.eq_of_forall_isNearPair`: paths stay near one cluster.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {k : ℕ} {ρ ρ' : ℝ} {x x' y : MonopoleFloer.Field Y}

/-- Pairs which are near each other in one norm are so in the norms of lower order. -/
theorem IsNearPair.mono (h : IsNearPair he u k ρ y x) {j : ℕ} (hj : j ≤ k) (hρ : ρ ≤ ρ') :
    IsNearPair he u j ρ' y x :=
  h.imp fun _ h => ⟨h.1, (fieldNorm_mono hj _).trans (h.2.trans hρ)⟩

variable [CompactSpace Y] (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- **Pairs near the same pair** are near each other in square mean. -/
theorem IsNearPair.trans (h : IsNearPair he u 0 ρ y x) (h' : IsNearPair he u 0 ρ' y x')
    (hy : IsSmoothField y) (hx : IsSmoothField x) (hx' : IsSmoothField x') :
    IsNearPair he u 0 (ρ + ρ') x x' := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨g, hg, h⟩ := h
  obtain ⟨g', hg', h'⟩ := h'
  have hk := mul_mem_gaugeGroup (inv_mem_gaugeGroup hg) hg'
  have hgy := isSmoothField_gaugeField hn hg hy
  refine ⟨_, hk, (fieldNorm_sub_le he (isSmoothField_gaugeField hn hk hx)
    (isSmoothField_gaugeField hn hg' hy) hx' 0).trans (add_le_add (le_of_eq_of_le ?_ h) h')⟩
  have h1 : gaugeField he u (fun y => (g y)⁻¹ * g' y) (gaugeField he u g y) =
      gaugeField he u g' y := by
    rw [gaugeField_gaugeField hu0 hk hg]
    refine congrArg (gaugeField he u · y) (funext fun y => mul_inv_cancel_left₀ ?_ _)
    exact norm_ne_zero_iff.1 (by simp [hg.2 y])
  have h2 := gaugeField_add_smul (he := he) (u := u) (g := fun y => (g y)⁻¹ * g' y)
    (gaugeField he u g y) (x - gaugeField he u g y) 1
  rw [one_smul, one_smul, add_sub_cancel, h1] at h2
  rw [h2, add_sub_cancel_left, fieldNorm_zero_turnField hu0 hk, fieldNorm_sub_comm he hx hgy]

/-- Nearness in square mean is symmetric. -/
theorem IsNearPair.symm (h : IsNearPair he u 0 ρ y x) (hy : IsSmoothField y)
    (hx : IsSmoothField x) : IsNearPair he u 0 ρ x y :=
  (h.trans hu hu0 ⟨_, const_mem_gaugeGroup norm_one, by rw [gaugeField_one, sub_self,
    fieldNorm_zero_right]⟩ hy hx hy).mono le_rfl (add_zero ρ).le

/-- **Pairs that are as near as we like** are gauge equivalent. -/
theorem exists_gaugeField_eq_of_forall_isNearPair [T2Space Y] (hy : IsSmoothField y)
    (hx : IsSmoothField x) (h : ∀ ρ > 0, IsNearPair he u 0 ρ y x) :
    ∃ g ∈ gaugeGroup Y, gaugeField he u g y = x := by
  choose g hg h using fun n : ℕ => h _ (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  exact exists_gaugeField_eq_of_tendsto hu hu0 hx hy hg
    (squeeze_zero (fun _ => Real.sqrt_nonneg _) h tendsto_one_div_add_atTop_nhds_zero_nat)

/-- Gauge transformations keep convergence. -/
theorem tendsto_fieldNorm_gaugeField [T2Space Y] {ι : Type*} {l : Filter ι} {g : Y → ℂ}
    (hg : g ∈ gaugeGroup Y) {z : ι → MonopoleFloer.Field Y} (hz : ∀ i, IsSmoothField (z i))
    (hx : IsSmoothField x) (k : ℕ) (h : Tendsto (fun i => fieldNorm e k (z i - x)) l (𝓝 0)) :
    Tendsto (fun i => fieldNorm e k (gaugeField he u g (z i) - gaugeField he u g x)) l (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := exists_fieldNorm_turnField_le (he := he) hu hu0 k
    (max (fieldNorm e k x) (fieldNorm e k (gaugeField he u g x)))
  have h1 := h.const_mul C
  rw [mul_zero] at h1
  refine squeeze_zero (fun n => Real.sqrt_nonneg _) (fun n => ?_) h1
  have h2 := gaugeField_add_smul (he := he) (u := u) (g := g) x (z n - x) 1
  rw [one_smul, one_smul, add_sub_cancel] at h2
  rw [h2, add_sub_cancel_left]
  exact hC g hg x hx (le_max_left _ _) (le_max_right _ _) _ ⟨(hz n).1.sub hx.1, (hz n).2.sub hx.2⟩

/-- **Paths stay near one cluster of pairs** if they are near some pair in `S` at each time.  The
clusters are given by a function which takes the same value at pairs that are near each other, up to
gauge transformations. -/
theorem eq_of_forall_isNearPair {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    (hρ : 0 < ρ) {I : Set ℝ} (hI : I.OrdConnected) {S : Set (MonopoleFloer.Field Y)}
    (hS : ∀ x ∈ S, IsSmoothField x) (h : ∀ s ∈ I, ∃ x ∈ S, IsNearPair he u 0 ρ (z s) x) {α : Type*}
    {L : MonopoleFloer.Field Y → α}
    (hL : ∀ x ∈ S, ∀ x' ∈ S, IsNearPair he u 0 (3 * ρ) x x' → L x = L x') {s s' : ℝ} (hs : s ∈ I)
    (hs' : s' ∈ I) (hx : x ∈ S) (hx' : x' ∈ S) (hsx : IsNearPair he u 0 ρ (z s) x)
    (hsx' : IsNearPair he u 0 ρ (z s') x') : L x = L x' := by
  have hzs := isSmoothField_slice hz
  -- near one time
  have key (s : ℝ) : ∀ᶠ s' in 𝓝 s, ∀ x ∈ S, ∀ x' ∈ S, IsNearPair he u 0 ρ (z s) x →
      IsNearPair he u 0 ρ (z s') x' → L x = L x' := by
    have h1 : ∀ᶠ s' in 𝓝 s, fieldNorm e 0 (z s' - z s) < ρ := by
      have h1 := (continuous_fieldNorm_family he (z := fun s' => z s' - z s)
        ⟨hz.1.sub ((hzs s).1.comp contMDiff_snd), hz.2.sub ((hzs s).2.comp contMDiff_snd)⟩ 0)
      refine h1.continuousAt.eventually_lt_const ?_
      beta_reduce
      rwa [sub_self, fieldNorm_zero_right]
    filter_upwards [h1] with s' h2 x hx x' hx' hsx hsx'
    have h3 : IsNearPair he u 0 ρ (z s') (z s) :=
      ⟨_, const_mem_gaugeGroup norm_one, by rw [gaugeField_one]; exact h2.le⟩
    exact hL x hx x' hx' ((hsx.trans hu hu0 (h3.trans hu hu0 hsx' (hzs s') (hzs s) (hS x' hx'))
      (hzs s) (hS x hx) (hS x' hx')).mono le_rfl (by linarith))
  choose! c hc hc' using h
  have h2 : IsLocallyConstant fun s : I => L (c s) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun s => ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually (key s)] with s' hs'
    exact (hs' _ (hc s s.2) _ (hc s' s'.2) (hc' s s.2) (hc' s' s'.2)).symm
  have h3 (s) (hs : s ∈ I) (x) (hx : x ∈ S) (hsx : IsNearPair he u 0 ρ (z s) x) : L x = L (c s) :=
    (key s).self_of_nhds _ hx _ (hc s hs) hsx (hc' s hs)
  have h4 : L (c s) = L (c s') := by
    have := Subtype.preconnectedSpace hI.isPreconnected
    exact h2.apply_eq_of_preconnectedSpace ⟨s, hs⟩ ⟨s', hs'⟩
  exact (h3 s hs x hx hsx).trans (h4.trans (h3 s' hs' x' hx' hsx').symm)

end FurtherProofs.MonopoleKnot
