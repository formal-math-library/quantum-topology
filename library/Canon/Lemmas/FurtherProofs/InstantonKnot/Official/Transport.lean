/-
Parallel transport: its equation, its determinant and its change with the potential.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.RotationRetraction
import Canon.Lemmas.GaugeAnalysis.WebRotationFrames

/-!
# Transports for two potentials

Along a lift of the curve a transport solves a linear equation.  A transport for one potential times
a path which solves the equation of the difference, carried back to the start, is a transport for
the other.  Transports of rotations have determinant one at all times if they do at one time.

## Main results

* `GaugeAnalysis.FrameSystem.IsTransport.hasDerivAt`: the equation.
* `GaugeAnalysis.FrameSystem.IsTransport.mul_path`: the change of the potential.
* `GaugeAnalysis.isRotation_of_isTransport`: transports are rotations.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace GaugeAnalysis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {c : ℝ → M} {a b t : ℝ}

namespace FrameSystem.IsTransport

variable {ι : Type*} {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [StarRing 𝔸]
  {F : FrameSystem n I M ι 𝔸} {α α' : ι → Coord n → Coord n →L[ℝ] 𝔸} {u : ℝ → ι → Coord n → 𝔸}
  (hu : F.IsTransport α c a b u)
include hu

/-- The equation of a transport along a lift of the curve. -/
theorem hasDerivAt {j : ι} {γ : ℝ → Coord n} (ht : t ∈ Ioo a b) (hγ : ContDiffAt ℝ 1 γ t)
    (h : ∀ᶠ s in 𝓝 t, γ s ∈ F.dom j ∧ F.chart j (γ s) = c s) :
    HasDerivAt (fun s => u s j (γ s)) (-α j (γ t) (deriv γ t) * u t j (γ t)) t := by
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (Ioo_mem_nhds ht.1 ht.2) (inter_mem h (hγ.eventually (by simp))))
  have hs : ∀ s ∈ Icc (t - ε) (t + ε), s ∈ Ioo a b ∧ (γ s ∈ F.dom j ∧ F.chart j (γ s) = c s) ∧
      ContDiffAt ℝ 1 γ s := fun s hs => hball (by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith [hs.1, hs.2])
  exact (hu.2 (t - ε) (t + ε) j γ (hs _ ⟨le_rfl, by linarith⟩).1.1.le
    (hs _ ⟨by linarith, le_rfl⟩).1.2.le (fun s h' => (hs s h').2.2.contDiffWithinAt)
      fun s h' => (hs s h').2.1).2 t ⟨by linarith, by linarith⟩

/-- **The change of the potential.**  The transport for another potential is a product with a path
which solves the equation of the difference of the potentials, carried back to the start. -/
theorem mul_path {r β : ℝ → 𝔸} (hr : ∀ s ∈ Icc a b, HasDerivAt r (-(β s * r s)) s)
    (hβ : ∀ s ∈ Ioo a b, ∀ (j : ι) (γ : ℝ → Coord n), ContDiffAt ℝ 1 γ s →
      (∀ᶠ r in 𝓝 s, γ r ∈ F.dom j ∧ F.chart j (γ r) = c r) → u s j (γ s) * β s =
        (α' j (γ s) (deriv γ s) - α j (γ s) (deriv γ s)) * u s j (γ s)) :
    F.IsTransport α' c a b fun s j x => u s j x * r s := by
  refine ⟨fun s hs j k y hy z hz hj hk => ?_, fun a' b' j γ ha hb hγ hl => ⟨?_, fun s hs => ?_⟩⟩
  · simp only [hu.1 s hs j k y hy z hz hj hk, mul_assoc]
  · exact (hu.2 a' b' j γ ha hb hγ hl).1.mul fun s hs =>
      (hr s (Icc_subset_Icc ha hb hs)).continuousAt.continuousWithinAt
  · have hm := Icc_mem_nhds hs.1 hs.2
    have hs' : s ∈ Ioo a b := ⟨ha.trans_lt hs.1, hs.2.trans_le hb⟩
    refine (((hu.2 a' b' j γ ha hb hγ hl).2 s hs).mul
      (hr s (Ioo_subset_Icc_self hs'))).congr_deriv ?_
    have h := hβ s hs' j γ (hγ.contDiffAt hm) (eventually_of_mem hm hl)
    rw [mul_neg, ← mul_assoc (u s j (γ s)), h]
    noncomm_ring

end FrameSystem.IsTransport

variable [IsManifold I ∞ M] {S : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A}
  {B : FrameOneForm A}

/-- **Transports are rotations** at all times if they are at one time. -/
theorem isRotation_of_isTransport (hB : P.IsConnection B) (hc : ContMDiff 𝓘(ℝ) I ∞ c)
    (hcov : ∀ t ∈ Icc a b, ∃ i, ∃ x ∈ (rotationFrames P).dom i, (rotationFrames P).chart i x = c t)
    {u : ℝ → A.Index → Coord n → End3}
    (hu : (rotationFrames P).IsTransport (formPotential B) c a b u) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) {i₀ i : A.Index} {x₀ x : Coord n}
    (hx₀ : A.IsRegularPoint i₀ x₀) (hx : A.IsRegularPoint i x) (h₀ : A.chart i₀ x₀ = c t₀)
    (h : A.chart i x = c t) (hrot : IsRotation (u t₀ i₀ x₀)) : IsRotation (u t i x) := by
  classical
  have hone : ∀ t ∈ Icc a b, ∀ i x, A.IsRegularPoint i x → A.chart i x = c t →
      star (u t i x) * u t i x = 1 := fun t ht i x hx h =>
    (hu.star_mul_eq hu (isPotential_formPotential hB) hc hcov ht ht₀ hx hx₀ h h₀).trans hrot.1
  set f : ℝ → ℝ := fun s => if h : ∃ i, ∃ x ∈ (rotationFrames P).dom i,
    (rotationFrames P).chart i x = c s then (u s h.choose h.choose_spec.choose).det else 0
  have hf : ∀ s ∈ Icc a b, ∀ i x, A.IsRegularPoint i x → A.chart i x = c s →
      f s = (u s i x).det := fun s hs i x hx hix => by
    have h : ∃ i, ∃ x ∈ (rotationFrames P).dom i, (rotationFrames P).chart i x = c s :=
      ⟨i, x, hx, hix⟩
    obtain ⟨hy, hjy⟩ := h.choose_spec.choose_spec
    simp only [f, dif_pos h]
    rw [hu.1 s hs i h.choose x hx _ hy hix hjy, det_mul_end,
      show ((rotationFrames P).trans i h.choose x h.choose_spec.choose).det = 1 from
        (P.isRotation i _ x _ hx hy (hix.trans hjy.symm)).2, one_mul]
  refine ⟨hone t ht i x hx h, ?_⟩
  rw [← hf t ht i x hx h, ← hrot.2, ← hf t₀ ht₀ i₀ x₀ hx₀ h₀]
  refine FrameSystem.eq_of_hasDerivAt_zero_on_lifts (F := rotationFrames P) hc hcov
    (fun k δ a' b' ha hb hδ hl => ?_) ht ht₀
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  have hcont : ContinuousOn f (Icc a' b') :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn (hu.2 a' b' k δ ha hb hδ hl).1).congr
      fun r hr => hf r (hsub hr) k _ (hl r hr).1 (hl r hr).2
  have hpm : ∀ r ∈ Icc a' b', f r = 1 ∨ f r = -1 := fun r hr => by
    have h := congrArg ContinuousLinearMap.det
      (hone r (hsub hr) k _ (hl r hr).1 (hl r hr).2)
    rw [det_mul_end, det_star_end, det_one_end, ← hf r (hsub hr) k _ (hl r hr).1 (hl r hr).2] at h
    exact mul_self_eq_one_iff.1 h
  refine ⟨hcont, fun r hr => (hasDerivAt_const r (f r)).congr_of_eventuallyEq ?_⟩
  have hrm := Icc_mem_nhds hr.1 hr.2
  filter_upwards [hrm, (hcont.continuousAt hrm).eventually
    (Metric.ball_mem_nhds (f r) one_pos)] with s hs hs'
  rw [Real.dist_eq] at hs'
  rcases hpm s hs with h1 | h1 <;> rcases hpm r (Ioo_subset_Icc_self hr) with h2 | h2 <;>
    rw [h1, h2] at hs' ⊢ <;> norm_num at hs'

end GaugeAnalysis
