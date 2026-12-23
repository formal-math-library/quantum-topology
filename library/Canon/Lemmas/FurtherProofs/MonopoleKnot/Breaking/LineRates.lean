/-
The rates along trajectories near nondegenerate stationary pairs.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.RateLimits
import Canon.Lemmas.MonopoleFloer.Push.Convergence
import Canon.Lemmas.MonopoleFloer.Push.RadialTame
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.LimitLines

/-!
# The rates along trajectories

Let trajectories for perturbations that converge be near finitely many nondegenerate monopoles at
all times which are far from finitely many.  Their limits after translations are flow lines between
monopoles, whose spinors have no zeros in time.  So the rates of the points on the blow-up over the
trajectories are bounded.

## Main result

* `FurtherProofs.MonopoleKnot.IsTameFamily.exists_forall_abs_rate_le`
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- **The rates along trajectories** which are near nondegenerate monopoles at all times far from
finitely many are bounded. -/
theorem IsTameFamily.exists_forall_abs_rate_le
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {p : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hp : IsTameFamily he u ⊤ fun n _ => p n) {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hq : IsTame he u q)
    (hpq : ∀ x, IsSmoothField x → Tendsto (fun n => fieldNorm e 0 (p n x - q x)) atTop (𝓝 0))
    {G : Type*} {x : G → MonopoleFloer.Field Y} (hx : ∀ m, IsSmoothField (x m))
    (hx0 : ∀ m, (x m).2 ≠ 0) {ρ₀ : ℝ} (hρ₀ : ∀ y, IsStationary he u q y → ∀ m,
      IsNearPair he u 0 ρ₀ y (x m) → ∃ g ∈ gaugeGroup Y, gaugeField he u g y = x m) {ρ : ℝ}
    (hρ : ρ < ρ₀) (hM : IsMorse he u q (nearPairs he u x ρ)) {z : ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : ∀ n, IsFlowOn he u (fun _ => p n) univ (z n)) (hz0 : ∀ n t, (z n t).2 ≠ 0) {E : ℝ}
    (hE : ∀ n a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E) {ι : Type*}
    [Finite ι] {τ : ι → ℕ → ℝ} {R : ℝ} (hR : ∀ᶠ n in atTop, ∀ s, (∀ i, R ≤ |s - τ i n|) →
      ∃ m, IsNearPair he u 0 ρ (z n s) (x m)) :
    ∃ L, ∀ᶠ n in atTop, ∀ t, |rate he u q (blowUp e (z n t))| ≤ L := by
  by_contra! H
  obtain ⟨χ, hχ, h1⟩ := extraction_forall_of_frequently fun n : ℕ => H n
  choose σ hσ using h1
  obtain ⟨φ, hφ, g, hg, m, m', g₁, g₂, w, hg₁, hg₂, hw, hlim⟩ :=
    (hp.comp hχ.tendsto_atTop).exists_subseq_isFlowLine hu hu0 hq
      (fun x hx => (hpq x hx).comp hχ.tendsto_atTop) hx hρ₀ hρ hM (fun n => hz (χ n))
      (fun n => hE (χ n)) (τ := fun i n => τ i (χ n)) (hχ.tendsto_atTop.eventually hR) σ
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  have hw0 : (w 0).2 ≠ 0 := by
    refine hw.spinor_ne_zero hu hu0 hq (fun h => hx0 m (funext fun y => norm_eq_zero.1 ?_)) 0
    rw [← norm_gaugeField_snd he hu0 hg₁, h, Pi.zero_apply, norm_zero]
  have hws := isSmoothField_slice hw.smooth
  have hzs (n : ℕ) := isSmoothField_slice (hz n).1
  have hc (n : ℕ) := isConfiguration_blowUp he (hzs (χ (φ n)) (σ (φ n))) (hz0 _ _)
  have h2 : TendsToPair e (fun n => (blowUp e (z (χ (φ n)) (σ (φ n)))).gauge (e := e) he u (g n))
      (blowUp e (w 0)) := by
    refine tendsToPair_blowUp he (fun n => (hc n).1.gauge hn (hg n) hu0) (fun n => (hc n).2.ne')
      (hws 0) hw0 fun k => ?_
    have h3 := hlim.tendsto_fieldNorm_gaugeField he hu hu0 hg (fun n => (hz (χ (φ n))).1) hw.smooth
      (mem_univ 0) (mem_univ 1) (by norm_num) (left_mem_Icc.2 zero_le_one) k
    simpa only [add_zero, blowDown_gauge, blowDown_blowUp he (hzs _ _) (hz0 _ _)] using h3
  have h3 := (h2.tendsto_rate hu hu0 hq (.of_forall fun n => (hc n).1.gauge hn (hg n) hu0)
    (isConfiguration_blowUp he (hws 0) hw0).1).abs
  simp only [rate_gauge hu hu0 hq (hg _) (hc _).1.1] at h3
  exact not_tendsto_atTop_of_tendsto_nhds h3 (tendsto_atTop_mono (fun n => (hσ (φ n)).le)
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ.tendsto_atTop))

end FurtherProofs.MonopoleKnot
