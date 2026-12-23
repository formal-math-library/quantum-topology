/-
Limits of monopole trajectories for perturbations that move in time.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.LimitFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Main

/-!
# Limits of trajectories for moving perturbations

Let perturbations that move in time converge.  Trajectories on the whole line with bounded energy
have a limit, which is a trajectory for the limit of the perturbations.

## Main results

* `FurtherProofs.MonopoleKnot.IsTameFamily.exists_subseq_isFlowOn`: trajectories on longer and
  longer intervals.
* `FurtherProofs.MonopoleKnot.IsTameFamily.exists_subseq_isFlowOn_univ`: trajectories on the line.
-/

open scoped ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hp : IsTameFamily he u ⊤ p)
  {q : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hq : ∀ z, IsSmoothFamily z → IsSmoothFamily fun t => q t (z t))
  (hpq : ∀ t x, IsSmoothField x → Tendsto (fun n => fieldNorm e 0 (p n t x - q t x)) atTop (𝓝 0))
  {z : ℕ → ℝ → MonopoleFloer.Field Y} {E : ℝ}
include hu hu0 hp hq hpq

/-- **Limits of trajectories for moving perturbations.**  Trajectories of bounded energy on longer
and longer intervals have a limit, up to gauge transformations that do not depend on the time. -/
theorem IsTameFamily.exists_subseq_isFlowOn (hz : ∀ n, IsSmoothFamily (z n))
    (hE : ∀ a b, a ≤ b → ∀ᶠ n in atTop, IsFlowOn he u (p n) (Icc a b) (z n) ∧
      ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧
      ∃ w, IsFlowOn he u q univ w ∧
        TendsToPath e univ (fun n t => gaugeField he u (g n) (z (φ n) t)) w := by
  obtain ⟨φ, hφ, g, hg, w, hw, hlim⟩ := hp.exists_tendsToPath he hu hu0 isClosed_univ
    ordConnected_univ univ_nonempty (E := fun _ _ => E) hz fun a _ b _ hab => hE _ _ (by linarith)
  have hgz (n : ℕ) : IsSmoothFamily fun t => gaugeField he u (g n) (z (φ n) t) :=
    isSmoothFamily_gaugeField he hu hu0 (hz _) (G := fun _ => g n) ((hg n).1.comp contMDiff_snd)
      fun _ => (hg n).2
  refine ⟨φ, hφ, g, hg, w, hp.isFlowOn_of_tendsToPath he hu hu0 hφ.tendsto_atTop hq hpq
    ordConnected_univ nontrivial_univ hgz hw hlim fun t _ => ?_, hlim⟩
  filter_upwards [hφ.tendsto_atTop.eventually (hE t t le_rfl)] with n hn
  exact (hn.1.gaugeField hu hu0 (hg n) fun s _ x hx =>
    hp.apply_gaugeField _ s _ (hg n) x hx).2 t ⟨le_rfl, le_rfl⟩

/-- **Limits of trajectories on the whole line.** -/
theorem IsTameFamily.exists_subseq_isFlowOn_univ (hz : ∀ n, IsFlowOn he u (p n) univ (z n))
    (hE : ∀ᶠ n in atTop, ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧
      ∃ w, IsFlowOn he u q univ w ∧
        TendsToPath e univ (fun n t => gaugeField he u (g n) (z (φ n) t)) w :=
  hp.exists_subseq_isFlowOn hu hu0 hq hpq (fun n => (hz n).1) fun a b hab =>
    hE.mono fun n hn => ⟨(hz n).mono (subset_univ _), hn a b hab⟩

end FurtherProofs.MonopoleKnot
