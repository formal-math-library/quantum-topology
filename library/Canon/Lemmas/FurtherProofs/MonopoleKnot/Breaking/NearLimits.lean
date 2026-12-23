/-
Stationary pairs near a given pair, for perturbations that converge.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.ZeroLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Clusters

/-!
# Stationary pairs that tend to a pair

The stationary pairs of perturbations which converge subconverge with all derivatives, up to gauge
transformations.  So if they tend to a given pair in square mean, then they do so with all
derivatives.

## Main result

* `FurtherProofs.MonopoleKnot.IsTameFamily.exists_subseq_of_isNearPair`
-/

open scoped ContDiff Topology
open Set Manifold Filter MonopoleFloer
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {p : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- **Stationary pairs that tend to a pair** in square mean, up to gauge transformations, do so with
all derivatives. -/
theorem IsTameFamily.exists_subseq_of_isNearPair (hp : IsTameFamily he u ⊤ fun n _ => p n)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (hlim : ∀ x, IsSmoothField x → Tendsto (fun n => fieldNorm e 0 (p n x - q x)) atTop (𝓝 0))
    {y : ℕ → MonopoleFloer.Field Y} (hy : ∀ n, IsStationary he u (p n) (y n))
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (h : ∀ ρ > 0, ∀ᶠ n in atTop, IsNearPair he u 0 ρ (y n) x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧ ∀ k,
      Tendsto (fun n => fieldNorm e k (gaugeField he u (g n) (y (φ n)) - x)) atTop (𝓝 0) := by
  obtain ⟨φ, hφ, g, hg, w, hw, -, hgw⟩ := hp.exists_subseq_gradient_eq_zero hu hu0 hq hlim
    (fun n => (hy n).smooth) fun n => (hy n).gradient_eq_zero
  obtain ⟨f, hf, rfl⟩ := exists_gaugeField_eq_of_forall_isNearPair hu hu0 hw hx fun ρ hρ => by
    obtain ⟨n, h1, h2⟩ := (((hgw 0).eventually_le_const (half_pos hρ)).and
      (hφ.tendsto_atTop.eventually (h _ (half_pos hρ)))).exists
    exact (IsNearPair.trans hu hu0 ⟨_, hg n, h1⟩ h2 (hy (φ n)).smooth hw hx).mono le_rfl
      (add_halves ρ).le
  refine ⟨φ, hφ, fun n y => g n y * f y, fun n => mul_mem_gaugeGroup (hg n) hf, fun k => ?_⟩
  have h1 := tendsto_fieldNorm_gaugeField (he := he) hu hu0 hf (fun n => isSmoothField_gaugeField
    (contMDiff_direction he u hu hu0) (hg n) (hy (φ n)).smooth) hw k (hgw k)
  refine h1.congr fun n => ?_
  rw [gaugeField_gaugeField hu0 hf (hg n)]

end FurtherProofs.MonopoleKnot
