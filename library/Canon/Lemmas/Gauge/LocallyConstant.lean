/-
Locally constant gauge transformations.
-/
import Canon.Lemmas.Gauge.Stabilizer
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Locally constant gauge transformations

The derivative of a locally constant gauge transformation vanishes, so that in a complete algebra
a locally constant gauge transformation with central values fixes every connection.  On a
connected manifold the locally constant gauge transformations are the constant ones.  A
continuous map with values `1` and `-1` in the complex `2 × 2` matrices is locally constant.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The derivative of a locally constant gauge transformation vanishes. -/
theorem GaugeTransformation.mfderiv_eq_zero_of_isLocallyConstant (g : GaugeTransformation I M G)
    (hg : IsLocallyConstant g.toFun) (x : M) : mfderiv I 𝓘(ℝ, 𝔸) g x = 0 := by
  have hloc : g.toFun =ᶠ[nhds x] fun _ => g.toFun x :=
    (IsLocallyConstant.iff_eventually_eq g.toFun).mp hg x
  change mfderiv I 𝓘(ℝ, 𝔸) g.toFun x = 0
  rw [hloc.mfderiv_eq]
  exact mfderiv_const

/-- In a complete algebra, a locally constant gauge transformation whose values commute with
every element of `G` fixes every connection: on each connected component the centre of `G` acts
trivially on the connections. -/
theorem GaugeTransformation.carries_self_of_isLocallyConstant [CompleteSpace 𝔸]
    (g : GaugeTransformation I M G) (A : Connection I M G) (hg : IsLocallyConstant g.toFun)
    (hc : ∀ x : M, ∀ h ∈ G, g x * h = h * g x) : g.Carries A A := by
  rw [GaugeTransformation.carries_self_iff g A g.isUnit']
  intro x v
  rw [g.mfderiv_eq_zero_of_isLocallyConstant hg x]
  change (0 : 𝔸) = g x * A x ![v] - A x ![v] * g x
  rw [mul_comm_of_forall_mul_exp_comm fun t => hc x _ (A.mem_lieAlgebra' x ![v] t), sub_self]

/-- On a connected manifold a gauge transformation is locally constant with central values
exactly when it is a constant map with a central value. -/
theorem GaugeTransformation.isLocallyConstant_and_central_iff [PreconnectedSpace M]
    (g : GaugeTransformation I M G) :
    (IsLocallyConstant g.toFun ∧ ∀ x : M, ∀ h ∈ G, g x * h = h * g x) ↔
      ∃ c ∈ G, (∀ h ∈ G, c * h = h * c) ∧ ∀ x : M, g x = c := by
  constructor
  · rintro ⟨hloc, hc⟩
    rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
    · exact ⟨1, one_mem G, fun h _ => by rw [one_mul, mul_one], fun x => (hM.false x).elim⟩
    · exact ⟨g x₀, g.mem' x₀, hc x₀, fun x => hloc.apply_eq_of_preconnectedSpace x x₀⟩
  · rintro ⟨c, _, hc, hgc⟩
    refine ⟨IsLocallyConstant.of_constant _ fun x y => (hgc x).trans (hgc y).symm, fun x h hh => ?_⟩
    rw [hgc x]
    exact hc h hh

/-- A continuous map to the complex `2 × 2` matrices that takes only the values `1` and `-1` is
locally constant. -/
theorem isLocallyConstant_of_eq_one_or_neg_one {X : Type*} [TopologicalSpace X]
    {f : X → Matrix (Fin 2) (Fin 2) ℂ} (hf : Continuous f) (h : ∀ x, f x = 1 ∨ f x = -1) :
    IsLocallyConstant f := by
  have hne : (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ -1 := fun h1 => by
    have h00 := congrFun (congrFun h1 0) 0
    rw [Matrix.neg_apply, Matrix.one_apply_eq] at h00
    norm_num at h00
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  rcases h x with hx | hx
  · have hopen : IsOpen (f ⁻¹' {(-1 : Matrix (Fin 2) (Fin 2) ℂ)}ᶜ) :=
      isOpen_compl_singleton.preimage hf
    filter_upwards [hopen.mem_nhds (by rw [Set.mem_preimage, hx]; exact hne)] with y hy
    rcases h y with h1 | h1
    · rw [h1, hx]
    · exact absurd h1 hy
  · have hopen : IsOpen (f ⁻¹' {(1 : Matrix (Fin 2) (Fin 2) ℂ)}ᶜ) :=
      isOpen_compl_singleton.preimage hf
    filter_upwards [hopen.mem_nhds (by rw [Set.mem_preimage, hx]; exact hne.symm)] with y hy
    rcases h y with h1 | h1
    · exact absurd h1 hy
    · rw [h1, hx]

end Gauge
