/-
First lemmas: weighted divergences.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.End
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Gradient

/-!
# Weighted divergences: first lemmas
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear
  NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M (n + 1)} {T' : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J} {Φ' : κ → T'.End J}

/-- The gradient of a function which depends on the time only on an end. -/
theorem MetricFrame.End.gradient_map (e : T.End J) {φ : M → ℝ} {f : ℝ → ℝ}
    (hf : ∀ p ∈ e.map.source, φ (e.map p) = f p.1) {p : ℝ × e.Slice} (hp : p ∈ e.map.source)
    (hφ : MDifferentiableAt I 𝓘(ℝ) φ (e.map p)) {t : ℝ} (ht : HasDerivAt f t p.1) :
    (trivial T ℝ).gradient φ (e.map p) = EuclideanSpace.single 0 t := by
  have h1 : φ ∘ e.map =ᶠ[𝓝 p] fun q => f q.1 := by
    filter_upwards [e.map.open_source.mem_nhds hp] with q hq using hf q hq
  have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) (fun q : ℝ × e.Slice => f q.1) p :=
    (ht.differentiableAt.mdifferentiableAt).comp p mdifferentiableAt_fst
  have h3 (i : Fin (n + 1)) : frameDeriv T.frame i φ (e.map p) =
      frameDeriv (cylinderFrame e.frame.frame) i (fun q => f q.1) p := by
    rw [← e.isIdentification.frameDeriv_comp hp i hφ, frameDeriv, h1.mfderiv_eq]
    rfl
  ext i
  rw [gradient_apply, deriv_trivial, h3]
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [frameDeriv_cylinderFrame_zero h2]
    simpa using ht.deriv
  · rw [frameDeriv_cylinderFrame_succ h2]
    simpa using frameDeriv_fun_const e.frame.frame i (f p.1) p.2

end FurtherProofs.InstantonKnot
