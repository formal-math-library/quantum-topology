/-
Sequential compactness of the critical connections of sums of cylinder functions.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.TransverseCurve
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.GradientLipschitz
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.CombinationBounds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Limits

/-!
# Limits of critical connections of combinations

Critical connections for convergent coefficients subconverge, after automorphisms, to a critical
connection for the limit of the coefficients.

## Main results

* `FurtherProofs.InstantonKnot.eventually_isFrameBound_of_tendstoNear`: limits in the charts are
  uniform on the patches.
* `FurtherProofs.InstantonKnot.tendsto_gradient`: gradients are continuous.
* `FurtherProofs.InstantonKnot.exists_criticalLimit_combination`: the limit.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis SmoothConvergence
open InstantonFloer.Admissible (IsTransverseCurve)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord 3) M]
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {P : BifoldBundle A} {s : Finset (Patch A)}

/-- Limits with all derivatives in the charts are uniform on the patches. -/
theorem eventually_isFrameBound_of_tendstoNear {ι : Type*} {l : Filter ι}
    {B : ι → FrameOneForm A} {B₀ : FrameOneForm A}
    (h : ∀ i μ, ∀ x ∈ A.domain i, TendstoNear l (fun n y => B n i y μ) (fun y => B₀ i y μ) x)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in l, IsFrameBound s (B n - B₀) ε := by
  have key : ∀ a ∈ s, ∀ᶠ n in l, ∀ μ, ∀ x ∈ closure (cube 3 (1 / 2)),
      ‖B n a.index (a.toFun x) μ - B₀ a.index (a.toFun x) μ‖ ≤ ε := fun a _ =>
    eventually_all.2 fun μ => by
      have h1 := tendstoUniformlyOn_of_tendstoNear (Patch.isCompact_closure_cube (1 / 2))
        (f := fun n x => B n a.index (a.toFun x) μ) fun x hx =>
          (h a.index μ _ (a.mapsTo (closure_halfCube_subset a hx)).1).comp_right a.isOpen_source
            (closure_halfCube_subset a hx) a.contDiffOn_toFun
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 h1 ε hε] with n hn x hx
      rw [← dist_eq_norm, dist_comm]
      exact (hn x hx).le
  exact ((Finset.eventually_all s).2 key).mono fun n hn a ha x hx μ => hn a ha μ x hx

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] {U w : Set M} (g : BifoldMetric A)
  (L : SpinLift P (U \ (∅ ∪ w)))

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The difference of two one-forms. -/
theorem isOneForm_sub_of_isOneForm {a b : FrameOneForm A} (ha : P.IsOneForm a)
    (hb : P.IsOneForm b) : P.IsOneForm (a - b) := by
  simpa [sub_eq_add_neg] using isOneForm_add ha (isOneForm_smul (-1) hb)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- Bounds on the patches bound the components at each point of each chart. -/
theorem exists_norm_apply_le (hs : ∀ p : M, ∃ a ∈ s, p ∈ a.point '' cube 3 (1 / 2))
    (P : BifoldBundle A) {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) :
    ∃ K, 0 ≤ K ∧ ∀ b N, P.IsOneForm b → 0 ≤ N → IsFrameBound s b N → ∀ μ, ‖b i x μ‖ ≤ K * N := by
  obtain ⟨D, hD0, hD⟩ := exists_isPatchBound s
  obtain ⟨C, hC0, hC⟩ := exists_bound_chart (S := (∅ : Set M)) (s := (s : Set (Patch A)))
    (fun p _ => hs p) P i isCompact_singleton
      (singleton_subset_iff.2 (Marking.isRegularPoint_of_mem_domain hx))
  exact ⟨C * D, by positivity, fun b N hb hN h μ =>
    (hC b _ hb (by positivity) (hD b N hN h) x rfl μ).trans_eq (by ring)⟩

/-- **The gradient of a perturbation is continuous.** -/
theorem tendsto_gradient (hs : ∀ p : M, ∃ a ∈ s, p ∈ a.point '' cube 3 (1 / 2))
    (π : Perturbation A U w) {ι : Type*} {l : Filter ι} {B : ι → FrameOneForm A}
    {B₀ : FrameOneForm A} (hB : ∀ n, P.IsConnection (B n)) (hB₀ : P.IsConnection B₀)
    (h : ∀ i μ, ∀ x ∈ A.domain i, TendstoNear l (fun n y => B n i y μ) (fun y => B₀ i y μ) x)
    {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) (μ : Fin 3) :
    Tendsto (fun n => π.gradient g L (B n) i x μ) l (𝓝 (π.gradient g L B₀ i x μ)) := by
  obtain ⟨K, hK0, hK⟩ := exists_isFrameBound_gradient_sub (g := g) hs π L
  obtain ⟨C, hC0, hC⟩ := exists_norm_apply_le hs P hx
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set δ := ε / (C * K + 1)
  have hδ : 0 < δ := by positivity
  filter_upwards [eventually_isFrameBound_of_tendstoNear (s := s) h hδ] with n hn
  have h1 := hC _ _ (isOneForm_sub_of_isOneForm (isOneForm_gradient π g L (hB n))
    (isOneForm_gradient π g L hB₀)) (by positivity) (hK _ _ _ hB₀ (hB n) hδ.le hn) μ
  rw [dist_eq_norm]
  refine h1.trans_lt ?_
  have h2 : (C * K + 1) * δ = ε := mul_div_cancel₀ _ (by positivity)
  nlinarith

variable [CompactSpace M] {θ : M → ℂ} {N : ℕ} (D : Fin N → CylinderDatum A univ w)

/-- **Critical connections subconverge** if the coefficients converge. -/
theorem exists_criticalLimit_combination {L : SpinLift P (univ \ (∅ ∪ w))}
    (hwθ : IsTransverseCurve (𝓡 3) θ w) (hL : L.IsMarking univ w) {c : ℕ → Fin N → ℝ}
    {c₀ : Fin N → ℝ} (hc : Tendsto c atTop (𝓝 c₀)) {B : ℕ → FrameOneForm A}
    (hB : ∀ n, B n ∈ criticalForms g (combination D (c n)) L) :
    ∃ (φ : ℕ → ℕ) (τ : ℕ → FrameZeroForm A) (B₀ : FrameOneForm A), StrictMono φ ∧
      (∀ n, P.IsBundleIso P (τ n) ∧ L.IsCompatible L (univ \ (∅ ∪ w)) (τ n)) ∧
      B₀ ∈ criticalForms g (combination D c₀) L ∧ ∀ i μ, ∀ x ∈ A.domain i, TendstoNear atTop
        (fun n y => Marking.carriedForm (τ n) (B (φ n)) i y μ) (fun y => B₀ i y μ) x := by
  obtain ⟨s, hs⟩ := exists_finite_patches A
  obtain ⟨K, hK⟩ := (Metric.isBounded_range_of_tendsto c hc).exists_norm_le
  have hK' : ∀ n j, |c n j| ≤ K := fun n j =>
    (norm_le_pi_norm (c n) j).trans (hK _ (mem_range_self n))
  choose u hu using fun n (a : Patch A) => a.exists_isGauge (hB n).1
  obtain ⟨φ, τ, B₀, hφ, hτ, hB₀, hnear⟩ := exists_limit_of_isBoundedFamily hs
    (Marking.exists_finite_markings hwθ P) hL (fun n => (hB n).1) hu fun k a ha μ r hr =>
      (isBoundedFamily_critical_combination (s := (s : Set (Patch A))) hs g L D hK' hB
        (fun n a _ => hu n a) k a ha r hr μ).1
  refine ⟨φ, τ, B₀, hφ, hτ, ⟨hB₀, fun i x hx => funext fun μ => ?_⟩, hnear⟩
  have hC : ∀ n, Marking.carriedForm (τ n) (B (φ n)) ∈
      criticalForms g (combination D (c (φ n))) L := fun n =>
    mem_criticalSet_carriedForm (hB _) (hτ n).1 (hτ n).2
  have hcφ := tendsto_pi_nhds.1 (hc.comp hφ.tendsto_atTop)
  have hgrad := tendsto_finsetSum Finset.univ fun j _ => (hcφ j).smul
    (tendsto_gradient g L hs [(1, D j)] (fun n => (hC n).1) hB₀ hnear hx μ)
  have key : ∀ {B : FrameOneForm A} (_ : P.IsConnection B) (c : Fin N → ℝ),
      vectorField g (combination D c) L B i x μ = starTwo g (curvature B) i x μ +
        ∑ j, c j • Perturbation.gradient [(1, D j)] g L B i x μ := fun hB c => by
    simp [vectorField, gradient_combination g L D c hB, Finset.sum_apply]
  rw [key hB₀]
  refine tendsto_nhds_unique
    ((tendsto_starTwo_curvature g (fun d => hnear i d x hx) μ).add hgrad)
    (tendsto_const_nhds.congr fun n => ?_)
  exact (congrFun ((hC n).2 i x hx) μ).symm.trans (key (hC n).1 _)

end FurtherProofs.InstantonKnot

end
