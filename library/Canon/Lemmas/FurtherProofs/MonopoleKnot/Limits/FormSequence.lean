/-
Local limits of monopoles where forms which converge perturb the equations.
-/
import Canon.Lemmas.Gauge.Patching.Extraction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.FormLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.FrameLimits

/-!
# Local limits for sequences of forms

The metrics of a smooth family converge, and the Seiberg-Witten equations are perturbed by any
sequence of forms which converges with all derivatives near a point.  Then monopoles of bounded
energy converge near this point, after gauge transformations and for a subsequence.

## Main results

* `SmoothConvergence.TendstoNearM.eventually`: convergence near a point is an open condition.
* `FurtherProofs.MonopoleKnot.SpincBundle.hasLocalLimit_of_tendsto`: local limits.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace SmoothConvergence

variable {ι : Type*} {l : Filter ι} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Functions which converge near a point converge near all points close to it. -/
theorem TendstoNearM.eventually {f : ι → M → V} {g : M → V} {x : M} (h : TendstoNearM I l f g x) :
    ∀ᶠ y in 𝓝 x, TendstoNearM I l f g y := by
  obtain ⟨O, hO, hx, hf, hg, hd⟩ := h
  filter_upwards [(isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source (I := I) x),
    (continuousAt_extChartAt x).preimage_mem_nhds (hO.mem_nhds hx)] with y hy hyO
  exact TendstoNearM.of_chart hy ⟨O, hO, hyO, hf, hg, hd⟩

end SmoothConvergence

namespace FurtherProofs.MonopoleKnot

open InstantonKnot SmoothConvergence

/-- Functions which converge near the points of a compact set are a Cauchy sequence. -/
theorem isSupCauchy_of_tendstoNearM {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ι : Type}
    [Fintype ι] {e : ι → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
    {f : ℕ → M → V} {g : M → V} {K : Set M} (hK : IsCompact K)
    (h : ∀ x ∈ K, TendstoNearM I atTop f g x) (k : ℕ) : IsSupCauchy e K k f := by
  have h1 (x : M) (hx : x ∈ K) : TendstoNearM I atTop (fun (p : ℕ × ℕ) y => f p.1 y - f p.2 y)
      (fun y => g y - g y) x := by
    have hf : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_fst
    have hs : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_snd
    have h2 : TendstoNearM I atTop (fun p : ℕ × ℕ => f p.1) g x :=
      (h x hx).comp_tendsto hf (Eventually.of_forall fun _ => rfl)
    have h3 : TendstoNearM I atTop (fun p : ℕ × ℕ => f p.2) g x :=
      (h x hx).comp_tendsto hs (Eventually.of_forall fun _ => rfl)
    exact h2.comp₂ h3 (Φ := fun a b => a - b) (contDiff_fst.sub contDiff_snd)
  refine (isSupClose_of_tendstoNearM he hK h1 k).congr fun p => congrArg (supSize e K k) ?_
  funext y
  simp

namespace SpincBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {S : SpincBundle T}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] in
/-- Sections which converge near the points of a compact set are Cauchy sequences in the frame of a
gauge. -/
private theorem isSupCauchy_read {r : ℕ → M → PairSpace} {r₀ : M → PairSpace} {k : T.Index}
    {e : Fin 4 → (x : T.piece k) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
    {L : Set (T.piece k)} (hL : IsCompact L) (h : ∀ y ∈ L, TendstoNearM I atTop
      (fun n => S.targets.read k (r n)) (S.targets.read k r₀) y) (j : ℕ) :
    IsSupCauchy e L j fun n (y : T.piece k) => S.targets.read k (r n) y :=
  isSupCauchy_of_tendstoNearM he hL (g := fun y : T.piece k => S.targets.read k r₀ y) (fun y hy =>
    TendstoNearM.comp_right (f := fun n => S.targets.read k (r n))
      (g := S.targets.read k r₀) (φ := (Subtype.val : T.piece k → M)) isOpen_univ (mem_univ y)
        contMDiff_subtype_val.contMDiffOn (h y hy)) j

/-- **Local limits for forms which converge**: near a point monopoles of bounded energy, for metrics
of a smooth family which converge and a sequence of forms which converges with all derivatives, have
a limit after gauge transformations. -/
theorem hasLocalLimit_of_tendsto {G : Λ → T.Stretch} (hG : MetricFrame.IsSmoothFamily G)
    {l : ℕ → Λ} {l₀ : Λ} (hl : Tendsto l atTop (𝓝 l₀)) {v : ℕ → M → PairSpace}
    (hv : ∀ n, S.pairs.IsSmooth (v n)) {K : Set M} (hK : IsCompact K) {x : M} (hx : K ∈ 𝓝 x)
    {r : ℕ → M → PairSpace} {r₀ : M → PairSpace} (hr : ∀ n, S.targets.IsSmooth (r n))
    (hr₀ : S.targets.TendstoSmoothlyAt atTop r r₀ x)
    (hr' : ∀ n y, (r n y).fst 0 = 0 ∧ (r n y).snd = 0)
    (heq : ∀ᶠ n in atTop, ∀ y ∈ K, S.theory.equation (G (l n)) (v n) y + r n y = 0) {B : ℝ}
    (hB : ∀ᶠ n in atTop, ∫ y in K,
      (S.energyDensity (fun y => (v n y).fst) y + ‖(v n y).snd‖ ^ 4) ∂T.volume ≤ B) :
    S.HasLocalLimit v x := by
  have he := (T.stretch (G l₀)).isLocalFrameOn_gaugeFrame (T.index x)
  exact hasLocalLimit_of_isSupCauchy hG hl hv hK hx hr
    (TendstoNearM.eventually hr₀) (fun j L hL hLr => isSupCauchy_read (r := r)
      (r₀ := r₀) (k := T.index x) he hL (fun y hy => hLr (mem_image_of_mem _ hy)) j) hr' heq hB

end SpincBundle

end FurtherProofs.MonopoleKnot
