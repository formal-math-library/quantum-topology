/-
Quotients of differences of critical connections of sums of cylinder functions.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.QuotientBootstrap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.CombinationBounds

/-!
# Differences of critical connections for different coefficients

Let the coefficients and the connection forms of critical connections of sums of given cylinder
functions differ from given ones by `O(δ)`.  Then the forms in axial gauges differ by `O(δ)` with
all derivatives.

## Main results

* `FurtherProofs.InstantonKnot.isBoundedFamily_quotient_combination`: the bounds.
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The curvature of bounded forms is bounded of one order less. -/
theorem isBoundedFamily_formCurvature {ι : Type*} {k : ℕ} {α : ι → Fin 3 → Coord 3 → End3}
    {U : Set (Coord 3)} (h : ∀ μ, IsBoundedFamily (k + 1) (fun t => α t μ) U) (μ d : Fin 3) :
    IsBoundedFamily k (fun t => formCurvature (α t) μ d) U :=
  have h' := fun μ => (h μ).of_le k.le_succ
  (((h d).fderiv_apply _).sub ((h μ).fderiv_apply _)).add
    (((h' μ).mul (h' d)).sub ((h' d).mul (h' μ)))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {A : BifoldAtlas 3 I M (∅ : Set M)} {U w : Set M} {N : ℕ}
  {s : Set (Patch A)} (hs : ∀ m : M, ∃ a ∈ s, m ∈ a.point '' cube 3 (1 / 2))
  (g : BifoldMetric A) {P : BifoldBundle A} (L : SpinLift P (U \ (∅ ∪ w)))
  (D : Fin N → CylinderDatum A U w) {c : ℕ → Fin N → ℝ} {c₀ : Fin N → ℝ} {K : ℝ}
  (hc : ∀ n j, |c n j| ≤ K) {e : ℕ → ℝ} {K' : ℝ} (hce : ∀ n j, |e n * (c n j - c₀ j)| ≤ K')

include hs hc hce

/-- **Differences in axial gauges** are bounded by the scale with all derivatives. -/
theorem isBoundedFamily_quotient_combination {B : FrameOneForm A}
    (hB : B ∈ criticalForms g (combination D c₀) L) {B' : ℕ → FrameOneForm A}
    (hB' : ∀ n, B' n ∈ criticalForms g (combination D (c n)) L) {u : Patch A → Coord 3 → End3}
    {u' : ℕ → Patch A → Coord 3 → End3} (hu : ∀ a ∈ s, a.IsGauge B (u a))
    (hu' : ∀ n, ∀ a ∈ s, a.IsGauge (B' n) (u' n a))
    (hpull : ∀ a ∈ s, ∀ μ, ∀ r < 1, IsBoundedFamily 0
      (fun t x => e t • (a.pullForm (B' t) μ x - a.pullForm B μ x)) (cube 3 r)) (k : ℕ) :
    ∀ a ∈ s, ∀ r < 1, ∀ μ, IsBoundedFamily k
      (fun t x => e t • (a.gaugedForm (B' t) (u' t a) μ x - a.gaugedForm B (u a) μ x))
        (cube 3 r) := by
  have htame := fun j => isTamePerturbation hs g [(1, D j)]
  have hC : ∀ _ : ℕ, P.IsConnection B := fun _ => hB.1
  have hC' : ∀ n, P.IsConnection (B' n) := fun n => (hB' n).1
  have hcr := isBoundedFamily_critical_combination hs g L D (c := fun _ => c₀) (K := ‖c₀‖)
    (fun _ j => norm_le_pi_norm c₀ j) (fun _ => hB) (u := fun _ => u) fun _ => hu
  have hcr' := isBoundedFamily_critical_combination hs g L D hc hB' hu'
  have hgauge : ∀ a ∈ s, ∀ r < 1,
      IsBoundedFamily 0 (fun t x => e t • (u' t a x - u a x)) (cube 3 r) := fun a ha r hr =>
    a.isBoundedFamily_gauge_sub (B := fun _ => B) (B' := B') (u := fun _ => u a)
      (fun _ => hu a ha) (fun t => hu' t a ha) hr.le _ fun μ => hpull a ha μ r hr
  set V : Fin N → FrameOneForm A → FrameOneForm A := fun j =>
    Perturbation.gradient [(1, D j)] g L
  have hgv : ∀ (a : Patch A) (v : Coord 3 → End3) l x {B : FrameOneForm A} (c : Fin N → ℝ),
      P.IsConnection B → a.gaugedValue ((combination D c).gradient g L B) v l x =
        ∑ j, c j • a.gaugedValue (V j B) v l x := fun a v l x B c hB => by
    rw [gradient_combination g L D c hB, Patch.gaugedValue_sum]
    exact Finset.sum_congr rfl fun j _ => by simp [Patch.gaugedValue, Gauge.RadialGauge.conj, V]
  have hsum : ∀ k, ∀ a ∈ s, ∀ l r, (∀ j, IsBoundedFamily k
        (fun _ : ℕ => a.gaugedValue (V j B) (u a) l) (cube 3 r)) →
      (∀ j, IsBoundedFamily k (fun t x => e t • (a.gaugedValue (V j (B' t)) (u' t a) l x -
        a.gaugedValue (V j B) (u a) l x)) (cube 3 r)) →
      IsBoundedFamily k (fun t x => e t • (a.gaugedValue ((combination D (c t)).gradient g L (B' t))
        (u' t a) l x - a.gaugedValue ((combination D c₀).gradient g L B) (u a) l x)) (cube 3 r) :=
    fun k a _ l r h1 h2 => (IsBoundedFamily.sum Finset.univ (isOpen_cube r) fun j _ =>
      (isBoundedFamily_smul (h2 j) fun n => hc n j).add
        (isBoundedFamily_smul (h1 j) fun n => hce n j)).congr fun n x _ => by
      simp only [hgv a _ l x _ (hC' n), hgv a _ l x _ hB.1, ← Finset.sum_sub_distrib,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      match_scalars <;> ring
  have hbdd : ∀ k, ∀ a ∈ s, ∀ l, ∀ r < 1, ∀ j, IsBoundedFamily (k + 1)
      (fun _ : ℕ => a.gaugedValue (V j B) (u a) l) (cube 3 r) := fun k a ha l r hr j =>
    (htame j).gain (fun _ => P) (fun _ => L) (fun _ => B) (fun _ => u) k hC (fun _ => hu)
      (fun a ha μ r hr => (hcr k a ha r hr μ).1) (fun a ha μ d r hr =>
        isBoundedFamily_formCurvature (fun ν => (hcr (k + 1) a ha r hr ν).1) μ d) a ha l r hr
  refine fun a ha r hr μ => (isBoundedFamily_gaugedForm_sub (ι := ℕ) (B := fun _ => B) (B' := B')
    (ν := fun _ => (combination D c₀).gradient g L B)
    (ν' := fun t => (combination D (c t)).gradient g L (B' t)) (u := fun _ => u)
    (u' := u') g e (P := fun _ => P) (P' := fun _ => P) hC hC' (fun _ => hu) hu'
    (fun _ i y hy μ => congrFun (hB.2 i y hy) μ)
    (fun t i y hy μ => congrFun ((hB' t).2 i y hy) μ) (fun a ha l r hr => ?_) (fun k h1 h2 => ?_)
    k a ha r hr μ).1
  · refine hsum 0 a ha l r (fun j => (hbdd 0 a ha l r hr j).of_le zero_le_one) fun j =>
      a.isBoundedFamily_gaugedValue_sub (B := fun _ => B) (B' := B') (u := fun _ => u a)
        (ν := fun _ => V j B) (ν' := fun t => V j (B' t)) (fun _ => hu a ha) (fun t => hu' t a ha)
        hr.le _ ((htame j).bounded (fun _ => P) (fun _ => L) (fun _ => B) hC a ha l r hr)
        ((htame j).bounded (fun _ => P) (fun _ => L) B' hC' a ha l r hr)
        ((htame j).lipschitz (fun _ => P) (fun _ => L) (fun _ => B) B' e hC hC' hpull a ha l r hr)
        (hgauge a ha r hr)
  · exact fun a ha l r hr => hsum (k + 1) a ha l r (hbdd k a ha l r hr) fun j =>
      (htame j).gain_sub (fun _ => P) (fun _ => L) (fun _ => B) B' (fun _ => u) u' e k hC hC'
        (fun _ => hu) hu' (fun a ha μ r hr => ⟨(hcr k a ha r hr μ).1, (hcr' k a ha r hr μ).1⟩)
        (fun a ha μ d r hr =>
          ⟨isBoundedFamily_formCurvature (fun ν => (hcr (k + 1) a ha r hr ν).1) μ d,
            isBoundedFamily_formCurvature (fun ν => (hcr' (k + 1) a ha r hr ν).1) μ d⟩)
        hgauge h1 h2 a ha l r hr

end FurtherProofs.InstantonKnot

end
