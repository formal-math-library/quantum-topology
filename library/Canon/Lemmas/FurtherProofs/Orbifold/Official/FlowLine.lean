/-
Gradient lines of the perturbed Chern-Simons function on a marked bundle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FlowLine
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Critical
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Families

/-!
# Paths of connections and gradient lines

A smooth path of one-forms with values in the adjoint bundle of a marked bundle is a smooth path of
sections of the quaternion bundle, and the official gradient lines are the gradient lines of the
slice term.

## Main results

* `isSmooth_cylinder_toForm`, `contDiffOn_ofForm`: smooth paths of one-forms.
* `isConnectionPath_toForm`: smooth paths of connections.
* `isFlowLine_toForm`, `isFlowLine_ofForm`: gradient lines.
-/

open scoped ContDiff Quaternion
open Set Filter InstantonWeb GaugeAnalysis
open InstantonWeb.FlatModel

noncomputable section

namespace FurtherProofs.Orbifold.Official

private theorem neg_one_smul_add {V : Type*} [AddCommGroup V] [Module ℝ V] (v : V) :
    (-1 : ℝ) • v + v = 0 := by
  rw [neg_one_smul, neg_add_cancel]

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [LindelofSpace M] [T2Space M] {K : Set M} {A : BifoldAtlas n I M K}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {B : FrameOneForm A}

/-- **A smooth path of one-forms is a smooth path of functions.** -/
theorem isSmooth_cylinder_toForm (hB : P.IsConnection B) {b : ℝ → FrameOneForm A}
    (hb : ∀ t, P.IsOneForm (b t)) (hs : ∀ i μ, ContDiffOn ℝ ∞
      (fun q : ℝ × Coord n => b q.1 i q.2 μ) (univ ×ˢ A.domain i)) :
    (quaternionBundle g ho hA hB).forms.cylinder.IsSmooth
      fun q : ℝ × Bifold A => toForm g hA (b q.1) q.2 := fun k =>
  (isSmoothFamily_toForm g ho hA hB isOpen_univ hb hs k).mono fun _ hq => ⟨mem_univ _, hq⟩

/-- **A smooth path of functions is a smooth path of one-forms.** -/
theorem contDiffOn_ofForm (hB : P.IsConnection B) {a : ℝ → Bifold A → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (ha : (quaternionBundle g ho hA hB).forms.cylinder.IsSmooth
      fun q : ℝ × Bifold A => a q.1 q.2) (i : A.Index) (μ : Fin n) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Coord n => ofForm g hA P (a q.1) i q.2 μ) (univ ×ˢ A.domain i) :=
  contDiffOn_ofForm_family g ho hA hB isOpen_univ (fun k => (ha k).mono fun _ hq => hq.2) i μ

/-- **A smooth path of connections.** -/
theorem isConnectionPath_toForm (hB : P.IsConnection B) {C : ℝ → FrameOneForm A}
    (hC : ∀ t, P.IsConnection (C t)) (hs : ∀ i μ, ContDiffOn ℝ ∞
      (fun q : ℝ × Coord n => C q.1 i q.2 μ) (univ ×ˢ A.domain i)) :
    (quaternionBundle g ho hA hB).IsConnectionPath
      fun t => toForm g hA (C t - B) := by
  have h (i : A.Index) (μ : Fin n) : ContDiffOn ℝ ∞
      (fun q : ℝ × Coord n => (C q.1 - B) i q.2 μ) (univ ×ˢ A.domain i) := by
    have h := (hs i μ).sub ((hB.1 i μ).comp contDiffOn_snd fun _ hq => hq.2)
    exact h
  have h1 := isSmooth_cylinder_toForm g ho hA hB (fun t => isOneForm_sub (hC t) hB) h
  exact ⟨h1, fun _ _ _ => spin_re _⟩

section Flow

variable [MeasurableSpace M] [BorelSpace M]
  {K : Set M} {A : BifoldAtlas 3 I M K} (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A}
  {U w : Set M} {π : InstantonWeb.Perturbation A U w} {L : SpinLift P (U \ (K ∪ w))}
  (hB : P.IsConnection B)
  {S : SliceTerm (quaternionBundle g ho hA hB)} (hS : IsTermOf g ho hA π L hB S)

include hS

/-- The gradient of the perturbed Chern-Simons function. -/
theorem toForm_vectorField_eq {B' : FrameOneForm A} (hB' : P.IsConnection B') :
    toForm g hA (vectorField g π L B') =
      S.gradient (toForm g hA (B' - B)) :=
  funext fun p => PiLp.ext fun i => toForm_vectorField g ho hA hB hS hB' i p

/-- **Official gradient lines** are gradient lines. -/
theorem isFlowLine_toForm {C : ℝ → FrameOneForm A} (hC : ∀ t, P.IsConnection (C t))
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => C q.1 i q.2 μ) (univ ×ˢ A.domain i))
    (hd : ∀ t i μ, ∀ x ∈ A.domain i,
      deriv (fun s => C s i x μ) t + vectorField g π L (C t) i x μ = 0) :
    S.IsFlowLine univ fun t => toForm g hA (C t - B) where
  isConnectionPath := isConnectionPath_toForm g ho hA hB hC hs
  hasDerivAt t _ p := by
    have h1 : ∀ i, ∀ x ∈ A.domain i, ∀ μ, HasDerivAt (fun s => (C s - B) i x μ)
        (((-1 : ℝ) • vectorField g π L (C t)) i x μ) t := fun i x hx μ => by
      have h2 : DifferentiableAt ℝ (fun s => C s i x μ) t :=
        (((hs i μ).contDiffAt (prod_mem_nhds univ_mem ((A.isOpen_domain i).mem_nhds hx))).comp t
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
      have h3 := h2.hasDerivAt.sub_const (B i x μ)
      rw [eq_neg_of_add_eq_zero_left (hd t i μ x hx)] at h3
      exact h3.congr_deriv (neg_one_smul ℝ (vectorField g π L (C t) i x μ)).symm
    have h4 := hasDerivAt_toForm g hA h1 p
    rw [toForm_smul, toForm_vectorField_eq g ho hA hB hS (hC t), neg_one_smul] at h4
    exact h4

/-- **Gradient lines** are official gradient lines. -/
theorem isFlowLine_ofForm [IsManifold I ∞ M] {a : ℝ → Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : S.IsFlowLine univ a) :
    (∀ t, P.IsConnection (B + ofForm g hA P (a t))) ∧
      (∀ i μ, ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 =>
        (B + ofForm g hA P (a q.1)) i q.2 μ) (univ ×ˢ A.domain i)) ∧
      ∀ t i μ, ∀ x ∈ A.domain i,
        deriv (fun s => (B + ofForm g hA P (a s)) i x μ) t +
          vectorField g π L (B + ofForm g hA P (a t)) i x μ = 0 := by
  have h1 (t : ℝ) := isOneForm_ofForm g ho hA hB (ha.isConnectionPath.isConnection t).1
  have h2 (t : ℝ) := isConnection_add hB (h1 t)
  refine ⟨h2, fun i μ => ?_, fun t i μ x hx => ?_⟩
  · have h3 := ((hB.1 i μ).comp contDiffOn_snd fun _ hq => hq.2).add
      (contDiffOn_ofForm g ho hA hB ha.isConnectionPath.isSmooth i μ)
    exact h3
  · have h3 := (hasDerivAt_ofForm (P := P) g hA (fun p => ha.hasDerivAt t (mem_univ t) p) i x
      μ).const_add (B i x μ)
    have h4 := isOneForm_vectorField g ho hA π L (h2 t)
    have h5 : toForm g hA (B + ofForm g hA P (a t) - B) = a t := by
      rw [add_sub_cancel_left, toForm_ofForm]
      exact (ha.isConnectionPath.isConnection t).2
    have h6 := toForm_vectorField_eq g ho hA hB hS (h2 t)
    rw [h5, ← toForm_indicator] at h6
    have h7 : (fun p => -S.gradient (a t) p) = toForm g hA ((-1 : ℝ) • fun i =>
        (A.domain i).indicator (vectorField g π L (B + ofForm g hA P (a t)) i)) := by
      rw [toForm_smul, h6, neg_one_smul]
      rfl
    rw [h7, ofForm_toForm g hA (isOneForm_smul (-1) h4)] at h3
    refine (congrArg (· + _) h3.deriv).trans ?_
    show (-1 : ℝ) • (A.domain i).indicator (vectorField g π L _ i) x μ + _ = 0
    rw [indicator_of_mem hx]
    exact neg_one_smul_add _

end Flow

end FurtherProofs.Orbifold.Official
