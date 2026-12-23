/-
Gradients of holonomy perturbations over some charts of a bifold atlas.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.CylinderValues
import Canon.Lemmas.GaugeAnalysis.WebConnection
import Canon.Lemmas.GaugeAnalysis.WebGradientExists

/-!
# Gradients and the charts of an atlas

One-forms with values in the adjoint bundle of a bifold bundle are given over some charts which
cover.  So the gradient of a holonomy perturbation at a marked connection restricts to the gradient
at the restriction.

## Main definitions

* `InstantonWeb.BifoldMetric.part`: the restriction of a metric.

## Main results

* `InstantonWeb.exists_isOneForm_part`: one-forms over some charts extend to all charts.
* `InstantonWeb.Perturbation.gradient_part`: gradients.
-/

open scoped Manifold ContDiff
open Set GaugeAnalysis FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M}

section Forms

variable {A : BifoldAtlas n I M S} {ι : Type} {κ : ι → A.Index} (hκ : A.Covers κ)
  {Q : BifoldBundle A} {B b : FrameOneForm A}

/-- The restriction of a metric to some charts. -/
def BifoldMetric.part (g : BifoldMetric A) : BifoldMetric (A.part hκ) where
  gram j := g.gram (κ j)
  contDiffOn_gram j := g.contDiffOn_gram (κ j)
  posDef_gram j := g.posDef_gram (κ j)
  gram_lift j k := g.gram_lift (κ j) (κ k)

/-- A one-form restricts to some charts. -/
theorem BifoldBundle.IsOneForm.part (hb : Q.IsOneForm b) : (Q.part hκ).IsOneForm (b ∘ κ) :=
  ⟨fun j => hb.1 (κ j), fun j => hb.2.1 (κ j), fun j => hb.2.2.1 (κ j),
    fun j k => hb.2.2.2 (κ j) (κ k)⟩

variable {hκ}

/-- **A one-form over some charts extends to all charts.** -/
theorem exists_isOneForm_part (hB : Q.IsConnection B) {b : FrameOneForm (A.part hκ)}
    (hb : (Q.part hκ).IsOneForm b) : ∃ b' : FrameOneForm A, Q.IsOneForm b' ∧ b' ∘ κ = b := by
  obtain ⟨B', hB', e⟩ := exists_isConnection_part (isConnection_add (hB.part hκ) hb)
  refine ⟨B' - B, isOneForm_sub hB' hB, ?_⟩
  show B' ∘ κ - B ∘ κ = b
  rw [e, add_sub_cancel_left]

/-- A one-form vanishes in a chart where it vanishes over the charts `κ j`. -/
theorem BifoldBundle.IsOneForm.eq_zero_of_part (hκ : A.Covers κ) (hb : Q.IsOneForm b) {i : A.Index}
    {x : Coord n} (h : ∀ j, ∀ y ∈ A.domain (κ j), A.chart (κ j) y = A.chart i x → b (κ j) y = 0) :
    b i x = 0 := by
  by_cases hx : x ∈ A.domain i
  · obtain ⟨j, V, φ, k, hV, hk⟩ := exists_isFrameChange_part hκ Q hx
    have h0 := h j (φ x) (hk.isLift.2.2.1 hV) (hk.isLift.2.2.2.2 x hV)
    funext μ
    have h1 : ∑ ν, jacobian φ x ν μ • b (κ j) (φ x) ν = 0 := Finset.sum_eq_zero fun ν _ =>
      (congrArg (jacobian φ x ν μ • ·) (congrFun h0 ν)).trans
        (smul_zero (A := End3) (jacobian φ x ν μ))
    have h2 := hk.mul_oneForm hb hV μ
    rw [h1, zero_mul] at h2
    rw [← one_mul (b i x μ), ← (hk.isRotation hV).1, mul_assoc, ← h2, mul_zero]
    rfl
  · exact hb.2.1 i x hx

end Forms

variable [IsManifold I ∞ M] [T2Space M] {A : BifoldAtlas 3 I M S} {ι : Type} {κ : ι → A.Index}
  {hκ : A.Covers κ} {hi : κ.Injective} {Q : BifoldBundle A} {B : FrameOneForm A}
  (hB : Q.IsConnection B) {L : SpinLift Q (U \ (S ∪ w))} {L' : SpinLift (Q.part hκ) (U \ (S ∪ w))}
  (hL : (L'.ofPart hi).IsCompatible L (U \ (S ∪ w)) fun _ _ => 1) (π : Perturbation A U w)
  (g : BifoldMetric A)

include hB hL in
/-- **The gradient of a perturbation restricts to the gradient** at the restriction. -/
theorem Perturbation.gradient_part : (π.onAtlas (A.part hκ)).gradient (g.part hκ) L' (B ∘ κ) =
    π.gradient g L B ∘ κ := by
  obtain ⟨h1, h2⟩ := isGradient_gradient π g L hB
  refine gradient_eq_of_isGradient ⟨h1.part hκ, fun j K hK hreg hinj b hb hb0 => ?_⟩
  obtain ⟨b, hb', rfl⟩ := exists_isOneForm_part hB hb
  have h3 := h2 (κ j) K hK hreg hinj b hb' fun i x _ hx0 =>
    hb'.eq_zero_of_part hκ fun k y hy e => hb0 k y hy (by rwa [← e] at hx0)
  refine (h3.congr_of_eventuallyEq (.of_forall fun s => ?_))
  exact π.eval_part (isConnection_add hB (isOneForm_smul s hb')) hL

end InstantonWeb
