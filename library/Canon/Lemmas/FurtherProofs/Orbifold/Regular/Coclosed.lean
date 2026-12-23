/-
Coclosed forms which are exact on the regular part of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Coclosed
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Recentre
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Sections

/-!
# Coclosed forms over an orbifold

Let the singular points of a closed orbifold be thin.  A one-form without covariant divergence which
is the covariant derivative of a section on the regular part vanishes.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.eq_zero_of_gradient_eq`: the theorem.
* `FurtherProofs.Orbifold.QuaternionBundle.eq_zero_of_covForm_eq`: the theorem for the derivative
  of a connection.
-/

open scoped Manifold ContDiff Quaternion
open Set Function

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open RegularPart (val)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [CompactSpace (Cover I X)]
  {n : ℕ} {T : MetricFrame I X n}

/-- **Coclosed forms which are exact on the regular part vanish.** -/
theorem MetricBundle.eq_zero_of_gradient_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    (ht : InstantonKnot.IsThin T.cover (regular : Set (Cover I X))ᶜ)
    {a : X → PiLp 2 fun _ : Fin n => V} (ha : F.forms.IsSmooth a) (h0 : ∀ x, F.divergence a x = 0)
    {f : X → V} (hf : ∀ x : RegularPart I X, F.IsSmoothAt f (val x))
    (hd : ∀ x : RegularPart I X, F.gradient f (val x) = a (val x)) : a = 0 := by
  have h1 (y : Cover I X) (hy : y ∉ (regular : Set (Cover I X))ᶜ) : ∃ x : RegularPart I X,
      val x = proj y := ⟨RegularPart.below y (not_notMem.1 hy), rfl⟩
  have h := ht.eq_zero_of_gradient_eq (F := F.cover) (a := a ∘ proj) ha
    (fun y => (congrFun (divergence_comp_proj ha) y).symm.trans (h0 _)) (f := f ∘ proj)
    (fun y hy => ?_) fun y hy => ?_
  · exact funext fun x => (congrArg a (proj_lift x)).symm.trans (congrFun h (lift x))
  · obtain ⟨x, hx⟩ := h1 y hy
    exact isSmoothAt_proj.1 (hx ▸ hf x)
  · obtain ⟨x, hx⟩ := h1 y hy
    rw [F.isBelow_cover.gradient_comp (hx ▸ (hf x).isDiffAt), comp_apply, ← hx, hd]

/-- **Coclosed forms which are exact for a connection on the regular part vanish.** -/
theorem QuaternionBundle.eq_zero_of_covForm_eq {F : QuaternionBundle T}
    (ht : InstantonKnot.IsThin T.cover (regular : Set (Cover I X))ᶜ)
    {A a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.forms.IsSmooth A) (ha : F.forms.IsSmooth a)
    (h0 : ∀ x, F.divergence a x + ∑ i, ⁅A x i, a x i⁆ = 0) {f : RegularPart I X → ℍ[ℝ]}
    (hf : F.onRegular.IsSmooth f) (hd : ∀ x, F.onRegular.covForm (A ∘ val) f x = a (val x)) :
    a = 0 := by
  set g : X → ℍ[ℝ] := extend val f 0
  have hg : g ∘ val = f := extend_comp RegularPart.isOpenEmbedding_val.injective f 0
  have h1 (x : RegularPart I X) : F.IsSmoothAt g (val x) :=
    F.isBelow_onRegular.isSmoothAt_comp_iff.1 (hg ▸ hf.isSmoothAt x)
  refine MetricBundle.eq_zero_of_gradient_eq (F := (F.recentre hA).toMetricBundle) ht ha
    (fun x => (divergence_recentre hA a x).trans (h0 x)) (f := g) h1 fun x => ?_
  rw [gradient_recentre, ← hd]
  refine PiLp.ext fun i => congrArg₂ (· + ·) ?_ ?_
  · rw [← F.isBelow_onRegular.deriv_comp (h1 x).isDiffAt, hg]
    rfl
  · rw [← hg]
    rfl

end FurtherProofs.Orbifold
