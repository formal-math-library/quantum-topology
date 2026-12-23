/-
One-forms on an orbifold with values in a subbundle, for another Riemannian metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Forms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Restrict
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Difference
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Spaces

/-!
# One-forms on orbifolds for another metric

Let the Riemannian metric of an orbifold be changed on a compact set.  The covariant derivative of a
one-form for the new metric is that for the old one up to a bounded term of order zero with compact
support.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.Stretch.componentMapIn`: the change of the components of
  one-forms with values in a subspace, at a point.
* `FurtherProofs.Orbifold.MetricFrame.Stretch.componentEquivIn`: the same as an equivalence.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.exists_deriv_components`: the covariant derivatives.
* `FurtherProofs.Orbifold.MetricBundle.exists_deriv_componentsIn`: the same for forms with values
  in a subbundle.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (valuesIn)
open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {V₀ : Submodule ℝ V} (G : T.Stretch)

namespace MetricFrame.Stretch

/-- The change of the components of one-forms with values in a subspace, at a point. -/
def componentMapIn (V₀ : Submodule ℝ V) (x : X) : valuesIn n V₀ →L[ℝ] valuesIn n V₀ :=
  (G.componentMap V x).restrict fun a ha i => by
    rw [G.componentMap_apply fun _ => a, G.components_apply]
    exact sum_mem fun j _ => V₀.smul_mem _ (ha j)

/-- The value of the change of the components. -/
theorem coe_componentMapIn_apply (a : X → valuesIn n V₀) (x : X) :
    (G.componentMapIn V₀ x (a x) : PiLp 2 fun _ : Fin n => V) =
      G.components (fun y => (a y : PiLp 2 fun _ : Fin n => V)) x :=
  G.componentMap_apply (fun y => (a y : PiLp 2 fun _ : Fin n => V)) x

variable (V₀) in
/-- The change of the components of one-forms with values in a subspace and the way back. -/
def componentEquivIn [I.Boundaryless] (x : X) : valuesIn n V₀ ≃L[ℝ] valuesIn n V₀ :=
  .equivOfInverse (G.componentMapIn V₀ x) (G.inv.componentMapIn V₀ x)
    (fun a => Subtype.ext ((G.componentEquiv V x).symm_apply_apply a))
    fun a => Subtype.ext ((G.componentEquiv V x).apply_symm_apply a)

end MetricFrame.Stretch

/-- The change of the components on the manifold over the orbifold. -/
private theorem componentMap_proj_apply (a : Cover I X → PiLp 2 fun _ : Fin n => V)
    (y : Cover I X) : G.componentMap V (proj y) (a y) = G.cover.components a y :=
  G.cover.componentMap_apply a y

namespace MetricBundle

variable {F : MetricBundle T V} [I.Boundaryless]

/-- Subbundles are the same for another metric. -/
theorem IsInvariant.stretch (h : F.IsInvariant V₀) : (F.stretch G).IsInvariant V₀ :=
  InstantonKnot.MetricBundle.IsInvariant.stretch G.cover h

variable [FiniteDimensional ℝ V] [T2Space X] {G} {K : Set X}

omit [I.Boundaryless] in
/-- The covariant derivative of a one-form where the metrics agree. -/
private theorem deriv_components_of_notMem (hK : IsCompact K) (h : ∀ x ∉ K, G.toFun x = 1)
    {y : Cover I X} (hy : proj y ∉ K) {a : Cover I X → PiLp 2 fun _ : Fin n => V}
    (ha : F.cover.forms.IsSmooth a) (i : Fin n) :
    (F.cover.stretch G.cover).forms.deriv i (G.cover.components a) y =
      ∑ l, G.toFun (proj y) i l • G.componentMap V (proj y) (F.cover.forms.deriv l a y) := by
  have h1 := F.cover.gradient_components (G := G.cover)
    (hK.isClosed.isOpen_compl.preimage (continuous_proj (I := I))) (fun z hz => h (proj z) hz)
    (ha.isSmoothAt y) hy
  refine (congrArg (fun b : PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => V => b i) h1).trans ?_
  have h2 (b : PiLp 2 fun _ : Fin n => V) : G.componentMap V (proj y) b = b := by
    refine PiLp.ext fun i => ?_
    rw [G.componentMap_apply (fun _ => b), G.components_apply, h _ hy]
    simp [Matrix.one_apply]
  simp only [h2, h _ hy]
  simp [Matrix.one_apply, InstantonKnot.MetricBundle.gradient]

variable [MeasurableSpace X] [BorelSpace X]

/-- **The covariant derivatives of a one-form for two metrics** equal off a compact set, on the
manifold over the orbifold. -/
theorem exists_deriv_cover_components (hK : IsCompact K) (h : ∀ x ∉ K, G.toFun x = 1) :
    ∃ R : Fin n → X → (PiLp 2 fun _ : Fin n => V) →L[ℝ] PiLp 2 fun _ : Fin n => V,
      (∀ i, StronglyMeasurable (R i)) ∧ (∃ C, ∀ x i, ‖R i x‖ ≤ C) ∧ (∀ x ∉ K, ∀ i, R i x = 0) ∧
        ∀ y a, F.cover.forms.IsDiffAt a y → ∀ i,
          (F.cover.stretch G.cover).forms.deriv i (G.cover.components a) y =
            ∑ l, G.toFun (proj y) i l • G.componentMap V (proj y) (F.cover.forms.deriv l a y) +
              R i (proj y) (a y) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 := exists_deriv_field_of_isCompact (F := F.forms) (F' := (F.stretch G).forms)
    (S := G.toFun) (Y := G.componentMap V) (fun a ha => ?_) (fun _ _ => rfl)
    G.stronglyMeasurable_apply (fun _ => G.exists_abs_le) hK fun y hy a ha i => ?_
  · simp only [componentMap_proj_apply] at h1 ⊢
    exact h1
  · simp only [componentMap_proj_apply]
    exact (F.cover.isSmooth_components G.cover).2 ha
  · simp only [componentMap_proj_apply G a]
    exact deriv_components_of_notMem hK h hy ha i

/-- **The covariant derivatives of a one-form for two metrics** equal off a compact set. -/
theorem exists_deriv_components (hK : IsCompact K) (h : ∀ x ∉ K, G.toFun x = 1) :
    ∃ R : Fin n → X → (PiLp 2 fun _ : Fin n => V) →L[ℝ] PiLp 2 fun _ : Fin n => V,
      (∀ i, StronglyMeasurable (R i)) ∧ (∃ C, ∀ x i, ‖R i x‖ ≤ C) ∧ (∀ x ∉ K, ∀ i, R i x = 0) ∧
        ∀ x a, F.forms.IsDiffAt a x → ∀ i, (F.stretch G).forms.deriv i (G.components a) x =
          ∑ l, G.toFun x i l • G.componentMap V x (F.forms.deriv l a x) + R i x (a x) := by
  obtain ⟨R, hR, hC, h0, hd⟩ := exists_deriv_cover_components (F := F) hK h
  refine ⟨R, hR, hC, h0, fun x a ha i => ?_⟩
  have h1 := hd (lift x) (a ∘ proj) ha.lift i
  rwa [Function.comp_apply, proj_lift] at h1

/-- The covariant derivatives of a one-form with values in a subbundle, for two metrics, on the
manifold over the orbifold. -/
theorem exists_deriv_cover_componentsIn (hV₀ : F.IsInvariant V₀) (hK : IsCompact K)
    (h : ∀ x ∉ K, G.toFun x = 1) : ∃ R : Fin n → X → valuesIn n V₀ →L[ℝ] valuesIn n V₀,
      (∀ i, StronglyMeasurable (R i)) ∧ (∃ C, ∀ x i, ‖R i x‖ ≤ C) ∧ (∀ x ∉ K, ∀ i, R i x = 0) ∧
        ∀ y a, (restrict hV₀.forms).cover.IsDiffAt a y → ∀ i,
          (restrict (hV₀.stretch G).forms).cover.deriv i
              (fun z => G.componentMapIn V₀ (proj z) (a z)) y =
            ∑ l, G.toFun (proj y) i l • G.componentMapIn V₀ (proj y)
              ((restrict hV₀.forms).cover.deriv l a y) + R i (proj y) (a y) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h0 (a : Cover I X → valuesIn n V₀) (y : Cover I X) :
      (G.componentMapIn V₀ (proj y) (a y) : PiLp 2 fun _ : Fin n => V) =
        G.cover.components (fun z => (a z : PiLp 2 fun _ : Fin n => V)) y :=
    componentMap_proj_apply G (fun z => (a z : PiLp 2 fun _ : Fin n => V)) y
  refine exists_deriv_field_of_isCompact (F := restrict hV₀.forms)
    (F' := restrict (hV₀.stretch G).forms) (fun a ha => ?_) (fun _ _ => rfl)
    G.stronglyMeasurable_apply (fun _ => G.exists_abs_le) hK fun y hy a ha i => ?_
  · refine (InstantonKnot.MetricBundle.isSmooth_restrict _).2 ?_
    simp only [h0]
    exact (F.cover.isSmooth_components G.cover).2
      ((InstantonKnot.MetricBundle.isSmooth_restrict _).1 ha)
  · refine Subtype.ext ((InstantonKnot.MetricBundle.coe_deriv_restrict _ _ _ _).trans ?_)
    simp only [h0]
    refine (deriv_components_of_notMem hK h hy
      ((InstantonKnot.MetricBundle.isSmooth_restrict _).1 ha) i).trans ?_
    rw [Submodule.coe_sum]
    exact Finset.sum_congr rfl fun l _ => congrArg
      (fun b => G.toFun (proj y) i l • G.componentMap V (proj y) b)
        (InstantonKnot.MetricBundle.coe_deriv_restrict hV₀.forms l a y).symm

/-- The covariant derivatives of a one-form with values in a subbundle, for two metrics. -/
theorem exists_deriv_componentsIn (hV₀ : F.IsInvariant V₀) (hK : IsCompact K)
    (h : ∀ x ∉ K, G.toFun x = 1) : ∃ R : Fin n → X → valuesIn n V₀ →L[ℝ] valuesIn n V₀,
      (∀ i, StronglyMeasurable (R i)) ∧ (∃ C, ∀ x i, ‖R i x‖ ≤ C) ∧ (∀ x ∉ K, ∀ i, R i x = 0) ∧
        ∀ x a, (restrict hV₀.forms).IsDiffAt a x → ∀ i,
          (restrict (hV₀.stretch G).forms).deriv i (fun y => G.componentMapIn V₀ y (a y)) x =
            ∑ l, G.toFun x i l • G.componentMapIn V₀ x ((restrict hV₀.forms).deriv l a x) +
              R i x (a x) := by
  obtain ⟨R, hR, hC, h0, hd⟩ := exists_deriv_cover_componentsIn hV₀ hK h
  refine ⟨R, hR, hC, h0, fun x a ha i => ?_⟩
  have h1 := hd (lift x) (a ∘ proj) ha.lift i
  simp only [Function.comp_apply, proj_lift] at h1
  exact h1

end MetricBundle

end FurtherProofs.Orbifold
