/-
Degrees of the generators of the instanton complex from spectral flows.
-/
import Canon.Lemmas.Supplements.InstantonWeb.GoodOver
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PathIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.Official

/-!
# Degrees from spectral flows

A function on the critical connections of one bundle is a degree of the generators of the instanton
complex if its differences are the spectral flows between the extended Hessians.

## Main result

* `FurtherProofs.InstantonKnot.Official.isDegree_of_isSliceFlow`: the degree.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [I.Boundaryless] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] {w : Set M}
  (a : FloerData I (∅ : Set M) univ w) (hA : ∀ i, Convex ℝ (a.atlas.domain i)) {θ : M → ℂ}
  (hw : InstantonFloer.Admissible.IsTransverseCurve I θ w) (c : MarkedConnection a.atlas univ w)
  {S : SliceTerm (quaternionBundle (I := I) a.metric a.isOriented hA c.isConnection)}
  (hS : IsTermOf a.metric a.isOriented hA a.perturbation c.spin c.isConnection S)

/-- The class of a critical connection of the quaternion bundle. -/
private theorem exists_classEquiv_eq (X : {A // S.IsCritical A}) :
    ∃ (α : FrameOneForm a.atlas) (hα : α ∈ criticalForms a.metric a.perturbation c.spin),
      toForm (I := I) a.metric a.isOriented hA (α - c.form) = X.1 ∧ classEquiv a hA hw c hS ⟦X⟧ =
        Quot.mk _ ⟨⟨c.bundle, α, hα.1, c.spin, c.isMarking⟩, hα⟩ :=
  ⟨_, (ofCritical a hA c hS X).2, toForm_add_ofForm_sub a hA c X.2.1.2, rfl⟩

/-- **A degree from spectral flows.** -/
theorem isDegree_of_isSliceFlow {δ : S.CriticalClass → ZMod 8}
    (h : ∀ (X Y : {A // S.IsCritical A}) (m : ℤ),
      IsSliceFlow pairSymbol (S.hessian X.2.1) (S.hessian Y.2.1) m →
        (m : ZMod 8) = δ ⟦X⟧ - δ ⟦Y⟧) :
    IsDegree a fun x => δ ((classEquiv a hA hw c hS).symm x) := by
  obtain ⟨δ₀, hδ₀⟩ := exists_degree a hA hw
  have h1 (X Y : {A // S.IsCritical A}) : δ₀ (classEquiv a hA hw c hS ⟦X⟧) -
      δ₀ (classEquiv a hA hw c hS ⟦Y⟧) = δ ⟦X⟧ - δ ⟦Y⟧ := by
    obtain ⟨α, hα, h2, h3⟩ := exists_classEquiv_eq a hA hw c hS X
    obtain ⟨β, hβ, h4, h5⟩ := exists_classEquiv_eq a hA hw c hS Y
    obtain ⟨C, hC, hs, hc⟩ := exists_isConstantAtEnds hα.1 hβ.1
    obtain ⟨n, hn, hn'⟩ := hδ₀ ⟨⟨c.bundle, α, hα.1, c.spin, c.isMarking⟩, hα⟩ β hβ C
      (isPathBetween_of_isConstantAtEnds hC hs hc)
    have h6 := isSliceFlow_of_hasIndex hS hC hs hc hα.1 hβ.1
      (Supplements.isGoodOver a.isGood ⟨c.bundle, α, hα.1, c.spin, c.isMarking⟩ hα).1
      (Supplements.isGoodOver a.isGood ⟨c.bundle, β, hβ.1, c.spin, c.isMarking⟩ hβ).1 hn
    rw [h3, h5, ← hn']
    refine h X Y n ?_
    obtain ⟨X, hX⟩ := X
    obtain ⟨Y, hY⟩ := Y
    subst h2 h4
    exact h6
  have h7 (x y : a.CriticalClass) : δ₀ x - δ₀ y =
      δ ((classEquiv a hA hw c hS).symm x) - δ ((classEquiv a hA hw c hS).symm y) := by
    obtain ⟨x, rfl⟩ := (classEquiv a hA hw c hS).surjective x
    obtain ⟨y, rfl⟩ := (classEquiv a hA hw c hS).surjective y
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact Quotient.inductionOn₂ x y h1
  exact fun b β hβ C hC => (hδ₀ b β hβ C hC).imp fun n hn => ⟨hn.1, hn.2.trans (h7 _ _)⟩

end FurtherProofs.InstantonKnot.Official
