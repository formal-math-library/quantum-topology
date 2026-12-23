/-
One-forms of class `L²_1` with values in a subbundle over an orbifold for two Riemannian metrics.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.FamilySpaces
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Forms

/-!
# One-forms of class `L²_1` for two metrics on an orbifold

The one-forms of class `L²_1` with values in a subbundle are the same for two metrics which are
equal off a compact set.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.exists_isJetField_componentsIn`: the change of the
  components acts on one-forms of class `L²_1`.
* `FurtherProofs.Orbifold.MetricBundle.exists_jetEquiv_componentsIn`: the isomorphism.
-/

open scoped Manifold ContDiff
open Set MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open InstantonKnot (valuesIn)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {T : MetricFrame I X n} {G : T.Stretch}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V₀ : Submodule ℝ V} {F : MetricBundle T V} {K : Set X} (hV₀ : F.IsInvariant V₀)
  (hK : IsCompact K) (h : ∀ x ∉ K, G.toFun x = 1)
include hK h

/-- One-forms with values in a subbundle of class `L²_1` for two metrics which are equal off a
compact set. -/
theorem exists_isJetField_componentsIn :
    (∃ C, IsJetField (restrict hV₀.forms) (restrict (hV₀.stretch G).forms)
        (G.componentMapIn V₀) C) ∧
      ∃ C, IsJetField (restrict (hV₀.stretch G).forms) (restrict hV₀.forms)
        (G.inv.componentMapIn V₀) C := by
  have h0 := F.exists_isJetField_forms hK h
  constructor
  · refine h0.1.imp fun C hC => ?_
    exact hC.restrict hV₀.forms (hV₀.stretch G).forms
      fun x a ha => (G.componentMapIn V₀ x ⟨a, ha⟩).2
  · refine h0.2.imp fun C hC => ?_
    exact hC.restrict (hV₀.stretch G).forms hV₀.forms
      fun x a ha => (G.inv.componentMapIn V₀ x ⟨a, ha⟩).2

/-- **The spaces of one-forms with values in a subbundle of class `L²_1` for two metrics** which are
equal off a compact set. -/
theorem exists_jetEquiv_componentsIn :
    ∃ e : (restrict hV₀.forms).jets ≃L[ℝ] (restrict (hV₀.stretch G).forms).jets,
      (∀ (J : (restrict hV₀.forms).jets) (w : X → valuesIn n V₀),
        (restrict (hV₀.stretch G).forms).IsJet (e J).1 (fun x => G.componentMapIn V₀ x (w x)) ↔
          (restrict hV₀.forms).IsJet J.1 w) ∧
      ∀ J, (restrict (hV₀.stretch G).forms).jetValue (e J) =ᵐ[(T.stretch G).volume]
        fun x => G.componentMapIn V₀ x ((restrict hV₀.forms).jetValue J x) := by
  obtain ⟨⟨C, hC⟩, C', hC'⟩ := exists_isJetField_componentsIn hV₀ hK h
  have h1 (x) := (G.componentEquivIn V₀ x).symm_apply_apply
  obtain ⟨e, -, -, h2, h3, h4⟩ := hC.exists_jetEquiv hC' h1
    fun x => (G.componentEquivIn V₀ x).apply_symm_apply
  refine ⟨e, fun J w => ⟨fun hw => ?_, h2 J w⟩, h4⟩
  have h5 := h3 _ _ hw
  rw [e.symm_apply_apply] at h5
  exact (funext fun x => h1 x (w x)) ▸ h5

end FurtherProofs.Orbifold.MetricBundle
