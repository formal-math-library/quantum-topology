/-
One-forms with values in a subbundle, for another Riemannian metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Spaces

/-!
# One-forms for another metric

Let a Riemannian metric be changed on a compact set.  The covariant derivative of a one-form for the
new metric is that for the old one up to a bounded term of order zero with compact support.  The
one-forms with values in a subbundle of class `L²_1` are the same for both metrics.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.componentMapIn`: the change of the components
  of one-forms with values in a subspace, at a point.
* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.componentEquivIn`: the same as an equivalence.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_deriv_components`: the covariant derivatives.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_deriv_componentsIn`: the same for forms with
  values in a subbundle.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_jetEquiv_componentsIn`: the spaces `L²_1`.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V₀ : Submodule ℝ V} (G : T.Stretch)

namespace MetricFrame.Stretch

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

/-- The change of the components of one-forms with values in a subspace, at a point. -/
def componentMapIn (V₀ : Submodule ℝ V) (x : M) : valuesIn n V₀ →L[ℝ] valuesIn n V₀ :=
  (G.componentMap V x).restrict fun a ha i => by
    rw [G.componentMap_apply fun _ => a, G.components_apply]
    exact sum_mem fun j _ => V₀.smul_mem _ (ha j)

/-- The value of the change of the components. -/
theorem coe_componentMapIn_apply (a : M → valuesIn n V₀) (x : M) :
    (G.componentMapIn V₀ x (a x) : PiLp 2 fun _ : Fin n => V) =
      G.components (fun y => (a y : PiLp 2 fun _ : Fin n => V)) x :=
  G.componentMap_apply (fun y => (a y : PiLp 2 fun _ : Fin n => V)) x

variable (V₀) in
/-- The change of the components of one-forms with values in a subspace and the way back. -/
def componentEquivIn (x : M) : valuesIn n V₀ ≃L[ℝ] valuesIn n V₀ :=
  .equivOfInverse (G.componentMapIn V₀ x) (G.inv.componentMapIn V₀ x)
    (fun a => Subtype.ext ((G.componentEquiv V x).symm_apply_apply a))
    fun a => Subtype.ext ((G.componentEquiv V x).apply_symm_apply a)

end MetricFrame.Stretch

namespace MetricBundle

variable {F : MetricBundle T V}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- Subbundles are the same for another metric. -/
theorem IsInvariant.stretch (h : F.IsInvariant V₀) : (F.stretch G).IsInvariant V₀ where
  turn_mem := h.turn_mem
  form_mem k i x p hp := by
    show (∑ j, G.toFun x i j • F.form k j x) p ∈ V₀
    rw [LinearMap.sum_apply]
    exact sum_mem fun j _ => V₀.smul_mem _ (h.form_mem k j x hp)

variable [T2Space M] {G} {K : Set M}

/-- The covariant derivative of a one-form where the metrics agree. -/
private theorem deriv_components_of_notMem (hK : IsCompact K) (h : ∀ x ∉ K, G.toFun x = 1) {x : M}
    (hx : x ∉ K) {a : M → PiLp 2 fun _ : Fin n => V} (ha : F.forms.IsSmooth a) (i : Fin n) :
    (F.stretch G).forms.deriv i (G.components a) x =
      ∑ l, G.toFun x i l • G.componentMap V x (F.forms.deriv l a x) := by
  have h1 := congrArg (fun b : PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => V => b i)
    (F.gradient_components hK.isClosed.isOpen_compl h (isSmooth_iff.1 ha x) hx)
  refine h1.trans ?_
  have h2 (b : PiLp 2 fun _ : Fin n => V) : G.componentMap V x b = b := by
    refine PiLp.ext fun i => ?_
    rw [G.componentMap_apply (fun _ => b), G.components_apply, h x hx]
    simp [Matrix.one_apply]
  simp only [h2, h x hx]
  simp [Matrix.one_apply, gradient]

variable [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **The covariant derivatives of a one-form for two metrics** equal off a compact set. -/
theorem exists_deriv_components (hK : IsCompact K) (h : ∀ x ∉ K, G.toFun x = 1) :
    ∃ R : Fin n → M → (PiLp 2 fun _ : Fin n => V) →L[ℝ] PiLp 2 fun _ : Fin n => V,
      (∀ i, StronglyMeasurable (R i)) ∧ (∃ C, ∀ x i, ‖R i x‖ ≤ C) ∧ (∀ x ∉ K, ∀ i, R i x = 0) ∧
        ∀ x a, F.forms.IsDiffAt a x → ∀ i, (F.stretch G).forms.deriv i (G.components a) x =
          ∑ l, G.toFun x i l • G.componentMap V x (F.forms.deriv l a x) + R i x (a x) := by
  have h1 := exists_deriv_field_of_isCompact (F := F.forms) (F' := (F.stretch G).forms)
    (S := G.toFun) (Y := G.componentMap V) (fun _ _ => rfl) G.stronglyMeasurable_apply
    (fun _ => G.exists_abs_le) (fun a ha => ?_) hK fun x hx a ha i => ?_
  · simpa only [G.componentMap_apply] using h1
  · simpa only [G.componentMap_apply] using (F.isSmooth_components G).2 ha
  · simpa only [G.componentMap_apply] using deriv_components_of_notMem hK h hx ha i

/-- The covariant derivatives of a one-form with values in a subbundle, for two metrics. -/
theorem exists_deriv_componentsIn (hV₀ : F.IsInvariant V₀) (hK : IsCompact K)
    (h : ∀ x ∉ K, G.toFun x = 1) : ∃ R : Fin n → M → valuesIn n V₀ →L[ℝ] valuesIn n V₀,
      (∀ i, StronglyMeasurable (R i)) ∧ (∃ C, ∀ x i, ‖R i x‖ ≤ C) ∧ (∀ x ∉ K, ∀ i, R i x = 0) ∧
        ∀ x a, (restrict hV₀.forms).IsDiffAt a x → ∀ i,
          (restrict (hV₀.stretch G).forms).deriv i (fun y => G.componentMapIn V₀ y (a y)) x =
            ∑ l, G.toFun x i l • G.componentMapIn V₀ x ((restrict hV₀.forms).deriv l a x) +
              R i x (a x) := by
  refine exists_deriv_field_of_isCompact (S := G.toFun) (fun _ _ => rfl)
    G.stronglyMeasurable_apply (fun _ => G.exists_abs_le) (fun a ha => ?_) hK
      fun x hx a ha i => ?_
  · rw [isSmooth_restrict] at ha ⊢
    simp only [G.coe_componentMapIn_apply]
    exact (F.isSmooth_components G).2 ha
  · refine Subtype.ext ((coe_deriv_restrict _ _ _ _).trans ?_)
    simp only [G.coe_componentMapIn_apply]
    rw [deriv_components_of_notMem hK h hx ((isSmooth_restrict _).1 ha), Submodule.coe_sum]
    exact Finset.sum_congr rfl fun l _ => congrArg (fun b => G.toFun x i l • G.componentMap V x b)
      (coe_deriv_restrict hV₀.forms l a x).symm

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]

/-- One-forms with values in a subbundle of class `L²_1` for two metrics which are equal off a
compact set. -/
theorem exists_isJetField_componentsIn (hV₀ : F.IsInvariant V₀) (hK : IsCompact K)
    (h : ∀ x ∉ K, G.toFun x = 1) :
    (∃ C, IsJetField (restrict hV₀.forms) (restrict (hV₀.stretch G).forms)
        (G.componentMapIn V₀) C) ∧
      ∃ C, IsJetField (restrict (hV₀.stretch G).forms) (restrict hV₀.forms)
        (G.inv.componentMapIn V₀) C := by
  have h0 := exists_isJetField_forms F hK h
  constructor
  · refine h0.1.imp fun C hC => ?_
    exact hC.restrict hV₀.forms (hV₀.stretch G).forms
      fun x a ha => (G.componentMapIn V₀ x ⟨a, ha⟩).2
  · refine h0.2.imp fun C hC => ?_
    exact hC.restrict (hV₀.stretch G).forms hV₀.forms
      fun x a ha => (G.inv.componentMapIn V₀ x ⟨a, ha⟩).2

omit [SigmaCompactSpace M] in
/-- Fields of linear maps which are inverse to each other. -/
private theorem exists_jetEquiv_of {T' : MetricFrame I M n} {F : MetricBundle T V}
    {F' : MetricBundle T' V} {Y Z : M → V →L[ℝ] V} (hY : ∃ C, IsJetField F F' Y C)
    (hZ : ∃ C, IsJetField F' F Z C) (h : ∀ x p, Z x (Y x p) = p) (h' : ∀ x p, Y x (Z x p) = p) :
    ∃ e : F.jets ≃L[ℝ] F'.jets,
      (∀ (J : F.jets) (w : M → V), F'.IsJet (e J).1 (fun x => Y x (w x)) ↔ F.IsJet J.1 w) ∧
        ∀ J, F'.jetValue (e J) =ᵐ[T'.volume] fun x => Y x (F.jetValue J x) := by
  obtain ⟨C, hC⟩ := hY
  obtain ⟨C', hC'⟩ := hZ
  obtain ⟨e, -, -, h1, h2, h3⟩ := hC.exists_jetEquiv hC' h h'
  refine ⟨e, fun J w => ⟨fun hw => ?_, h1 J w⟩, h3⟩
  simpa only [e.symm_apply_apply, h] using h2 _ _ hw

/-- **The spaces of one-forms with values in a subbundle of class `L²_1` for two metrics** which are
equal off a compact set. -/
theorem exists_jetEquiv_componentsIn (hV₀ : F.IsInvariant V₀) (hK : IsCompact K)
    (h : ∀ x ∉ K, G.toFun x = 1) :
    ∃ e : (restrict hV₀.forms).jets ≃L[ℝ] (restrict (hV₀.stretch G).forms).jets,
      (∀ (J : (restrict hV₀.forms).jets) (w : M → valuesIn n V₀),
        (restrict (hV₀.stretch G).forms).IsJet (e J).1 (fun x => G.componentMapIn V₀ x (w x)) ↔
          (restrict hV₀.forms).IsJet J.1 w) ∧
      ∀ J, (restrict (hV₀.stretch G).forms).jetValue (e J) =ᵐ[(T.stretch G).volume]
        fun x => G.componentMapIn V₀ x ((restrict hV₀.forms).jetValue J x) := by
  have h0 := exists_isJetField_componentsIn hV₀ hK h
  exact exists_jetEquiv_of h0.1 h0.2 (fun x => (G.componentEquivIn V₀ x).symm_apply_apply)
    fun x => (G.componentEquivIn V₀ x).apply_symm_apply

end MetricBundle

end FurtherProofs.InstantonKnot
