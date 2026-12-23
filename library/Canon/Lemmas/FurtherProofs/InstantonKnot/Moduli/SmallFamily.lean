/-
Smooth families of solutions near a given one, with gauge fixing for the metric of the parameter.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Rebase
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.OrderSize
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.SliceZero
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.MeanFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.SmallOrders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.SmallSolution
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.JetSize

/-!
# Smooth families of small solutions

On a closed four-manifold let small solutions of the equations of a family depend smoothly on a
parameter as forms of class `L²_1`.  Then they are smooth in the parameter and the point together.
The metrics of the solutions may differ.

## Main result

* `FurtherProofs.InstantonKnot.Family.isSmoothFamily_of_isSmallSolution`
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [CompactSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}
  {z : Λ × (M → FormSpace)}

/-- The derivatives of small solutions are bounded, locally in the parameter. -/
private theorem exists_eventually_orderSize_le [BoundarylessManifold I M]
    (hz : F.theory.IsField z.2) {X : Type*} [TopologicalSpace X]
    {j : X → Λ × F.imaginaryForms.jets} {s₀ : X} (hj : ContinuousAt j s₀)
    {w : X → M → ImaginaryForm 4} (hw : ∀ s, P.IsSmallSolution z (j s) (w s)) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ᶠ s in 𝓝 s₀, ∀ x, F.imaginaryForms.orderSize m (w s) x ≤ C := by
  set l₀ := z.1 + (j s₀).1
  set G := P.metric l₀
  have hG (x : M) (hx : x ∉ P.core) : G.toFun x = 1 := P.metric_eq_one l₀ hx
  obtain ⟨e, he, -⟩ := F.exists_jetEquiv_formMap P.isCompact_core hG
  have ha (s : X) : F.IsConnection fun y => toForm (w s y) :=
    QuaternionBundle.isConnection_toForm (hw s).isJet.isSmooth
  have hc (s : X) :
      (fun y => toForm (G.formMap y (w s y))) = G.components fun y => toForm (w s y) :=
    funext fun y => (G.toForm_formMap y (w s y)).trans
      (G.componentMap_apply (fun y => toForm (w s y)) y)
  have hw' (s : X) := he _ _ (hw s).isJet
  obtain ⟨C, hC⟩ := F.toMetricBundle.exists_orderSize_le_components P.isCompact_core hG m
  obtain ⟨D, hD⟩ : ∃ D : ℝ≥0, ∀ᶠ s in 𝓝 s₀, ∀ x,
      (F.stretch G).imaginaryForms.orderSize m (fun y => G.formMap y (w s y)) x ≤ D := by
    refine (P.rebase l₀).exists_orderSize_le_of_tendsto (P.rebase_metric_self l₀)
      ((F.isConnection_components G).2 hz.1) (l := fun s => z.1 + (j s).1)
      (continuousAt_const.add hj.fst) (fun s => (hw' s).isSmooth) (hw' s₀).isSmooth ?_
      (fun s x => ?_) m
    · have h1 := ENNReal.Tendsto.const_mul (a := 2) (tendsto_iff_edist_tendsto_0.1
        (e.continuous.continuousAt.comp hj.snd)) (Or.inr ENNReal.ofNat_ne_top)
      rw [mul_zero] at h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
        fun s => ((hw' s).sub (hw' s₀)).eLpNorm_orderSize_le.trans_eq ?_
      rw [edist_eq_enorm_sub]
      rfl
    · have h1 := congrFun (hw s).isSolution.equation_eq_zero x
      rw [← Problem.equation_rebase _ (G := G) (hz.1.add (ha s)).1, G.components_add, ← hc] at h1
      have h2 : Problem.carry (Equiv.refl M) (G.componentEquiv _) 0 z.2 = G.components z.2 :=
        funext fun y => (add_zero _).trans (G.componentEquiv_apply z.2 y)
      have h3 : (fun y => toForm (G.formMap y (w s y))) =
          fun y => toForm (G.componentEquivIn imaginary y (w s y)) :=
        (hc s).trans (funext fun y => (G.coe_componentMapIn_apply (w s) y).symm)
      have h4 := ((P.problem fun _ _ => (0 : ℝ)).transferRebase P.isCompact_core hG).fixing_eq
        (z.1 + (j s).1) 0 x hz (hw s).isJet.isSmooth
      rw [← h2] at h1 ⊢
      refine (congrArg₂ (· + ·) h1 ?_).trans (add_zero 0)
      rw [h3]
      exact h4.trans (congrFun (hw s).fixing_eq_zero x)
  refine ⟨C * D, hD.mono fun s hs x => ?_⟩
  have h1 := QuaternionBundle.isParallel_imaginaryPart.orderSize_le norm_imaginaryPart_le m
    (ha s).1 x
  simp only [ContinuousLinearMap.coe_coe, imaginaryPart_toForm] at h1
  have h2 := QuaternionBundle.isParallel_toForm.orderSize_le (fun v => (toForm.norm_map v).le) m
    (hw' s).isSmooth x
  simp only [LinearIsometry.coe_toLinearMap, hc] at h2
  rw [ENNReal.coe_mul]
  exact h1.trans ((hC _ (ha s).1 x).trans (mul_le_mul' le_rfl (h2.trans (hs x))))

/-- **Smooth families of small solutions** on a closed four-manifold. -/
theorem isSmoothFamily_of_isSmallSolution [I.Boundaryless] (hz : F.theory.IsField z.2) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {U : Set X} (hU : IsOpen U)
    {j : X → Λ × F.imaginaryForms.jets} (hj : ContDiffOn ℝ ∞ j U) {w : X → M → ImaginaryForm 4}
    (hw : ∀ s ∈ U, P.IsSmallSolution z (j s) (w s)) : F.imaginaryForms.IsSmoothFamily U w := by
  refine F.imaginaryForms.isSmoothFamily_of_contDiffOn_Lp hU (fun s hs => (hw s hs).isJet.isSmooth)
    (fun s hs K _ m => ?_) (F.imaginaryForms.jetValue.contDiff.comp_contDiffOn
      (contDiff_snd.comp_contDiffOn hj)) fun s hs => (hw s hs).isJet.fst_ae_eq
  obtain ⟨C, hC⟩ := exists_eventually_orderSize_le hz (s₀ := (⟨s, hs⟩ : U))
    hj.continuousOn.domRestrict.continuousAt (w := fun s => w s) (fun s => hw s s.2) m
  refine ⟨C, ?_⟩
  rw [← map_nhds_subtype_coe_eq_nhds hs (hU.mem_nhds hs), eventually_map]
  exact hC.mono fun s h x _ => h x

end FurtherProofs.InstantonKnot.Family
