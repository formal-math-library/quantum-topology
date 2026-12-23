/-
One-forms with imaginary values for another Riemannian metric on an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.SliceZero
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.SliceSpaces
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.FamilySpaces
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Embedding

/-!
# One-forms with imaginary values for another metric

Let a Riemannian metric on an orbifold be changed on a compact set.  The one-forms with imaginary
values of class `L²_1` are the same for the new metric, up to the change of their components, and
their embedding in `L⁴` does not get lost.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsJetField.isEmbedded`: the embedding in `L⁴` for another
  metric.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_jetEquiv_formMap`: one-forms of class `L²_1` for
  another metric.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm toForm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]

namespace MetricFrame.Stretch

variable {T : MetricFrame I X 4} (G : T.Stretch)

/-- The way back is inverse to the change of the components. -/
theorem formMap_formMap_inv (x : X) (a : ImaginaryForm 4) :
    G.formMap x (G.inv.formMap x a) = a := toForm.injective <| by
  rw [toForm_formMap, toForm_formMap, G.inv.componentMap_apply fun _ => toForm a,
    G.componentMap_apply, G.components_components_inv]

theorem formMap_inv_formMap (x : X) (a : ImaginaryForm 4) :
    G.inv.formMap x (G.formMap x a) = a := toForm.injective <| by
  rw [toForm_formMap, toForm_formMap, G.componentMap_apply fun _ => toForm a,
    G.inv.componentMap_apply, G.components_inv]

end MetricFrame.Stretch

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]

namespace MetricBundle.IsJetField

/-- Fields of linear maps on one-forms with imaginary values. -/
theorem imaginaryForms {T T' : MetricFrame I X 4} {F : QuaternionBundle T}
    {F' : QuaternionBundle T'} {Y : X → FormSpace →L[ℝ] FormSpace}
    {Z : X → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4} {C : ℝ≥0}
    (h : IsJetField F.forms F'.forms Y C) (hZ : ∀ x a, toForm (Z x a) = Y x (toForm a)) :
    IsJetField F.imaginaryForms F'.imaginaryForms Z C :=
  isJetField_iff_cover.2 (InstantonKnot.MetricBundle.IsJetField.imaginaryForms (F := F.onCover)
    (F' := F'.onCover) (isJetField_iff_cover.1 h) fun _ => hZ _)

/-- **The embedding in `L⁴` for another metric.** -/
theorem isEmbedded [T2Space X] {n : ℕ} {T T' : MetricFrame I X n} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle T V} {F' : MetricBundle T' W}
    {Y : X → V →L[ℝ] W} {Z : X → W →L[ℝ] V} {C C' D : ℝ≥0} (hY : IsJetField F F' Y C)
    (hZ : IsJetField F' F Z C') (h : ∀ x p, Z x (Y x p) = p) (h' : ∀ x p, Y x (Z x p) = p)
    (hD : F.IsEmbedded D) : F'.IsEmbedded (C * (C * (D * (4 * C' ^ 2)))) := by
  obtain ⟨e, -, he, -, -, hv⟩ := hY.exists_jetEquiv hZ h h'
  intro J
  obtain ⟨J, rfl⟩ := e.surjective J
  have h1 := he (e J)
  rw [e.symm_apply_apply] at h1
  have h2 : ‖J‖ₑ ≤ (4 * C' ^ 2 : ℝ≥0) * ‖e J‖ₑ := by
    rw [enorm_eq_nnnorm, enorm_eq_nnnorm]
    exact_mod_cast h1
  rw [eLpNorm_congr_ae (hv J)]
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := F.jetValue J) (c := C)
    (ae_of_all _ fun x => (Y x).le_of_opNorm_le (hY.norm_le x) _) 4).trans ?_
  rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc,
    mul_assoc, mul_assoc]
  exact mul_le_mul_right ((PropertyP.eLpNorm_le_mul_of_le_smul hY.volume_le hY.one_le
    (by norm_num) _).trans (mul_le_mul_right ((hD J).trans (mul_le_mul_right h2 _)) _)) _

end MetricBundle.IsJetField

namespace QuaternionBundle

variable [T2Space X] {T : MetricFrame I X 4} {G : T.Stretch} {K : Set X} (F : QuaternionBundle T)
  (hK : IsCompact K) (h1 : ∀ x ∉ K, G.toFun x = 1)
include hK h1

/-- One-forms with imaginary values for two metrics. -/
theorem exists_isJetField_formMap :
    (∃ C, MetricBundle.IsJetField F.imaginaryForms (F.stretch G).imaginaryForms G.formMap C) ∧
      ∃ C, MetricBundle.IsJetField (F.stretch G).imaginaryForms F.imaginaryForms G.inv.formMap C :=
  (F.toMetricBundle.exists_isJetField_forms hK h1).imp
    (Exists.imp fun _ h => h.imaginaryForms (F := F) (F' := F.stretch G) G.toForm_formMap)
    (Exists.imp fun _ h => h.imaginaryForms (F := F.stretch G) (F' := F) G.inv.toForm_formMap)

/-- **One-forms of class `L²_1` for another metric.** -/
theorem exists_jetEquiv_formMap :
    ∃ e : F.imaginaryForms.jets ≃L[ℝ] (F.stretch G).imaginaryForms.jets,
    (∀ (J : F.imaginaryForms.jets) (w : X → ImaginaryForm 4), F.imaginaryForms.IsJet J.1 w →
      (F.stretch G).imaginaryForms.IsJet (e J).1 fun x => G.formMap x (w x)) ∧
    ∀ (J : (F.stretch G).imaginaryForms.jets) (w : X → ImaginaryForm 4),
      (F.stretch G).imaginaryForms.IsJet J.1 w →
        F.imaginaryForms.IsJet (e.symm J).1 fun x => G.inv.formMap x (w x) := by
  obtain ⟨⟨C, h⟩, C', h'⟩ := F.exists_isJetField_formMap hK h1
  obtain ⟨e, -, -, h2, h3, -⟩ := h.exists_jetEquiv h' G.formMap_inv_formMap G.formMap_formMap_inv
  exact ⟨e, h2, h3⟩

end QuaternionBundle

end FurtherProofs.Orbifold
