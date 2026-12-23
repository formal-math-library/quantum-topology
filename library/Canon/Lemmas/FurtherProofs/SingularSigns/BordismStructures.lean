/-
The complex structures of sections over a cobordism, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismForms
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismSpaces
import Canon.Lemmas.FurtherProofs.SingularSigns.MatrixClasses

/-!
# Complex structures of sections over a cobordism

An almost complex structure of `ℝ × S³` makes the sections over a cobordism complex, and with them
the weighted spaces of classes of sections.  If the structure is a self-dual two-form of length one
over the orbifold of the cobordism, then these complex structures are the products with this form.

## Main results

* `FurtherProofs.Orbifold.BordismSpaces.exists_unknown`: **one-forms**.
* `FurtherProofs.Orbifold.BordismSpaces.exists_value`: **values** of the linearised equations.
-/

open scoped Quaternion Matrix
open SingularInstanton MeasureTheory Set
open Quaternion (linearIsometryEquivTuple)

noncomputable section

namespace FurtherProofs.Orbifold.BordismSpaces

open InstantonKnot (ImaginaryForm fieldForm formProduct readPath readValue toForm_imaginaryProduct)

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4}
  {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]} {𝒮 : BordismSpaces F V G R r} {ε : ℝ}

/-- The class of a section which is turned by matrices over the complement. -/
private theorem eq_mapClass (h : IsCobordism V G A₀ R F r) {M : Gram4} {y z : SectionClass}
    (hy : (cobordismSpaces V G).IsSupported y) (hz : (cobordismSpaces V G).IsSupported z)
    (e : ∀ᵐ x ∂T.volume, (r x).2 ∈ V (r x).1 →
      valueAt (fun t => applyMatrix (M t) (ofClass y t))
        ((r x).1, linearIsometryEquivTuple (r x).2) =
          valueAt (ofClass z) ((r x).1, linearIsometryEquivTuple (r x).2)) :
    z = mapClass (fun u t => applyMatrix (M t) (u t)) y := by
  rw [← SobolevData.matrixClass_eq hy]
  refine (h.toClass_eq (fun t x hx => ⟨indicator_of_notMem hx _, fun a => indicator_of_notMem hx _⟩)
    hz ?_).symm
  filter_upwards [e, h.ae_mem] with x hx hV
  rw [← hx hV]
  have h2 : toQuaternion (linearIsometryEquivTuple (r x).2) ∈ V (r x).1 :=
    (linearIsometryEquivTuple.symm_apply_apply (r x).2).symm ▸ hV
  exact Prod.ext (indicator_of_mem h2 _) (funext fun a => indicator_of_mem h2 _)

/-- Every square integrable form over the orbifold is given by a value. -/
private theorem surjective_tgt (h : IsCobordism V G A₀ R F r) :
    Function.Surjective (𝒮.realisation ε).tgt := by
  intro f
  obtain ⟨B, hB⟩ := h.exists_valueSpace ε
  set u := B.equiv.symm (valueScale.compLpL T.volume 2 f)
  have hu : (u : SectionClass) ∈ 𝒮.values ε := (𝒮.coe_values ε).ge (B.coe_space.le u.2)
  refine ⟨⟨u, hu⟩, Lp.ext ?_⟩
  filter_upwards [𝒮.toForm_tgt ε ⟨u, hu⟩, (hB u u.2 _).1 (B.is_symm _),
    valueScale.coeFn_compLpL T.volume 2 f] with x h1 h2 h3
  refine InstantonKnot.toForm.injective (h1.trans (h2.symm.trans ?_))
  rw [h3, valueScale.symm_apply_apply]

variable (h : IsCobordism V G A₀ R F r) {w : F.TwoForm} {J : Gram4} (hw : w.IsOf V G R r J)
include h hw

/-- **The complex structure of the values.** -/
theorem exists_value (y : 𝒮.values ε) : ∃ z : 𝒮.values ε,
    (z : SectionClass) = mapClass (valueStructure G J) y ∧
      (𝒮.realisation ε).tgt z = w.lpStructure ((𝒮.realisation ε).tgt y) := by
  obtain ⟨z, hz⟩ := surjective_tgt (𝒮 := 𝒮) h (w.lpStructure ((𝒮.realisation ε).tgt y))
  refine ⟨z, eq_mapClass h (SobolevData.isSupported_of_mem ((𝒮.coe_values ε).le y.2))
    (SobolevData.isSupported_of_mem ((𝒮.coe_values ε).le z.2)) ?_, hz⟩
  filter_upwards [𝒮.toForm_tgt ε z, 𝒮.toForm_tgt ε y, w.coeFn_lpStructure
    ((𝒮.realisation ε).tgt y)] with x h1 h2 h3 hV
  refine h.valueAt_eq_of_readValue hV (smul_right_injective _ (Real.exp_pos (ε * (r x).1)).ne' ?_)
  refine (congrArg (_ • ·) (hw.readValue_eq _ hV)).trans (Eq.trans ?_ h1)
  rw [hz, h3, map_neg, toForm_imaginaryProduct, h2, map_smul, smul_neg]

/-- **The complex structure of the one-forms.** -/
theorem exists_unknown (u : 𝒮.unknowns ε) : ∃ z : 𝒮.unknowns ε,
    (z : SectionClass) = mapClass (oneFormStructure J) u ∧
      (𝒮.realisation ε).emb z = w.jetStructure ((𝒮.realisation ε).emb u) := by
  obtain ⟨z, hz⟩ := 𝒮.surjective_emb ε (w.jetStructure ((𝒮.realisation ε).emb u))
  refine ⟨z, eq_mapClass h (SobolevData.isSupported_of_mem (𝒮.subset_squareIntegrable ε u.2))
    (SobolevData.isSupported_of_mem (𝒮.subset_squareIntegrable ε z.2)) ?_, hz⟩
  filter_upwards [𝒮.toForm_emb ε z, 𝒮.toForm_emb ε u, w.coeFn_lpStructure
    (F.imaginaryForms.jetValue ((𝒮.realisation ε).emb u))] with x h1 h2 h3 hV
  refine h.valueAt_eq_of_readPath hV (smul_right_injective _ (Real.exp_pos (ε * (r x).1)).ne' ?_)
  refine (congrArg (_ • ·) (hw.readPath_eq _ hV)).trans (Eq.trans ?_ h1)
  rw [hz, w.jetValue_jetStructure, h3, map_neg, toForm_imaginaryProduct, h2, map_smul, smul_neg]

end FurtherProofs.Orbifold.BordismSpaces
