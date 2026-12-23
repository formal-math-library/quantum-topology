/-
Perturbations which are given on the components of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.TermCombination

/-!
# Perturbations on the components

A perturbation of the Chern-Simons function over a closed and open part of an orbifold is one over
the whole orbifold, which depends on the connection over this part only.  So perturbations over the
components have a sum, and this does not mix the components.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.IsClopenPart.extendTerm`: the extension of a perturbation.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.exists_areLocalParts`: the sum.
-/

open scoped Manifold Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (Majorant)

noncomputable section

namespace FurtherProofs.Orbifold

namespace MetricBundle.IsClopenPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {j : OpenPartialHomeomorph X' X}
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace X'] [BorelSpace X']

/-- Averages in the part as averages in the orbifold. -/
def extendMajorant {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' X' n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V} {G : MetricBundle T' V}
    (h : F.IsClopenPart G j) (J : Majorant T'.volume) : Majorant T.volume where
  toFun f := Function.extend j (J.toFun (f ∘ j)) 0
  bound := J.bound
  mono {f g} hfg x := by
    by_cases hx : ∃ y, j y = x
    · obtain ⟨y, rfl⟩ := hx
      simp only [h.injective.extend_apply]
      exact J.mono (fun z => hfg (j z)) y
    · simp only [Function.extend_apply' _ _ _ hx, le_refl]
  add_le {f g} hf hg x := by
    have hj := h.isOpenEmbedding.measurableEmbedding.measurable
    rw [Pi.add_apply]
    by_cases hx : ∃ y, j y = x
    · obtain ⟨y, rfl⟩ := hx
      simp only [h.injective.extend_apply]
      exact J.add_le (hf.comp hj) (hg.comp hj) y
    · simp only [Function.extend_apply' _ _ _ hx, Pi.zero_apply, zero_le]
  smul c f hf := funext fun x => by
    have hj := h.isOpenEmbedding.measurableEmbedding.measurable
    by_cases hx : ∃ y, j y = x
    · obtain ⟨y, rfl⟩ := hx
      simp only [h.injective.extend_apply]
      exact congrFun (J.smul c (hf.comp hj)) y
    · simp only [Function.extend_apply' _ _ _ hx, Pi.zero_apply, mul_zero]
  measurable {f} hf := by
    have hj := h.isOpenEmbedding.measurableEmbedding
    exact hj.measurable_extend (J.measurable (hf.comp hj.measurable)) measurable_zero
  eLpNorm_le {f p} hf hp := by
    have hj := h.isOpenEmbedding.measurableEmbedding.measurable
    rw [h.eLpNorm_extend]
    exact (J.eLpNorm_le (hf.comp hj) hp).trans (mul_le_mul_right (h.eLpNorm_comp_le f p) _)

variable {T : MetricFrame I X 3} {T' : MetricFrame I' X' 3} {F : QuaternionBundle T}
  {G : QuaternionBundle T'} (h : F.toMetricBundle.IsClopenPart G.toMetricBundle j)

theorem extendMajorant_apply (J : Majorant T'.volume) (f : X → ℝ≥0∞) (y : X') :
    (h.extendMajorant J).toFun f (j y) = J.toFun (f ∘ j) y := h.injective.extend_apply _ _ _

/-- The averages over the slices of the cylinder. -/
theorem extendMajorant_slice (J : Majorant T'.volume) (f : ℝ × X → ℝ≥0∞) :
    (fun p : ℝ × X => (h.extendMajorant J).toFun (fun y => f (p.1, y)) p.2) =
      Function.extend (Prod.map id j)
        (fun p : ℝ × X' => J.toFun (fun y => f (p.1, j y)) p.2) 0 :=
  funext fun p => (MetricBundle.IsWindow.extend_prodMap h.injective
    (fun p : ℝ × X' => J.toFun (fun y => f (p.1, j y)) p.2) p).symm

/-- **The extension of a field** on a closed and open part by zero. -/
def extendField (P : SliceField G) : SliceField F where
  toFun A := Function.extend j (P.toFun (A ∘ j)) 0
  deriv A a := Function.extend j (P.deriv (A ∘ j) (a ∘ j)) 0
  majorant := h.extendMajorant P.majorant
  bound := P.bound
  isConnectionPath hA := h.isConnectionPath_extend (P.isConnectionPath (h.isConnectionPath_comp hA))
  isConnectionPath_deriv hA ha := h.isConnectionPath_extend
    (P.isConnectionPath_deriv (h.isConnectionPath_comp hA) (h.isConnectionPath_comp ha))
  hasDerivAt {A} t x hA := by
    by_cases hx : ∃ y, j y = x
    · obtain ⟨y, rfl⟩ := hx
      simp only [h.injective.extend_apply]
      exact P.hasDerivAt t y (h.isConnectionPath_comp hA)
    · simp only [Function.extend_apply' _ _ _ hx]
      exact hasDerivAt_const t _
  deriv_add {A a b} hA ha hb := by
    rw [← Function.extend_add, add_zero, ← P.deriv_add (h.isConnection_comp hA)
      (h.isConnection_comp ha) (h.isConnection_comp hb)]
    rfl
  deriv_smul {A a} c hA ha := by
    rw [← Function.extend_smul, smul_zero, ← P.deriv_smul c (h.isConnection_comp hA)
      (h.isConnection_comp ha)]
    rfl
  enorm_le {A} x hA := by
    by_cases hx : ∃ y, j y = x
    · obtain ⟨y, rfl⟩ := hx
      rw [h.injective.extend_apply]
      exact P.enorm_le y (h.isConnection_comp hA)
    · rw [Function.extend_apply' _ _ _ hx, Pi.zero_apply, enorm_zero]
      exact zero_le
  enorm_mul_sub_le {A B f} x hA hB hf := by
    by_cases hx : ∃ y, j y = x
    · obtain ⟨y, rfl⟩ := hx
      rw [h.extendMajorant_apply]
      simp only [h.injective.extend_apply]
      refine (P.enorm_mul_sub_le y (h.isConnection_comp hA) (h.isConnection_comp hB)
        (h.isSmooth_comp hf)).trans_eq (congrArg (fun g => P.majorant.toFun g y)
          (funext fun z => ?_))
      simp only [h.deriv_comp (hf.isDiffAt _)]
      rfl
    · simp only [Function.extend_apply' _ _ _ hx, Pi.zero_apply, PiLp.zero_apply, mul_zero,
        zero_mul, sub_zero]
      exact enorm_zero.trans_le zero_le
  enorm_deriv_le {A a} x hA ha := by
    by_cases hx : ∃ y, j y = x
    · obtain ⟨y, rfl⟩ := hx
      rw [h.extendMajorant_apply, h.injective.extend_apply]
      exact P.enorm_deriv_le y (h.isConnection_comp hA) (h.isConnection_comp ha)
    · rw [Function.extend_apply' _ _ _ hx, Pi.zero_apply, enorm_zero]
      exact zero_le
  enorm_deriv_sub_le {A a b} x hA ha hb := by
    by_cases hx : ∃ y, j y = x
    · obtain ⟨y, rfl⟩ := hx
      simp only [h.extendMajorant_apply, h.injective.extend_apply]
      exact P.enorm_deriv_sub_le y (h.isConnection_comp hA) (h.isConnection_comp ha)
        (h.isConnection_comp hb)
    · simp only [Function.extend_apply' _ _ _ hx, Pi.zero_apply, sub_zero, enorm_zero, zero_le]
  enorm_secondDifference_le {A a b c} x hA ha hb hc := by
    by_cases hx : ∃ y, j y = x
    · obtain ⟨y, rfl⟩ := hx
      simp only [h.extendMajorant_apply, h.injective.extend_apply]
      exact P.enorm_secondDifference_le y (h.isConnection_comp hA) (h.isConnection_comp ha)
        (h.isConnection_comp hb) (h.isConnection_comp hc)
    · simp only [Function.extend_apply' _ _ _ hx, Pi.zero_apply, sub_zero, add_zero, enorm_zero,
        zero_le]
  measurable_majorant {f} hf := by
    have hj := h.cylinder.isOpenEmbedding.measurableEmbedding
    rw [h.extendMajorant_slice]
    exact hj.measurable_extend (P.measurable_majorant (hf.comp hj.measurable)) measurable_zero
  majorant_one_le x := by
    by_cases hx : ∃ y, j y = x
    · obtain ⟨y, rfl⟩ := hx
      rw [h.extendMajorant_apply]
      exact P.majorant_one_le y
    · exact (Function.extend_apply' _ _ _ hx).trans_le zero_le
  eLpNorm_six_le {a} ha := by
    have h1 : G.cylinder.IsConnection (a ∘ Prod.map id j) :=
      isConnection_comp (F := F.cylinder) (G := G.cylinder) h.cylinder ha
    have h2 : G.cylinder.forms.orderSize 1 (a ∘ Prod.map id j) =
      F.cylinder.forms.orderSize 1 a ∘ Prod.map id j := h.cylinder.forms.orderSize_comp 1 ha.1
    rw [h.extendMajorant_slice P.majorant fun p => ‖a p‖ₑ]
    refine ((h.cylinder.eLpNorm_extend _ 6).trans_le (P.eLpNorm_six_le h1)).trans ?_
    rw [h2]
    exact mul_le_mul_right (h.cylinder.eLpNorm_comp_le _ 2) _
  orderSize_le m := by
    obtain ⟨C, hC⟩ := P.orderSize_le m
    refine ⟨C, fun A t x R hA hR h1 => ?_⟩
    have hA' := h.isConnectionPath_comp hA
    refine (congrFun (h.orderSize_path_extend (P.isConnectionPath hA') m t) x).trans_le ?_
    by_cases hx : ∃ y, j y = x
    · obtain ⟨y, rfl⟩ := hx
      rw [h.injective.extend_apply]
      refine hC _ t y R hA' hR fun i hi him => (h1 i hi him).trans' (le_of_eq ?_)
      rw [h.extendMajorant_apply]
      exact congrArg (fun f => P.majorant.toFun f y)
        (funext fun z => h.orderSize_path_comp hA i t z)
    · rw [Function.extend_apply' _ _ _ hx]
      exact zero_le
  orderSize_deriv_le m := by
    obtain ⟨C, hC⟩ := P.orderSize_deriv_le m
    refine ⟨C, fun A a t x R B hA ha hR h1 h2 => ?_⟩
    have hA' := h.isConnectionPath_comp hA
    have ha' := h.isConnectionPath_comp ha
    refine (congrFun (h.orderSize_path_extend (P.isConnectionPath_deriv hA' ha') m t) x).trans_le ?_
    by_cases hx : ∃ y, j y = x
    · obtain ⟨y, rfl⟩ := hx
      rw [h.injective.extend_apply]
      refine hC _ _ t y R B hA' ha' hR (fun i hi him => (h1 i hi him).trans' (le_of_eq ?_))
        fun i him => (h2 i him).trans' (le_of_eq ?_)
      · rw [h.extendMajorant_apply]
        exact congrArg (fun f => P.majorant.toFun f y)
          (funext fun z => h.orderSize_path_comp hA i t z)
      · rw [h.extendMajorant_apply]
        exact congrArg (fun f => P.majorant.toFun f y)
          (funext fun z => h.orderSize_path_comp ha i t z)
    · rw [Function.extend_apply' _ _ _ hx]
      exact zero_le

/-- **The extension of a perturbation** of a closed and open part. -/
def extendTerm (P : SliceTerm G) : SliceTerm F where
  toSliceField := h.extendField P.toSliceField
  function A := P.function (A ∘ j)
  abs_function_le hA := P.abs_function_le (h.isConnection_comp hA)
  function_gaugeTransform {A u} hA hu := by
    rw [h.gaugeTransform_comp hu]
    exact P.function_gaugeTransform (h.isConnection_comp hA) (h.comp_mem_gaugeGroup hu)
  hasDerivAt_function {A} t hA := by
    refine (P.hasDerivAt_function t (h.isConnectionPath_comp hA)).congr_deriv ?_
    rw [← h.integral_extend]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show _ = ⟪Function.extend j (P.toFun (A t ∘ j)) 0 x, _⟫
    by_cases hx : ∃ y, j y = x
    · obtain ⟨y, rfl⟩ := hx
      rw [h.injective.extend_apply, h.injective.extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ hx, Function.extend_apply' _ _ _ hx]
      exact (inner_zero_left _).symm

end MetricBundle.IsClopenPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless]

/-- **Perturbations over the components** are the restrictions of one over the whole orbifold. -/
theorem SliceDatum.exists_areLocalParts (N : SliceDatum J)
    (S : ∀ k, SliceTerm (N.component k).bundle) : ∃ T : SliceTerm N.bundle,
      AreLocalParts (fun k => { N.component k with term := S k })
        (fun _ : Fin 1 => { N with term := T }) (fun _ => 0) N.inclusion := by
  have := Fintype.ofFinite (ConnectedComponents N.Slice)
  refine ⟨SliceTerm.combination (fun k => (N.isClopenPart_component k).extendTerm (S k)) fun _ => 1,
    ⟨N.isClopenPart_component, ?_, fun ⟨i, x⟩ => ?_⟩, fun e A hA => funext fun y => ?_⟩
  · rintro ⟨c, x, hx⟩ ⟨d, y, hy⟩ h
    obtain rfl : x = y := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    obtain rfl : c = d := Eq.trans (Eq.symm hx) hy
    rfl
  · obtain rfl := Subsingleton.elim 0 i
    exact ⟨⟨x, ⟨x, rfl⟩⟩, rfl⟩
  · show _ = (SliceTerm.combination _ _).toFun A (N.inclusion e y)
    rw [SliceTerm.combination_toFun, Finset.sum_apply, Finset.sum_eq_single e (fun k _ hk => ?_)
      fun h => absurd (Finset.mem_univ e) h, one_smul]
    · exact ((N.isClopenPart_component e).injective.extend_apply _ _ y).symm
    · rw [one_smul]
      refine Function.extend_apply' _ _ _ fun ⟨z, hz⟩ => hk ?_
      exact z.2.symm.trans ((congrArg ConnectedComponents.mk hz).trans y.2)

end FurtherProofs.Orbifold
