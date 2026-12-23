/-
Borders of smooth sections with compact support over a cobordism, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.BoundedBorders
import Canon.Lemmas.FurtherProofs.SingularCobordism.TestSections
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismSpaces

/-!
# Borders of smooth sections over a cobordism

The framings of an operator over a cobordism are borders of smooth sections with compact support
over the complement of a surface and a sheet in `ℝ × S³`.  Over the four-orbifold these are borders
of forms which are bounded in time.

## Main results

* `FurtherProofs.Orbifold.BordismSpaces.isBoundedFunction`: the functions over the orbifold.
* `FurtherProofs.Orbifold.BordismSpaces.isBoundedBorder`: the borders over the orbifold.
-/

open scoped Quaternion RealInnerProductSpace
open SingularInstanton MeasureTheory Set
open Quaternion (linearIsometryEquivTuple)
open FurtherProofs.InstantonKnot (readValue)

noncomputable section

namespace FurtherProofs.Orbifold.BordismSpaces

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4}
  {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]} {𝒮 : BordismSpaces F V G R r}

omit [I.Boundaryless] in
/-- Smooth sections with compact support are values for all weights. -/
theorem toClass_mem_values (h : IsCobordism V G A₀ R F r) {φ : PairPath}
    (hφ : φ ∈ (cobordismSpaces V G).testSections) (ε : ℝ) : toClass φ ∈ 𝒮.values ε :=
  (𝒮.coe_values ε).ge (h.isNormFrame_selfDualNorm.isQuadratic.toClass_mem ε hφ)

/-- Smooth sections with compact support over the orbifold. -/
theorem toForm_tgt_toClass (h : IsCobordism V G A₀ R F r) {φ : PairPath}
    (hφ : φ ∈ (cobordismSpaces V G).testSections) {ε : ℝ} (hf : toClass φ ∈ 𝒮.values ε) :
    ∀ᵐ x ∂T.volume, InstantonKnot.toForm ((𝒮.realisation ε).tgt ⟨_, hf⟩ x) =
      Real.exp (ε * (r x).1) • readValue R r φ x := by
  filter_upwards [𝒮.toForm_tgt ε ⟨_, hf⟩, h.isVolume.quasiMeasurePreserving.ae
    (coeFn_toClass (SobolevData.aestronglyMeasurable_of_test hφ))] with x e1 e2
  have h1 : toQuaternion (linearIsometryEquivTuple (r x).2) = (r x).2 :=
    linearIsometryEquivTuple.symm_apply_apply _
  simp only [valueAt, h1] at e2
  simp only [e1, readValue, ofClass, e2]

/-- **Integrals against smooth sections with compact support** over the orbifold. -/
theorem isBoundedFunction (h : IsCobordism V G A₀ R F r) {q : PairPath → ℝ}
    (hq : q ∈ (cobordismSpaces V G).testForms) :
    F.IsBoundedFunction (fun x => (r x).1) 𝒮.realisation fun u => q (ofClass u) := by
  have : T2Space X := .of_injective_continuous h.injective h.continuous
  obtain ⟨η, hη, rfl⟩ := hq
  obtain ⟨φ, hφ, e'⟩ := h.isNormFrame_formNorm.exists_integralAgainst_eq h.isVolume 0 hη
  obtain ⟨w, hw, hc, ew⟩ := h.exists_isSmooth_readPath hφ
  obtain ⟨J, hJ⟩ := hw.exists_isJet hc
  obtain ⟨a, ha⟩ := hc.exists_bound_of_continuousOn h.continuous.fst.continuousOn
  refine ⟨F.imaginaryForms.jetValue J, a, ?_, fun ε u => ?_⟩
  · filter_upwards [hJ.fst_ae_eq] with x e1 hx
    exact e1.trans (image_eq_zero_of_notMem_tsupport fun h1 => (ha x h1).not_gt hx)
  · refine (e' _).trans (integral_congr_ae ?_)
    filter_upwards [hJ.fst_ae_eq, 𝒮.toForm_emb ε u] with x e1 e2
    have e3 : F.imaginaryForms.jetValue J x = w x := e1
    rw [← InstantonKnot.toForm.inner_map_map, map_smul, e2, e3, ew, real_inner_smul_left,
      real_inner_smul_right, ← mul_assoc, ← Real.exp_add, mul_zero, zero_mul, neg_add_cancel]

/-- **Borders of smooth sections with compact support** over the orbifold. -/
theorem isBoundedBorder (h : IsCobordism V G A₀ R F r) {b : Border PairPath PairPath}
    (hb : (cobordismSpaces V G).IsTestBorder b) :
    F.IsBoundedBorder (fun x => (r x).1) 𝒮.realisation (classBorder b) := by
  have h0 (ε : ℝ) (j : Fin b.m) := toClass_mem_values (𝒮 := 𝒮) h (hb.1 j) ε
  have h1 (ε : ℝ) (j : Fin b.m) := toForm_tgt_toClass h (hb.1 j) (h0 ε j)
  refine ⟨h0, fun k => ⟨_, hb.2 k, rfl⟩, fun j => ?_, fun k => isBoundedFunction h (hb.2 k)⟩
  obtain ⟨-, -, -, K, hK, -, hφ⟩ := hb.1 j
  obtain ⟨a, ha⟩ := hK.exists_bound_of_continuousOn continuous_fst.continuousOn
  refine ⟨(𝒮.realisation 0).tgt ⟨_, h0 0 j⟩, a, ?_, fun ε => ?_⟩
  · filter_upwards [h1 0 j] with x e1 hx
    obtain ⟨h2, h3⟩ := hφ (r x).1 (r x).2 fun h2 => (ha _ h2).not_gt hx
    refine InstantonKnot.toForm.injective (e1.trans ?_)
    refine PiLp.ext (Fin.cases ?_ fun i => ?_) <;> simp [readValue, h2, h3]
  · filter_upwards [h1 0 j, h1 ε j] with x e1 e2
    refine InstantonKnot.toForm.injective (e2.trans ?_)
    rw [map_smul, e1, zero_mul, Real.exp_zero, one_smul]

end FurtherProofs.Orbifold.BordismSpaces
