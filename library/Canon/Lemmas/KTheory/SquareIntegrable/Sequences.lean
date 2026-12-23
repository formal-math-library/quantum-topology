/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.ChangeFibre
import Canon.Lemmas.KTheory.SquareIntegrable.Tensor
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Square integrable functions of sequences in a group and the unit interval

A compact group acts on the functions of sequences in `G × [0,1]` with values in a Hilbert space
`H` by translating every coordinate, and the unitary group of `H` by multiplying the values: the
change of fibre that tensors with an infinite regular representation.  Tensor products of values
give ones of functions, for which both actions are diagonal.

## Main results

* `KTheory.sequenceChange`: the change of fibre.
* `KTheory.multiplier_eq_of_translate`: multiplications that a translation relates.
* `KTheory.exists_sequenceTensor`: the tensor product with diagonal actions.
-/

open Set Filter MeasureTheory
open scoped Topology unitInterval

noncomputable section

namespace KTheory

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SecondCountableTopology H]

/-- The product measure on sequences in `G × [0,1]`. -/
def sequenceMeasure (ν : Measure G) : Measure (ℕ → G × I) :=
  Measure.infinitePi fun _ : ℕ => ν.prod volume

instance (ν : Measure G) [IsProbabilityMeasure ν] : IsProbabilityMeasure (sequenceMeasure ν) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => ν.prod volume))

/-- The translation of every coordinate. -/
def translateSequence (g : G) (ω : ℕ → G × I) : ℕ → G × I :=
  fun n => (g * (ω n).1, (ω n).2)

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
/-- Translations compose. -/
theorem translateSequence_translateSequence (g h : G) (ω : ℕ → G × I) :
    translateSequence g (translateSequence h ω) = translateSequence (g * h) ω :=
  funext fun n => by simp [translateSequence, mul_assoc]

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
/-- A translation followed by its inverse. -/
theorem translateSequence_inv (g : G) (ω : ℕ → G × I) :
    translateSequence g (translateSequence g⁻¹ ω) = ω :=
  funext fun n => by simp [translateSequence]

variable (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

/-- Translations preserve the measure. -/
theorem measurePreserving_translateSequence (g : G) :
    MeasurePreserving (translateSequence g) (sequenceMeasure ν) (sequenceMeasure ν) := by
  have h : MeasurePreserving (fun q : G × I => (g * q.1, q.2)) (ν.prod volume)
      (ν.prod (volume : Measure I)) :=
    (measurePreserving_mul_left ν g).prod (MeasurePreserving.id _)
  refine ⟨measurable_pi_lambda _ fun n => h.measurable.comp (measurable_pi_apply n), ?_⟩
  change (Measure.infinitePi fun _ : ℕ => ν.prod volume).map
    (fun (ω : ℕ → G × I) n => (g * (ω n).1, (ω n).2)) = _
  rw [Measure.infinitePi_map_pi _ (f := fun _ : ℕ => fun q : G × I => (g * q.1, q.2))
    fun _ => h.measurable, h.map_eq]
  rfl

/-- The translation of functions. -/
def translateUnitary (g : G) :
    unitary (Lp H 2 (sequenceMeasure ν) →L[ℂ] Lp H 2 (sequenceMeasure ν)) :=
  compUnitary (measurePreserving_translateSequence ν g⁻¹) (measurePreserving_translateSequence ν g)
    (translateSequence_inv g)

omit [SecondCountableTopology H] in
/-- The values of translated functions. -/
theorem coeFn_translateUnitary (g : G) (ξ : Lp H 2 (sequenceMeasure ν)) :
    (translateUnitary (H := H) ν g).1 ξ
      =ᵐ[sequenceMeasure ν] fun ω => ξ (translateSequence g⁻¹ ω) :=
  coeFn_compUnitary _ _ _ ξ

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [IsProbabilityMeasure ν]
  [ν.IsMulLeftInvariant] in
/-- The multiplication by one operator. -/
theorem coeFn_multiplier_const (u : unitary (H →L[ℂ] H)) (ξ : Lp H 2 (sequenceMeasure ν)) :
    (multiplier (isMeasurableFamily_const u) :
      unitary (Lp H 2 (sequenceMeasure ν) →L[ℂ] Lp H 2 (sequenceMeasure ν))).1 ξ
      =ᵐ[sequenceMeasure ν] fun ω => (u : H →L[ℂ] H) (ξ ω) :=
  coeFn_multiplier _ ξ

variable [CompactSpace G] [T2Space G] [SecondCountableTopology G]

variable (H) in
/-- **The change of fibre to functions of sequences.** -/
def sequenceChange : FibreChange G H (Lp H 2 (sequenceMeasure ν)) where
  inner :=
    { toFun := fun u => multiplier (isMeasurableFamily_const u)
      map_one' := Subtype.ext (ContinuousLinearMap.ext fun ξ => Lp.ext (by
        filter_upwards [coeFn_multiplier_const ν (1 : unitary (H →L[ℂ] H)) ξ] with ω h
        simpa using h))
      map_mul' := fun u v => Subtype.ext (ContinuousLinearMap.ext fun ξ => Lp.ext (by
        rw [Submonoid.coe_mul, mul_apply_eq_comp]
        filter_upwards [coeFn_multiplier_const ν (u * v) ξ,
          coeFn_multiplier_const ν u ((multiplier (isMeasurableFamily_const v) :
            unitary (Lp H 2 (sequenceMeasure ν) →L[ℂ] Lp H 2 (sequenceMeasure ν))).1 ξ),
          coeFn_multiplier_const ν v ξ] with ω h₁ h₂ h₃
        rw [h₁, h₂, h₃, Submonoid.coe_mul, mul_apply_eq_comp])) }
  outer :=
    { toFun := translateUnitary ν
      map_one' := Subtype.ext (ContinuousLinearMap.ext fun ξ => Lp.ext (by
        filter_upwards [coeFn_translateUnitary ν (1 : G) ξ] with ω h
        rw [h, OneMemClass.coe_one, one_apply_eq_self]
        congr 1
        funext n
        simp [translateSequence]))
      map_mul' := fun g h => Subtype.ext (ContinuousLinearMap.ext fun ξ => Lp.ext (by
        rw [Submonoid.coe_mul, mul_apply_eq_comp]
        filter_upwards [coeFn_translateUnitary ν (g * h) ξ, coeFn_translateUnitary ν g
            ((translateUnitary (H := H) ν h).1 ξ),
          (measurePreserving_translateSequence ν g⁻¹).quasiMeasurePreserving.ae
            (coeFn_translateUnitary ν h ξ)] with ω h₁ h₂ h₃
        rw [h₁, h₂, h₃, translateSequence_translateSequence, mul_inv_rev])) }
  map_phase θ := Subtype.ext (ContinuousLinearMap.ext fun ξ => Lp.ext (by
    filter_upwards [coeFn_multiplier_const ν (phase θ : unitary (H →L[ℂ] H)) ξ,
      Lp.coeFn_smul (AddCircle.toCircle θ : ℂ) ξ] with ω h h'
    refine h.trans ?_
    simp [coe_phase, h']))
  map_strong {Y} _ {u} {s} hu := by
    refine isStrongOn_of_dense (S := range fun q : {A : Set (ℕ → G × I) // MeasurableSet A} × H =>
      indicatorConstLp 2 q.1.2 (measure_ne_top (sequenceMeasure ν) _) q.2) ?_
      (forall_mem_range.2 fun q => ?_)
    · refine eq_top_iff.2 fun ξ _ => ?_
      refine Lp.induction ENNReal.ofNat_ne_top
        (motive := fun ξ : Lp H 2 (sequenceMeasure ν) => ξ ∈ (Submodule.span ℂ (range fun q :
          {A : Set (ℕ → G × I) // MeasurableSet A} × H => indicatorConstLp 2 q.1.2
            (measure_ne_top (sequenceMeasure ν) _) q.2)).topologicalClosure)
        (fun c A hA hμ => ?_) (fun f g hf hg _ hf' hg' => add_mem hf' hg')
        (Submodule.isClosed_topologicalClosure _) ξ
      rw [Lp.simpleFunc.coe_indicatorConst]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(⟨A, hA⟩, c), rfl⟩)
    · obtain ⟨⟨A, hA⟩, v⟩ := q
      let L : H →L[ℂ] Lp H 2 (sequenceMeasure ν) := LinearMap.mkContinuous
        { toFun := fun v => indicatorConstLp 2 hA (measure_ne_top (sequenceMeasure ν) A) v
          map_add' := fun v w => (indicatorConstLp_add).symm
          map_smul' := fun c v => by
            refine Lp.ext ?_
            filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hA)
                (hμs := measure_ne_top (sequenceMeasure ν) A) (c := c • v),
              Lp.coeFn_smul c (indicatorConstLp 2 hA (measure_ne_top (sequenceMeasure ν) A) v),
              indicatorConstLp_coeFn (p := 2) (hs := hA)
                (hμs := measure_ne_top (sequenceMeasure ν) A) (c := v)] with ω h₁ h₂ h₃
            rw [h₁, RingHom.id_apply, h₂, Pi.smul_apply, h₃, indicator_smul_apply] }
        ((sequenceMeasure ν).real A ^ (1 / (2 : ℝ))) fun v => by
          change ‖indicatorConstLp 2 hA (measure_ne_top (sequenceMeasure ν) A) v‖ ≤ _
          rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
          norm_num [mul_comm]
      refine (L.continuous.comp_continuousOn (hu v)).congr fun y _ => Lp.ext ?_
      filter_upwards [coeFn_multiplier_const ν (u y)
          (indicatorConstLp 2 hA (measure_ne_top (sequenceMeasure ν) A) v),
        indicatorConstLp_coeFn (p := 2) (hs := hA)
          (hμs := measure_ne_top (sequenceMeasure ν) A) (c := v),
        indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := measure_ne_top (sequenceMeasure ν) A)
          (c := (u y : H →L[ℂ] H) v)] with ω h₁ h₂ h₃
      refine h₁.trans ?_
      rw [h₂]
      refine Eq.trans ?_ h₃.symm
      by_cases hω : ω ∈ A <;> simp [hω]
  strong_outer := isStrongOn_compUnitary (f := fun g => translateSequence g⁻¹)
    (f' := translateSequence)
    (continuous_pi fun n => ((continuous_fst.inv).mul
      (continuous_fst.comp ((continuous_apply n).comp continuous_snd))).prodMk
      (continuous_snd.comp ((continuous_apply n).comp continuous_snd)))
    (fun g => measurePreserving_translateSequence ν g⁻¹)
    (fun g => measurePreserving_translateSequence ν g) (fun g => translateSequence_inv g) _
  commute u g := Subtype.ext (ContinuousLinearMap.ext fun ξ => Lp.ext (by
    change ((multiplier (isMeasurableFamily_const u) * translateUnitary ν g :
      unitary (Lp H 2 (sequenceMeasure ν) →L[ℂ] Lp H 2 (sequenceMeasure ν))).1 ξ :
        (ℕ → G × I) → H) =ᵐ[sequenceMeasure ν]
      ((translateUnitary ν g * multiplier (isMeasurableFamily_const u) :
        unitary (Lp H 2 (sequenceMeasure ν) →L[ℂ] Lp H 2 (sequenceMeasure ν))).1 ξ :
          (ℕ → G × I) → H)
    rw [Submonoid.coe_mul, Submonoid.coe_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    filter_upwards [coeFn_multiplier_const ν u ((translateUnitary (H := H) ν g).1 ξ), coeFn_translateUnitary ν g ξ,
      coeFn_translateUnitary ν g ((multiplier (isMeasurableFamily_const u) :
        unitary (Lp H 2 (sequenceMeasure ν) →L[ℂ] Lp H 2 (sequenceMeasure ν))).1 ξ),
      (measurePreserving_translateSequence ν g⁻¹).quasiMeasurePreserving.ae
        (coeFn_multiplier_const ν u ξ)] with ω h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄]))

/-- **Multiplications that a translation relates.** -/
theorem multiplier_eq_of_translate {V V' : (ℕ → G × I) → unitary (H →L[ℂ] H)}
    (hV : IsMeasurableFamily V) (hV' : IsMeasurableFamily V') (g : G)
    {m m' : unitary (H →L[ℂ] H)} (h : ∀ ω, V' (translateSequence g ω) = m * V ω * m') :
    (multiplier hV' : unitary (Lp H 2 (sequenceMeasure ν) →L[ℂ] Lp H 2 (sequenceMeasure ν))) *
        (sequenceChange H ν).outer g =
      (sequenceChange H ν).outer g * ((sequenceChange H ν).inner m * multiplier hV *
        (sequenceChange H ν).inner m') := by
  refine Subtype.ext (ContinuousLinearMap.ext fun ξ => Lp.ext ?_)
  simp only [Submonoid.coe_mul, mul_apply_eq_comp]
  set η := ((sequenceChange H ν).inner m').1 ξ
  set ζ := (multiplier hV : unitary (Lp H 2 (sequenceMeasure ν) →L[ℂ]
    Lp H 2 (sequenceMeasure ν))).1 η
  have hq := (measurePreserving_translateSequence ν g⁻¹).quasiMeasurePreserving
  filter_upwards [coeFn_multiplier (μ := sequenceMeasure ν) hV'
      (((sequenceChange H ν).outer g).1 ξ), coeFn_translateUnitary ν g ξ,
    coeFn_translateUnitary ν g (((sequenceChange H ν).inner m).1 ζ),
    hq.ae (coeFn_multiplier_const ν m ζ), hq.ae (coeFn_multiplier (μ := sequenceMeasure ν) hV η),
    hq.ae (coeFn_multiplier_const ν m' ξ)] with ω h₁ h₂ h₃ h₄ h₅ h₆
  refine h₁.trans (Eq.trans ?_ h₃.symm)
  refine Eq.trans ?_ h₄.symm
  rw [h₅]
  refine (congrArg (fun z => (V' ω : H →L[ℂ] H) z) h₂).trans ?_
  refine Eq.trans ?_ (congrArg (fun z => (m : H →L[ℂ] H)
    ((V (translateSequence g⁻¹ ω) : H →L[ℂ] H) z)) h₆).symm
  have e := h (translateSequence g⁻¹ ω)
  rw [translateSequence_inv] at e
  rw [e]
  simp [mul_apply_eq_comp]

/-- **The tensor product of functions of sequences**: both actions are diagonal. -/
theorem exists_sequenceTensor {T : H →ₗ[ℂ] H →ₗ[ℂ] H}
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (range fun q : H × H => T q.1 q.2)).topologicalClosure = ⊤) :
    ∃ T' : Lp H 2 (sequenceMeasure ν) →ₗ[ℂ]
        Lp H 2 (sequenceMeasure ν) →ₗ[ℂ] Lp H 2 (sequenceMeasure ν),
      (∀ v v' w w', inner ℂ (T' v w) (T' v' w') = inner ℂ v v' * inner ℂ w w') ∧
      (Submodule.span ℂ (range fun q : Lp H 2 (sequenceMeasure ν) ×
          Lp H 2 (sequenceMeasure ν) => T' q.1 q.2)).topologicalClosure = ⊤ ∧
      (∀ g v w, ((sequenceChange H ν).outer g).1 (T' v w) =
        T' (((sequenceChange H ν).outer g).1 v) (((sequenceChange H ν).outer g).1 w)) ∧
      ∀ u u' m : unitary (H →L[ℂ] H), (∀ x y, (m : H →L[ℂ] H) (T x y) =
          T ((u : H →L[ℂ] H) x) ((u' : H →L[ℂ] H) y)) →
        ∀ v w, ((sequenceChange H ν).inner m).1 (T' v w) =
          T' (((sequenceChange H ν).inner u).1 v) (((sequenceChange H ν).inner u').1 w) := by
  obtain ⟨T', hT', hd', hval⟩ := exists_tensor_Lp (ν.prod (volume : Measure I)) hT hd
  have hU := measurePreserving_unzipEquiv (ν.prod (volume : Measure I))
  have h₁ : MeasurePreserving (fun ω => (unzipEquiv (G × I) ω).1) (sequenceMeasure ν)
      (sequenceMeasure ν) := measurePreserving_fst.comp hU
  have h₂ : MeasurePreserving (fun ω => (unzipEquiv (G × I) ω).2) (sequenceMeasure ν)
      (sequenceMeasure ν) := measurePreserving_snd.comp hU
  refine ⟨T', hT', hd', fun g v w => Lp.ext ?_, fun u u' m hm v w => Lp.ext ?_⟩
  · have hq := (measurePreserving_translateSequence ν g⁻¹).quasiMeasurePreserving
    filter_upwards [coeFn_translateUnitary ν g (T' v w), hq.ae (hval v w),
      hval (((sequenceChange H ν).outer g).1 v) (((sequenceChange H ν).outer g).1 w),
      h₁.quasiMeasurePreserving.ae (coeFn_translateUnitary ν g v),
      h₂.quasiMeasurePreserving.ae (coeFn_translateUnitary ν g w)] with ω e₁ e₂ e₃ e₄ e₅
    refine e₁.trans (e₂.trans (Eq.trans ?_ e₃.symm))
    exact (congrArg₂ (fun a b => T a b) e₄ e₅).symm
  · filter_upwards [coeFn_multiplier_const ν m (T' v w), hval v w,
      hval (((sequenceChange H ν).inner u).1 v) (((sequenceChange H ν).inner u').1 w),
      h₁.quasiMeasurePreserving.ae (coeFn_multiplier_const ν u v),
      h₂.quasiMeasurePreserving.ae (coeFn_multiplier_const ν u' w)] with ω e₁ e₂ e₃ e₄ e₅
    refine e₁.trans ((congrArg (fun z => (m : H →L[ℂ] H) z) e₂).trans (Eq.trans ?_ e₃.symm))
    exact (hm _ _).trans (congrArg₂ (fun a b => T a b) e₄ e₅).symm

end KTheory
