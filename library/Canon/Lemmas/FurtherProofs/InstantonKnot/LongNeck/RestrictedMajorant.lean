/-
Perturbations whose averages are taken over parts of a manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationRefl
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CarriedPerturbation

/-!
# Restricted majorants

The estimates of a perturbation at a point contain averages of the variation of the connection.  If
near this point the perturbation only depends on the connection on a part of the manifold, then the
averages may be taken over this part alone.

## Main definitions

* `FurtherProofs.PropertyP.Majorant.restrict`: averages over the parts of a manifold.
* `FurtherProofs.InstantonKnot.Perturbation.IsCutAt P V φ x`: near `x` the perturbation only
  depends on the connection on `V`.
* `FurtherProofs.InstantonKnot.Perturbation.restrict`: the same perturbation, with averages over
  such parts.

## Main result

* `FurtherProofs.InstantonKnot.Perturbation.deriv_eq_of_forall`: lines of connections along which
  the values of a perturbation agree.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace Majorant)

noncomputable section

namespace FurtherProofs

/-- The majorant with averages over the parts `V (c x)`. -/
def PropertyP.Majorant.restrict {M : Type*} [MeasurableSpace M] {μ : Measure M} (J : Majorant μ)
    {ι : Type*} [Countable ι] {c : M → ι} (hc : ∀ i, MeasurableSet (c ⁻¹' {i})) {V : ι → Set M}
    (hV : ∀ i, MeasurableSet (V i)) : Majorant μ where
  toFun f x := J.toFun ((V (c x)).indicator f) x
  bound := J.bound
  mono h x := J.mono (fun _ => indicator_le_indicator (h _)) x
  add_le {f h} hf hh x := by
    have h1 := J.add_le (hf.indicator (hV (c x))) (hh.indicator (hV (c x))) x
    rwa [← indicator_add'] at h1
  smul a f hf := funext fun x => by
    have h1 : ((V (c x)).indicator fun y => a * f y) = fun y => a * (V (c x)).indicator f y :=
      funext fun y => indicator_const_mul _ _ _ y
    rw [h1]
    exact congrFun (J.smul a (hf.indicator (hV _))) x
  measurable {f} hf := by
    let : MeasurableSpace ι := ⊤
    have h1 : Measurable fun p : ι × M => J.toFun ((V p.1).indicator f) p.2 :=
      measurable_from_prod_countable_right fun i => J.measurable (hf.indicator (hV i))
    exact h1.comp ((measurable_to_countable' hc).prodMk measurable_id)
  eLpNorm_le {f p} hf hp := (eLpNorm_mono_enorm fun x => J.mono (indicator_le_self _ f) x).trans
    (J.eLpNorm_le hf hp)

namespace InstantonKnot.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F}
  {A a B b : M → FormSpace} {U V : Set M} {φ : M → ℝ} {x : M}

/-- Near the point `x` the perturbation only depends on the connection on `V`.  The function `φ`
cuts off the rest. -/
structure IsCutAt (P : Perturbation F) (V : Set M) (φ : M → ℝ) (x : M) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ φ
  eventually_eq_one : φ =ᶠ[𝓝 x] 1
  exists_isOpen : ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ A, F.IsConnection A → ∀ y ∈ U,
    P.toFun (fun z => φ z • A z) y = P.toFun A y
  majorant_le {f g : M → ℝ≥0∞} : (∀ y, φ =ᶠ[𝓝 y] 1 → f y = g y) → (∀ y, φ =ᶠ[𝓝 y] 0 → f y = 0) →
    P.majorant.toFun f x ≤ P.majorant.toFun (V.indicator g) x

section Smul

omit [MeasurableSpace M] [BorelSpace M]

variable {W : Type*} [AddCommGroup W] [Module ℝ W] (f : M → W)

private theorem smul_eventuallyEq (h : φ =ᶠ[𝓝 x] 1) : (fun z => φ z • f z) =ᶠ[𝓝 x] f := by
  filter_upwards [h] with z hz
  rw [hz, Pi.one_apply, one_smul]

private theorem notMem_tsupport_smul (h : φ =ᶠ[𝓝 x] 0) : x ∉ tsupport fun z => φ z • f z := by
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [h] with z hz
  rw [hz, Pi.zero_apply, zero_smul, Pi.zero_apply]

end Smul

variable [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

/-- **Lines of connections along which the values of two perturbations agree** on an open set.  The
second perturbation belongs to a manifold of which this set is a part. -/
theorem deriv_eq_of_forall {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
    [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [T2Space L] [SigmaCompactSpace L]
    [BoundarylessManifold I₁ L] {T₁ : MetricFrame I₁ L 4} {F₁ : QuaternionBundle T₁}
    {P₁ : Perturbation F₁} {j : OpenPartialHomeomorph M L}
    (hj : F.toMetricBundle.IsIdentification F₁.toMetricBundle j) (hU : IsOpen U)
    (hUj : U ⊆ j.source) {A₁ a₁ : L → FormSpace} (hA₁ : F₁.IsConnection A₁)
    (ha₁ : F₁.IsConnection a₁) (hA : F.IsConnection A) (ha : F.IsConnection a)
    (h : ∀ t : ℝ, ∀ x ∈ U, P₁.toFun (A₁ + t • a₁) (j x) = P.toFun (A + t • a) x) (hx : x ∈ U) :
    P₁.deriv A₁ a₁ (j x) = P.deriv A a x := by
  by_contra hne
  have h1 : F.values.IsSmoothAt (fun y => P₁.deriv A₁ a₁ (j y) + (-1 : ℝ) • P.deriv A a y) x :=
    ((hj.values.isSmoothAt_comp_iff (hUj hx)).2 ((P₁.isSmooth_deriv hA₁ ha₁).isSmoothAt _)).add
      (((P.isSmooth_deriv hA ha).const_smul (-1)).isSmoothAt x)
  have h2 (y : M) : P₁.deriv A₁ a₁ (j y) + (-1 : ℝ) • P.deriv A a y = 0 ↔
      P₁.deriv A₁ a₁ (j y) = P.deriv A a y := by
    rw [neg_one_smul, add_neg_eq_zero]
  have h3 := h1.continuousAt_norm.eventually_ne (norm_ne_zero_iff.2 (mt (h2 x).1 hne))
  obtain ⟨y, hy, hy0, hyU⟩ := (Measure.dense_of_ae ((hj.toIsIdentification.ae_comp
    (P₁.ae_majorant_ne_top_of_isConnection ha₁)).and
      (P.ae_majorant_ne_top_of_isConnection ha))).inter_nhds_nonempty
        (inter_mem h3 (hU.mem_nhds hx))
  refine hy0 (norm_eq_zero.2 ((h2 y).2 ?_))
  exact (hasDerivAt_toFun hA₁ ha₁ _ (hy.1 (hUj hyU))).unique ((hasDerivAt_toFun hA ha y
    hy.2).congr_of_eventuallyEq (.of_forall fun t => h t y hyU))

namespace IsCutAt

variable (h : P.IsCutAt V φ x)
include h

omit [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem toFun_eventuallyEq (hA : F.IsConnection A) :
    P.toFun (fun z => φ z • A z) =ᶠ[𝓝 x] P.toFun A := by
  obtain ⟨U, hU, hx, h1⟩ := h.exists_isOpen
  filter_upwards [hU.mem_nhds hx] with y hy using h1 A hA y hy

theorem deriv_eventuallyEq (hA : F.IsConnection A) (ha : F.IsConnection a) :
    P.deriv (fun z => φ z • A z) (fun z => φ z • a z) =ᶠ[𝓝 x] P.deriv A a := by
  obtain ⟨U, hU, hx, h1⟩ := h.exists_isOpen
  filter_upwards [hU.mem_nhds hx] with y hy
  refine deriv_eq_of_forall F.isIdentification_refl hU (subset_univ U)
    (hA.smul h.contMDiff) (ha.smul h.contMDiff) hA ha (fun t z hz => ?_) hy
  rw [← h1 _ (hA.add (ha.const_smul t)) z hz]
  refine congrFun (congrArg P.toFun (funext fun w => ?_)) z
  show φ w • A w + t • φ w • a w = φ w • (A w + t • a w)
  rw [smul_add, smul_comm t]

omit [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
/-- The averages of the sizes of a form which is cut off. -/
theorem majorant_orderSize_le (m : ℕ) :
    P.majorant.toFun (F.forms.orderSize m fun z => φ z • a z) x ≤
      P.majorant.toFun (V.indicator (F.forms.orderSize m a)) x :=
  h.majorant_le
    (fun _ hy => MetricBundle.orderSize_congr_of_eventuallyEq m (smul_eventuallyEq a hy))
    fun _ hy => MetricBundle.orderSize_eq_zero_of_notMem_tsupport m (notMem_tsupport_smul a hy)

end IsCutAt

/-- **The same perturbation** with averages over the parts `V (c x)`. -/
def restrict (P : Perturbation F) {ι : Type*} [Countable ι] {c : M → ι}
    (hc : ∀ i, MeasurableSet (c ⁻¹' {i})) {V : ι → Set M} (hV : ∀ i, MeasurableSet (V i))
    (h : ∀ x, ∃ φ, P.IsCutAt (V (c x)) φ x) : Perturbation F :=
  have hadd (φ : M → ℝ) (A a : M → FormSpace) :
      ((fun z => φ z • A z) + fun z => φ z • a z) = fun z => φ z • (A + a) z :=
    funext fun z => (smul_add (φ z) (A z) (a z)).symm
  have hG {f g : M → FormSpace} {x : M} (h : f =ᶠ[𝓝 x] g) :
      F.values.gradient f x = F.values.gradient g x :=
    PiLp.ext fun i => MetricBundle.deriv_congr_of_eventuallyEq h i
  { P with
    majorant := P.majorant.restrict hc hV
    enorm_mul_sub_le := fun {A B f} x hA hB hf => by
      obtain ⟨φ, hφ⟩ := h x
      have h1 := P.enorm_mul_sub_le x hA hB (hf.smul hφ.contMDiff)
      rw [hφ.eventually_eq_one.eq_of_nhds, Pi.one_apply, one_smul] at h1
      refine h1.trans (hφ.majorant_le (fun y hy => ?_) fun y hy => ?_)
      · have h2 := smul_eventuallyEq f hy
        simp only [MetricBundle.deriv_congr_of_eventuallyEq h2, h2.eq_of_nhds]
      · have h2 := notMem_tsupport_smul f hy
        rw [enorm_eq_zero]
        ext i : 1
        simp [MetricBundle.deriv_eq_zero_of_notMem_tsupport _ h2,
          image_eq_zero_of_notMem_tsupport h2]
    enorm_gradient_le := fun {A} x hA => by
      obtain ⟨φ, hφ⟩ := h x
      rw [← hG (hφ.toFun_eventuallyEq hA)]
      exact (P.enorm_gradient_le x (hA.smul hφ.contMDiff)).trans
        (add_le_add le_rfl (hφ.majorant_orderSize_le 1))
    enorm_deriv_le := fun {A a} x hA ha => by
      obtain ⟨φ, hφ⟩ := h x
      rw [← (hφ.deriv_eventuallyEq hA ha).eq_of_nhds]
      exact (P.enorm_deriv_le x (hA.smul hφ.contMDiff) (ha.smul hφ.contMDiff)).trans
        (hφ.majorant_orderSize_le 0)
    enorm_sub_le := fun {A a} x hA ha => by
      obtain ⟨φ, hφ⟩ := h x
      have h1 := P.enorm_sub_le x (hA.smul hφ.contMDiff) (ha.smul hφ.contMDiff)
      rw [hadd, (hφ.toFun_eventuallyEq (hA.add ha)).eq_of_nhds,
        (hφ.toFun_eventuallyEq hA).eq_of_nhds, (hφ.deriv_eventuallyEq hA ha).eq_of_nhds] at h1
      exact h1.trans (pow_le_pow_left' (hφ.majorant_orderSize_le 0) 2)
    enorm_deriv_sub_le := fun {A a b} x hA ha hb => by
      obtain ⟨φ, hφ⟩ := h x
      have h1 := P.enorm_deriv_sub_le x (hA.smul hφ.contMDiff) (ha.smul hφ.contMDiff)
        (hb.smul hφ.contMDiff)
      rw [hadd, (hφ.deriv_eventuallyEq (hA.add hb) ha).eq_of_nhds,
        (hφ.deriv_eventuallyEq hA ha).eq_of_nhds] at h1
      exact h1.trans (mul_le_mul' (hφ.majorant_orderSize_le 0) (hφ.majorant_orderSize_le 0))
    enorm_gradient_deriv_le := fun {A a} x hA ha => by
      obtain ⟨φ, hφ⟩ := h x
      rw [← hG (hφ.deriv_eventuallyEq hA ha)]
      exact (P.enorm_gradient_deriv_le x (hA.smul hφ.contMDiff) (ha.smul hφ.contMDiff)).trans
        (add_le_add (hφ.majorant_orderSize_le 1)
          (mul_le_mul' (hφ.majorant_orderSize_le 1) (hφ.majorant_orderSize_le 0)))
    enorm_secondDifference_le := fun {A a b c} x hA ha hb hc => by
      obtain ⟨φ, hφ⟩ := h x
      have h1 := P.enorm_secondDifference_le x (hA.smul hφ.contMDiff) (ha.smul hφ.contMDiff)
        (hb.smul hφ.contMDiff) (hc.smul hφ.contMDiff)
      rw [hadd, hadd, hadd, (hφ.deriv_eventuallyEq ((hA.add hb).add hc) ha).eq_of_nhds,
        (hφ.deriv_eventuallyEq (hA.add hb) ha).eq_of_nhds,
        (hφ.deriv_eventuallyEq (hA.add hc) ha).eq_of_nhds,
        (hφ.deriv_eventuallyEq hA ha).eq_of_nhds] at h1
      exact h1.trans (mul_le_mul' (mul_le_mul' (hφ.majorant_orderSize_le 0)
        (hφ.majorant_orderSize_le 0)) (hφ.majorant_orderSize_le 0))
    exists_isCompact := fun hK => by
      obtain ⟨L, hL, h1⟩ := P.exists_isCompact hK
      refine ⟨L, hL, fun f g hfg x hx => h1 _ _ (fun y hy => ?_) hx⟩
      simp only [indicator, hfg hy]
    eLpNorm_six_le := fun ha => (eLpNorm_mono_enorm fun x =>
      P.majorant.mono (indicator_le_self _ _) x).trans (P.eLpNorm_six_le ha)
    orderSize_le := fun m => by
      obtain ⟨C, hC⟩ := P.orderSize_le m
      refine ⟨C, fun A x R hA hR hi => ?_⟩
      obtain ⟨φ, hφ⟩ := h x
      rw [← MetricBundle.orderSize_congr_of_eventuallyEq m (hφ.toFun_eventuallyEq hA)]
      exact hC _ x R (hA.smul hφ.contMDiff) hR fun i h1 h2 =>
        (hφ.majorant_orderSize_le i).trans (hi i h1 h2)
    orderSize_deriv_le := fun m => by
      obtain ⟨C, hC⟩ := P.orderSize_deriv_le m
      refine ⟨C, fun A a x R B hA ha hR hi hi' => ?_⟩
      obtain ⟨φ, hφ⟩ := h x
      rw [← MetricBundle.orderSize_congr_of_eventuallyEq m (hφ.deriv_eventuallyEq hA ha)]
      exact hC _ _ x R B (hA.smul hφ.contMDiff) (ha.smul hφ.contMDiff) hR
        (fun i h1 h2 => (hφ.majorant_orderSize_le i).trans (hi i h1 h2))
        fun i h1 => (hφ.majorant_orderSize_le i).trans (hi' i h1) }

end InstantonKnot.Perturbation

end FurtherProofs
