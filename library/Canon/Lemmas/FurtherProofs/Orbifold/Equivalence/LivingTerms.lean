/-
Perturbations which live on a set, carried along equivalences of bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.TameTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Spaces
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.LivesOn
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CarriedPerturbation

/-!
# Perturbations which live on a set, along equivalences over orbifolds

Let two four-orbifolds with bundles of quaternion algebras be equivalent, by a homeomorphism which
is an isometry off a compact set.  If the values of a perturbation do not see this compact set, then
the perturbation is carried to the other orbifold, though its majorant may see everything.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.defect_eq`: the defect of a section.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.exists_perturbation_of_livesOn`: **the
  perturbation which is carried to the other orbifold**.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace Majorant)
open FurtherProofs.InstantonKnot (formMap formMap_apply_eq formMap_formMap)

noncomputable section

namespace FurtherProofs.Orbifold

/-- The averages on another space with comparable volumes. -/
private def Majorant.comap {M N : Type*} [MeasurableSpace M] [MeasurableSpace N] {μ : Measure M}
    {ν : Measure N} (J : Majorant μ) (e : N ≃ᵐ M) {c c' : ℝ≥0} (hc : 1 ≤ c) (hc' : 1 ≤ c')
    (h : ν.map e ≤ (c : ℝ≥0∞) • μ) (h' : μ.map e.symm ≤ (c' : ℝ≥0∞) • ν) : Majorant ν where
  toFun f := J.toFun (f ∘ e.symm) ∘ e
  bound := c * (J.bound * c')
  mono hf _ := J.mono (fun _ => hf _) _
  add_le hf hg _ := J.add_le (hf.comp e.symm.measurable) (hg.comp e.symm.measurable) _
  smul c f hf := congrArg (· ∘ e) (J.smul c (hf.comp e.symm.measurable))
  measurable hf := (J.measurable (hf.comp e.symm.measurable)).comp e.measurable
  eLpNorm_le {f p} hf hp := by
    have hf' := hf.comp e.symm.measurable
    rw [← eLpNorm_map_measure (J.measurable hf').aestronglyMeasurable e.measurable.aemeasurable,
      ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc, mul_assoc]
    refine (PropertyP.eLpNorm_le_mul_of_le_smul h hc hp _).trans (mul_le_mul' le_rfl
      ((J.eLpNorm_le hf' hp).trans (mul_le_mul' le_rfl ?_)))
    rw [← eLpNorm_map_measure hf.aestronglyMeasurable e.symm.measurable.aemeasurable]
    exact PropertyP.eLpNorm_le_mul_of_le_smul h' hc' hp _

namespace QuaternionBundle

/-- **The defect of a section** under maps of bundles. -/
theorem IsBundleMap.defect_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
    [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
    {T' : MetricFrame I' X' n} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
    {j : OpenPartialHomeomorph X' X} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {B : X' → Matrix (Fin n) (Fin n) ℝ} {b : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (h : F'.IsBundleMap F j U B b) {A A' : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {f : X → ℍ[ℝ]} {x : X'}
    (hx : x ∈ j.source) (hf : F.IsDiffAt f (j x)) :
    F'.defect (fun y => formMap (B y) (U y).symm (A (j y)) + b y)
      (fun y => formMap (B y) (U y).symm (A' (j y)) + b y) (fun y => (U y).symm (f (j y))) x =
        formMap (B x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (F.defect A A' f (j x)) := by
  have h1 (p q : ℍ[ℝ]) : (U x).symm (p * q) = (U x).symm p * (U x).symm q :=
    (U x).injective (by simp [h.map_mul])
  refine PiLp.ext fun i => ?_
  have h2 : ∑ l, B x i l • F.defect A A' f (j x) l = ∑ l, B x i l • F.deriv l f (j x) +
      (∑ l, B x i l • A (j x) l) * f (j x) - f (j x) * ∑ l, B x i l • A' (j x) l := by
    simp only [defect_apply, smul_sub, smul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  rw [defect_apply, h.deriv_comp i hx hf, PiLp.add_apply, PiLp.add_apply, formMap_apply_eq,
    formMap_apply_eq, formMap_apply_eq, h2, map_sub, map_add, h1, h1, Ring.lie_def]
  noncomm_ring

end QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {C : Set M} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {N : Type*}
  [TopologicalSpace N] [T2Space N] [OrbifoldSpace I' N] {T' : MetricFrame I' N 4}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N}

namespace QuaternionBundle.IsEquivalence

open OrbifoldSpace

variable (h : F'.IsEquivalence F j U K) {A : N → FormSpace}
include h

/-- One-forms on the first orbifold as one-forms on the second one. -/
private theorem isConnection_symm (hA : F'.IsConnection A) : F.IsConnection (h.carry.symm A) :=
  h.isConnection_carry.1 (by rwa [Equiv.apply_symm_apply])

omit [I.Boundaryless] in
/-- Off `K` one-forms do not change. -/
private theorem carry_symm_eq {y : M} (hy : j.symm y ∉ K) : h.carry.symm A y = A (j.symm y) := by
  have h1 := h.carry_eq (A := h.carry.symm A) hy
  rw [Equiv.apply_symm_apply, h.apply_symm_apply] at h1
  exact h1.symm

variable (hC : IsClosed C) (hK : ∀ x ∈ K, j x ∉ C)
include hC hK

/-- **Values which vanish off `C`** and are carried to the other orbifold. -/
private theorem values_comp {g : M → FormSpace} (hg : F.values.IsSmooth g)
    (h0 : ∀ y ∉ C, g y = 0) : F'.values.IsSmooth (g ∘ j) ∧
      (∀ m x, F'.values.orderSize m (g ∘ j) x = F.values.orderSize m g (j x)) ∧
        ∀ x, ‖F'.values.gradient (g ∘ j) x‖ₑ = ‖F.values.gradient g (j x)‖ₑ := by
  have h1 {x : N} (hx : j x ∉ C) : g ∘ j =ᶠ[𝓝 x] 0 := by
    filter_upwards [h.continuous.continuousAt (hC.isOpen_compl.mem_nhds hx)] with z hz using h0 _ hz
  have h2 {x : N} (hx : j x ∈ C) : x ∈ (j.restr Kᶜ).source :=
    ⟨h.mem_source x, h.isCompact.isClosed.isOpen_compl.interior_eq.symm ▸ fun hx' => hK x hx' hx⟩
  have h3 (m : ℕ) (x : N) : F'.values.orderSize m (g ∘ j) x = F.values.orderSize m g (j x) := by
    by_cases hx : j x ∈ C
    · exact h.isIdentification.values.orderSize_comp m (h2 hx) (hg.isSmoothAt _)
    · have h4 : g =ᶠ[𝓝 (j x)] 0 := by
        filter_upwards [hC.isOpen_compl.mem_nhds hx] with z hz using h0 z hz
      rw [MetricBundle.orderSize_eq_zero_of_notMem_tsupport m
        (notMem_tsupport_iff_eventuallyEq.2 (h1 hx)),
        MetricBundle.orderSize_eq_zero_of_notMem_tsupport m (notMem_tsupport_iff_eventuallyEq.2 h4)]
  refine ⟨MetricBundle.isSmooth_iff.2 fun x => ?_, h3, fun x =>
    (ENNReal.add_right_inj (enorm_ne_top (x := g (j x)))).1 (h3 1 x)⟩
  by_cases hx : j x ∈ C
  · exact (h.isIdentification.values.isSmoothAt_comp_iff (h2 hx)).2 (hg.isSmoothAt _)
  · exact (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq (h1 hx)

variable [T2Space M]

/-- **One-forms which are cut off.**  They are the given ones on `C`, and all derivatives are
bounded by the given ones. -/
private theorem exists_cut : ∃ t : (N → FormSpace) →ₗ[ℝ] M → FormSpace,
    (∀ A, F'.IsConnection A → F.IsConnection (t A)) ∧ (∀ A, ∀ y ∈ C, t A y = A (j.symm y)) ∧
      ∀ m, ∃ c : ℝ≥0, ∀ A, F'.IsConnection A → ∀ y,
        F.forms.orderSize m (t A) y ≤ c * F'.forms.orderSize m A (j.symm y) := by
  have : LocallyCompactSpace M := locallyCompactSpace_quotient I M
  have hKj : IsCompact (j '' K) := h.isCompact.image h.continuous
  have hKo := hKj.isClosed.isOpen_compl
  obtain ⟨L, hL, hKL, hLC⟩ := exists_compact_between hKj hC.isOpen_compl
    (image_subset_iff.2 fun x hx => hK x hx)
  obtain ⟨θ, hθ, h1, h0, -⟩ := exists_isSmoothFunction_one_nhds I hKj.isClosed hKL
  have hθ' : IsSmoothFunction I (-θ) := hθ.neg
  have h2 (A : N → FormSpace) {y : M} (hy : y ∉ j '' K) : h.carry.symm A y = A (j.symm y) :=
    h.carry_symm_eq fun hy' => hy ⟨_, hy', h.apply_symm_apply y⟩
  let t : (N → FormSpace) →ₗ[ℝ] M → FormSpace :=
    { toFun := fun A y => (1 - θ y) • A (j.symm y)
      map_add' := fun A B => funext fun y => smul_add _ _ _
      map_smul' := fun c A => funext fun y => smul_comm (1 - θ y) c (A (j.symm y)) }
  have h3 (A : N → FormSpace) : t A = h.carry.symm A + fun y => (-θ) y • h.carry.symm A y := by
    funext y
    show (1 - θ y) • A (j.symm y) = h.carry.symm A y + (-θ y) • h.carry.symm A y
    by_cases hy : y ∈ j '' K
    · rw [h1.self_of_nhdsSet y hy, sub_self, zero_smul, neg_smul, one_smul, add_neg_cancel]
    · rw [h2 A hy, sub_smul, one_smul, neg_smul, sub_eq_add_neg]
  refine ⟨t, fun A hA => ?_, fun A y hy => ?_, fun m => ?_⟩
  · rw [h3]
    exact (h.isConnection_symm hA).add ((h.isConnection_symm hA).smul hθ')
  · show (1 - θ y) • A (j.symm y) = _
    rw [h0 y fun hy' => hLC hy' hy, sub_zero, one_smul]
  obtain ⟨D, hD⟩ := (MetricBundle.isSmooth_trivial.2 hθ').exists_orderSize_le_of_isCompact
    (T := T) (V := ℝ) hL m
  obtain ⟨B, hB⟩ := F.forms.isParallelPairing_smul.exists_orderSize_le_mul m D
  refine ⟨1 + B, fun A hA y => ?_⟩
  have hA' := h.isConnection_symm hA
  by_cases hy : y ∈ j '' K
  · refine (MetricBundle.orderSize_eq_zero_of_notMem_tsupport m ?_).trans_le zero_le
    refine notMem_tsupport_iff_eventuallyEq.2 ((h1.filter_mono (nhds_le_nhdsSet hy)).mono
      fun z hz => ?_)
    show (1 - θ z) • A (j.symm z) = 0
    rw [hz, sub_self, zero_smul]
  · have h4 : F.forms.orderSize m (h.carry.symm A) y = F'.forms.orderSize m A (j.symm y) :=
      (MetricBundle.orderSize_congr_of_eventuallyEq m (by
        filter_upwards [hKo.mem_nhds hy] with z hz using h2 A hz)).trans
          (h.symm.isIdentification.forms.orderSize_comp m
            ⟨h.mem_target y, hKo.interior_eq.symm ▸ hy⟩ (hA.1.isSmoothAt _))
    have h5 : (MetricBundle.trivial T ℝ).orderSize m (-θ) y ≤ D := by
      by_cases hyL : y ∈ L
      · exact hD y hyL
      · refine (MetricBundle.orderSize_eq_zero_of_notMem_tsupport m
          (notMem_tsupport_iff_eventuallyEq.2 ?_)).trans_le zero_le
        filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hyL] with z hz
        rw [Pi.neg_apply, h0 z hz, neg_zero, Pi.zero_apply]
    rw [h3, ← h4, ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
    exact (MetricBundle.orderSize_add_le m hA'.1 (hA'.smul hθ').1 y).trans
      (add_le_add le_rfl (hB _ _ y (MetricBundle.isSmooth_trivial.2 hθ') hA'.1 h5))

omit hC hK
variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N]
  [BorelSpace N]

/-- The averages of the defect of a section. -/
private theorem exists_defect_le (P : Perturbation F) : ∃ c : ℝ≥0, ∀ A B f x,
    F'.IsConnection A → F'.IsConnection B → F'.IsSmooth f →
      ‖WithLp.toLp 2 fun i => U x (f x) * P.toFun (h.carry.symm B) (j x) i -
        P.toFun (h.carry.symm A) (j x) i * U x (f x)‖ₑ ≤
          c * P.majorant.toFun ((fun y => ‖F'.defect A B f y‖ₑ) ∘ j.symm) (j x) := by
  have hb := h.isBundleMap.symm h.isPositive
  obtain ⟨c, hc⟩ := h.symm.exists_opNorm_formMap_le hb
  refine ⟨c, fun A B f x hA hB hf => ?_⟩
  have hg : F.IsSmooth fun y => U (j.symm y) (f (j.symm y)) :=
    MetricBundle.isSmooth_iff.2 fun y => hb.isSmoothAt_comp (h.mem_target y) (hf.isSmoothAt _)
  have h1 := P.enorm_mul_sub_le (j x) (h.isConnection_symm hA) (h.isConnection_symm hB) hg
  rw [h.symm_apply_apply] at h1
  refine h1.trans ((P.majorant.mono (fun y => ?_) _).trans_eq (congrFun (P.majorant.smul c
    ((isSmooth_defect hA.1 hB.1 hf).stronglyMeasurable.enorm.comp
      h.symm.continuous.measurable)) _))
  have h2 (A : N → FormSpace) : h.carry.symm A = fun y =>
      (formMap (h.matrix (j.symm y))⁻¹ (U (j.symm y)).symm.symm (A (j.symm y)) +
        -formMap (h.matrix (j.symm y))⁻¹ (U (j.symm y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (h.shift (j.symm y)) :
          FormSpace) := funext fun y => (map_sub (formMap (h.matrix (j.symm y))⁻¹
            (U (j.symm y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) _ _).trans (sub_eq_add_neg _ _)
  show ‖F.defect (h.carry.symm A) (h.carry.symm B) _ y‖ₑ ≤ c * ‖F'.defect A B f (j.symm y)‖ₑ
  rw [h2, h2]
  refine (congrArg enorm (hb.defect_eq (h.mem_target y) (hf.isDiffAt _))).trans_le ?_
  refine (ContinuousLinearMap.le_opENorm _ _).trans (mul_le_mul_left ?_ _)
  rw [enorm_eq_nnnorm]
  exact ENNReal.coe_le_coe.2 (hc y)

variable [MeasurableSpace E'] [BorelSpace E']

/-- The averages of a one-form in `L⁶`. -/
private theorem exists_eLpNorm_le (P : Perturbation F) : ∃ c : ℝ≥0, ∀ a, F'.IsConnection a →
    eLpNorm (P.majorant.toFun ((fun y => ‖a y‖ₑ) ∘ j.symm) ∘ j) 6 T'.volume ≤
      c * eLpNorm (F'.forms.orderSize 1 a) 2 T'.volume := by
  have hb := h.isBundleMap.symm h.isPositive
  obtain ⟨c₁, h1⟩ := h.exists_opNorm_formMap_le h.isBundleMap
  obtain ⟨c₂, h2⟩ := h.symm.exists_opNorm_formMap_le hb
  obtain ⟨c₃, h3⟩ := h.symm.exists_norm_gradient_le hb fun y hy => by
    rw [h.matrix_eq_one fun hy' => hy ⟨_, hy', h.apply_symm_apply y⟩, inv_one]
  obtain ⟨c₄, h4, h5⟩ := h.symm.exists_map_volume_le
  obtain ⟨c₅, h4', h5'⟩ := h.exists_map_volume_le
  refine ⟨c₅ * (c₁ * (P.bound * ((c₂ + c₃.toNNReal) * c₄))), fun a ha => ?_⟩
  -- the one-form on the second orbifold
  let b (y : M) : FormSpace :=
    formMap (h.matrix (j.symm y))⁻¹ (U (j.symm y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a (j.symm y))
  have hb' : F.IsConnection b := by
    have h6 : b = h.carry.symm a - h.carry.symm 0 := funext fun y => by
      refine Eq.trans ?_ (map_sub (formMap (h.matrix (j.symm y))⁻¹
        (U (j.symm y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) (a (j.symm y) - h.shift (j.symm y))
          (0 - h.shift (j.symm y)))
      rw [sub_sub_sub_cancel_right, sub_zero]
    rw [h6]
    exact (h.isConnection_symm ha).sub (h.isConnection_symm isConnection_zero)
  have h6 (y : M) : ‖a (j.symm y)‖ₑ ≤ c₁ * ‖b y‖ₑ := by
    have h7 : formMap (h.matrix (j.symm y)) ((U (j.symm y)).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (b y) =
        a (j.symm y) := by
      rw [formMap_formMap, Matrix.mul_nonsing_inv _ (h.det_matrix_pos _).ne'.isUnit]
      simp
    rw [← h7]
    refine (ContinuousLinearMap.le_opENorm _ _).trans (mul_le_mul_left ?_ _)
    rw [enorm_eq_nnnorm]
    exact ENNReal.coe_le_coe.2 (h1 _)
  have h7 : ∀ᵐ y ∂T.volume, F.forms.orderSize 1 b y ≤
      (c₂ + c₃.toNNReal : ℝ≥0) * (F'.forms.orderSize 1 a ∘ j.symm) y := by
    have h8 := T.ae_volume_iff (p := fun y => lift y ∈ (regular : Set (Cover I M)))
    filter_upwards [h8.2 ((measure_eq_zero_iff_ae_notMem.1 T.volume_cover_compl_regular).mono
      fun y hy => lift_mem_regular_iff.2 (not_not.1 hy))] with y hy
    have h9 : ‖b y‖ₑ ≤ c₂ * ‖a (j.symm y)‖ₑ := by
      refine (ContinuousLinearMap.le_opENorm _ _).trans (mul_le_mul_left ?_ _)
      rw [enorm_eq_nnnorm]
      exact ENNReal.coe_le_coe.2 (h2 _)
    have h10 : ‖F.forms.gradient b y‖ₑ ≤
        c₃.toNNReal * (‖F'.forms.gradient a (j.symm y)‖ₑ + ‖a (j.symm y)‖ₑ) := by
      have h11 := ENNReal.ofReal_le_ofReal (h3 y hy a ha.1)
      rwa [ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
        ofReal_norm, ofReal_norm, ofReal_norm] at h11
    show ‖b y‖ₑ + ‖F.forms.gradient b y‖ₑ ≤
      (c₂ + c₃.toNNReal : ℝ≥0) * (‖a (j.symm y)‖ₑ + ‖F'.forms.gradient a (j.symm y)‖ₑ)
    rw [ENNReal.coe_add, add_mul, add_comm ‖a (j.symm y)‖ₑ]
    exact add_le_add (h9.trans (mul_le_mul_right le_add_self _)) h10
  have hm := MetricBundle.measurable_orderSize 1 ha.1
  have h8 := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (f := F.forms.orderSize 1 b)
    (g := F'.forms.orderSize 1 a ∘ j.symm) (c := c₂ + c₃.toNNReal) h7 2
  rw [← eLpNorm_map_measure hm.aestronglyMeasurable
    h.symm.continuous.measurable.aemeasurable, ENNReal.smul_def, smul_eq_mul] at h8
  have h9 : eLpNorm (F.forms.orderSize 1 b) 2 T.volume ≤
      ((c₂ + c₃.toNNReal) * c₄ : ℝ≥0) * eLpNorm (F'.forms.orderSize 1 a) 2 T'.volume := by
    rw [ENNReal.coe_mul, mul_assoc]
    exact h8.trans (mul_le_mul_right (PropertyP.eLpNorm_le_mul_of_le_smul h5 h4 one_le_two _) _)
  have h10 (y : M) : P.majorant.toFun ((fun y => ‖a y‖ₑ) ∘ j.symm) y ≤
      c₁ * P.majorant.toFun (fun y => ‖b y‖ₑ) y :=
    (P.majorant.mono h6 y).trans_eq (congrFun (P.majorant.smul c₁ hb'.1.stronglyMeasurable.enorm) y)
  rw [← eLpNorm_map_measure (P.majorant.measurable (ha.1.stronglyMeasurable.enorm.comp
    h.symm.continuous.measurable)).aestronglyMeasurable h.continuous.measurable.aemeasurable,
    ENNReal.coe_mul, mul_assoc]
  refine (PropertyP.eLpNorm_le_mul_of_le_smul h5' h4' (by norm_num) _).trans (mul_le_mul_right ?_ _)
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := c₁)
    (g := P.majorant.toFun fun y => ‖b y‖ₑ) (ae_of_all _ h10) 6).trans ?_
  rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_right ((P.eLpNorm_six_le hb').trans (mul_le_mul_right h9 _)) _

/-- **Perturbations are carried along equivalences**, if they live on a closed set where the
equivalence is an isometry. -/
theorem exists_perturbation_of_livesOn (hC : IsClosed C) (hK : ∀ x ∈ K, j x ∉ C)
    (P : Perturbation F) (hP : F.LivesOn C P.toFun) :
    ∃ (P' : Perturbation F') (b : ℝ≥0), P'.support = j ⁻¹' P.support ∧
      (∀ f x, P'.majorant.toFun f x = b * P.majorant.toFun (f ∘ j.symm) (j x)) ∧
      ∀ A, F.IsConnection A → ∀ x, P'.toFun (h.carry A) x = P.toFun A (j x) := by
  obtain ⟨t, ht, htC, hto⟩ := h.exists_cut hC hK
  choose c hc using hto
  obtain ⟨d, hd⟩ := h.exists_defect_le P
  obtain ⟨s, hs⟩ := h.exists_eLpNorm_le P
  obtain ⟨v, hv, hv'⟩ := h.exists_map_volume_le
  obtain ⟨w, hw, hw'⟩ := h.symm.exists_map_volume_le
  obtain ⟨b, hb1, hb2, hb3, hb4⟩ : ∃ b : ℝ≥0, (1 : ℝ≥0∞) ≤ b ∧ (c 0 : ℝ≥0∞) ≤ b ∧
      (c 1 : ℝ≥0∞) ≤ b ∧ (d : ℝ≥0∞) ≤ b :=
    ⟨max 1 (max (c 0) (max (c 1) d)), by simp⟩
  -- the terms which are carried
  have hS {A : N → FormSpace} (hA : F'.IsConnection A) :
      P.toFun (t A) = P.toFun (h.carry.symm A) :=
    hP.congr (ht A hA) (h.isConnection_symm hA) fun y hy =>
      (htC A y hy).trans (h.carry_symm_eq fun h' =>
        hK _ h' ((congrArg (· ∈ C) (h.apply_symm_apply y)).mpr hy)).symm
  have hD {A a : N → FormSpace} (hA : F'.IsConnection A) (ha : F'.IsConnection a) (y) (hy : y ∉ C) :
      P.deriv (t A) (t a) y = 0 :=
    P.deriv_eq_zero_of_isOpen (ht A hA) (ht a ha) hC.isOpen_compl
      (fun B hB z hz => hP.eq_zero hB hz) hy
  have h1 {A : N → FormSpace} (hA : F'.IsConnection A) :=
    h.values_comp hC hK (P.isSmooth (ht A hA)) fun y hy => hP.eq_zero (ht A hA) hy
  have h2 {A a : N → FormSpace} (hA : F'.IsConnection A) (ha : F'.IsConnection a) :=
    h.values_comp hC hK (P.isSmooth_deriv (ht A hA) (ht a ha)) (hD hA ha)
  -- the averages
  have hJ (m : ℕ) {a : N → FormSpace} (ha : F'.IsConnection a) (x : N) :
      P.majorant.toFun (F.forms.orderSize m (t a)) (j x) ≤
        c m * P.majorant.toFun (F'.forms.orderSize m a ∘ j.symm) (j x) :=
    (P.majorant.mono (hc m a ha) _).trans_eq (congrFun (P.majorant.smul (c m)
      ((MetricBundle.measurable_orderSize m ha.1).comp h.symm.continuous.measurable)) _)
  have hJ0 {a : N → FormSpace} (ha : F'.IsConnection a) (x : N) :
      P.majorant.toFun (fun y => ‖t a y‖ₑ) (j x) ≤
        b * P.majorant.toFun ((fun y => ‖a y‖ₑ) ∘ j.symm) (j x) :=
    (hJ 0 ha x).trans (mul_le_mul_left hb2 _)
  have hJ1 {a : N → FormSpace} (ha : F'.IsConnection a) (x : N) :
      P.majorant.toFun (F.forms.orderSize 1 (t a)) (j x) ≤
        b * P.majorant.toFun (F'.forms.orderSize 1 a ∘ j.symm) (j x) :=
    (hJ 1 ha x).trans (mul_le_mul_left hb3 _)
  have hJm (m : ℕ) : ∃ Q : ℝ≥0, 1 ≤ Q ∧ ∀ i ≤ m, ∀ (a : N → FormSpace) (x : N) (r : ℝ≥0),
      F'.IsConnection a → b * P.majorant.toFun (F'.forms.orderSize i a ∘ j.symm) (j x) ≤ r →
        P.majorant.toFun (F.forms.orderSize i (t a)) (j x) ≤ (Q * r : ℝ≥0) := by
    refine ⟨1 + ∑ i ∈ Finset.range (m + 1), c i, le_self_add, fun i hi a x r ha hr => ?_⟩
    rw [ENNReal.coe_mul]
    refine (hJ i ha x).trans (mul_le_mul' (ENNReal.coe_le_coe.2 (le_add_left
      (Finset.single_le_sum (f := c) (fun _ _ => zero_le)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))))) ?_)
    exact (le_mul_of_one_le_left' hb1).trans hr
  let e : N ≃ᵐ M := h.homeomorph.toMeasurableEquiv
  let P' : Perturbation F' :=
    { toFun := fun A x => P.toFun (t A) (j x)
      deriv := fun A a x => P.deriv (t A) (t a) (j x)
      majorant := b • Majorant.comap P.majorant e hv hw hv' hw'
      bound := P.bound + b * s
      support := j ⁻¹' P.support
      isSmooth := fun hA => (h1 hA).1
      apply_zero := fun {A} x hA => P.apply_zero _ (ht A hA)
      re_eq_zero := fun {A} x i hA => P.re_eq_zero _ i (ht A hA)
      eq_zero := fun hx => P.eq_zero hx
      enorm_mul_sub_le := fun {A B f} x hA hB hf => by
        by_cases hx : j x ∈ C
        · have h3 := hd A B f x hA hB hf
          rw [h.lift_eq fun h' => hK x h' hx, ← hS hA, ← hS hB] at h3
          exact h3.trans (mul_le_mul_left hb4 _)
        · have h3 : (WithLp.toLp 2 fun i => f x * P.toFun (t B) (j x) i -
              P.toFun (t A) (j x) i * f x) = (0 : FormSpace) := PiLp.ext fun i => by
            simp [hP.eq_zero (ht A hA) hx, hP.eq_zero (ht B hB) hx]
          exact (congrArg enorm h3).trans_le (by simp)
      enorm_le := fun {A} x hA => (P.enorm_le _ (ht A hA)).trans (ENNReal.coe_le_coe.2 le_self_add)
      enorm_gradient_le := fun {A} x hA => ((h1 hA).2.2 x).trans_le
        ((P.enorm_gradient_le _ (ht A hA)).trans
          (add_le_add (ENNReal.coe_le_coe.2 le_self_add) (hJ1 hA x)))
      isSmooth_deriv := fun hA ha => (h2 hA ha).1
      deriv_add := fun {A a a'} hA ha ha' => funext fun x => by
        rw [map_add, P.deriv_add (ht A hA) (ht a ha) (ht a' ha')]
        rfl
      deriv_smul := fun {A a} r hA ha => funext fun x => by
        rw [map_smul, P.deriv_smul r (ht A hA) (ht a ha)]
        rfl
      enorm_deriv_le := fun {A a} x hA ha =>
        (P.enorm_deriv_le _ (ht A hA) (ht a ha)).trans (hJ0 ha x)
      enorm_sub_le := fun {A a} x hA ha => by
        rw [map_add]
        exact (P.enorm_sub_le _ (ht A hA) (ht a ha)).trans (pow_le_pow_left' (hJ0 ha x) 2)
      enorm_deriv_sub_le := fun {A a a'} x hA ha ha' => by
        rw [map_add]
        exact (P.enorm_deriv_sub_le _ (ht A hA) (ht a ha) (ht a' ha')).trans
          (mul_le_mul' (hJ0 ha' x) (hJ0 ha x))
      enorm_gradient_deriv_le := fun {A a} x hA ha => ((h2 hA ha).2.2 x).trans_le
        ((P.enorm_gradient_deriv_le _ (ht A hA) (ht a ha)).trans
          (add_le_add (hJ1 ha x) (mul_le_mul' (hJ1 hA x) (hJ0 ha x))))
      enorm_secondDifference_le := fun {A a a₁ a₂} x hA ha h₁ h₂ => by
        rw [map_add, map_add, map_add]
        exact (P.enorm_secondDifference_le _ (ht A hA) (ht a ha) (ht a₁ h₁) (ht a₂ h₂)).trans
          (mul_le_mul' (mul_le_mul' (hJ0 h₁ x) (hJ0 h₂ x)) (hJ0 ha x))
      exists_isCompact := fun {L} hL => by
        obtain ⟨L', hL', h3⟩ := P.exists_isCompact (hL.image h.continuous)
        refine ⟨j ⁻¹' L', h.homeomorph.isCompact_preimage.2 hL', fun f g hfg x hx => ?_⟩
        refine congrArg (_ * ·) (h3 _ _ (fun y hy => hfg ?_) ⟨x, hx, rfl⟩)
        exact (congrArg (· ∈ L') (h.apply_symm_apply y)).mpr hy
      eLpNorm_six_le := fun {a} ha => by
        refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := b)
          (g := P.majorant.toFun ((fun y => ‖a y‖ₑ) ∘ j.symm) ∘ j) (ae_of_all _ fun x => le_rfl)
            6).trans ?_
        rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_add, ENNReal.coe_mul, add_mul, mul_assoc]
        exact (mul_le_mul_right (hs a ha) _).trans le_add_self
      orderSize_le := fun m => by
        obtain ⟨D, hD'⟩ := P.orderSize_le m
        obtain ⟨Q, hQ, hQ'⟩ := hJm m
        refine ⟨D * Q ^ m, fun A x R hA hR hi => ((h1 hA).2.1 m x).trans_le
          ((hD' _ _ (Q * R) (ht A hA) (one_le_mul hQ hR) fun i h3 h4 => ?_).trans_eq ?_)⟩
        · refine (hQ' i h4 A x (R ^ i) hA (by exact_mod_cast hi i h3 h4)).trans ?_
          rw [← ENNReal.coe_pow, mul_pow]
          exact ENNReal.coe_le_coe.2 (mul_le_mul_left (le_self_pow₀ hQ (by lia)) _)
        · push_cast
          ring
      orderSize_deriv_le := fun m => by
        obtain ⟨D, hD'⟩ := P.orderSize_deriv_le m
        obtain ⟨Q, hQ, hQ'⟩ := hJm m
        refine ⟨D * Q * Q ^ m, fun A a x R B hA ha hR hi hi' => ((h2 hA ha).2.1 m x).trans_le
          ((hD' _ _ _ (Q * R) (Q * B) (ht A hA) (ht a ha) (one_le_mul hQ hR) (fun i h3 h4 => ?_)
            fun i h4 => ?_).trans_eq ?_)⟩
        · refine (hQ' i h4 A x (R ^ i) hA (by exact_mod_cast hi i h3 h4)).trans ?_
          rw [← ENNReal.coe_pow, mul_pow]
          exact ENNReal.coe_le_coe.2 (mul_le_mul_left (le_self_pow₀ hQ (by lia)) _)
        · refine (hQ' i h4 a x (B * R ^ i) ha (by exact_mod_cast hi' i h4)).trans ?_
          rw [← ENNReal.coe_pow, ← ENNReal.coe_mul, mul_pow, ← mul_assoc]
          exact ENNReal.coe_le_coe.2 (mul_le_mul_right (le_mul_of_one_le_left' (one_le_pow₀ hQ)) _)
        · push_cast
          ring }
  refine ⟨P', b, rfl, fun f x => rfl, fun A hA x => ?_⟩
  have h3 := hS (h.isConnection_carry.2 hA)
  rw [Equiv.symm_apply_apply] at h3
  exact congrFun h3 (j x)

end QuaternionBundle.IsEquivalence

end FurtherProofs.Orbifold
