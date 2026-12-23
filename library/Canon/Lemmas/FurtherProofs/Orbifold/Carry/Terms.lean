/-
Perturbations for isomorphic bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Families
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Orders
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SmoothLine
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderOrder
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Derivatives

/-!
# Perturbations for isomorphic bundles

An isomorphism of two bundles over a compact orbifold of dimension three carries the connections of
one to those of the other. So it carries the perturbations of the Chern-Simons function along, and
their bounds are the same up to a factor.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.sliceField`: the field of a perturbation, for
  the other bundle.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.exists_sliceTerm`: **the perturbations**.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot (formMap formMap_one_apply norm_formMap_one re_apply_of_map_mul)
open FurtherProofs.PropertyP (Majorant)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.IsTurn

/-- Averages of a function which is bounded by another one and a constant. -/
private theorem majorant_le {M : Type*} [MeasurableSpace M] {μ : Measure M} {J : Majorant μ}
    {f g : M → ℝ≥0∞} {K D b : ℝ≥0} {x : M} (hg : Measurable g) (h : ∀ y, f y ≤ K * (g y + D))
    (hb : J.toFun (fun _ => 1) x ≤ b) : J.toFun f x ≤ K * (J.toFun g x + D * b) := by
  have h1 : J.toFun (fun _ => (D : ℝ≥0∞)) x = D * J.toFun (fun _ => 1) x := by
    simpa using congrFun (J.smul D (f := fun _ => 1) measurable_const) x
  refine (J.mono h x).trans ?_
  rw [J.smul K (f := fun y => g y + D) (hg.add measurable_const)]
  refine mul_le_mul_right ((J.add_le hg measurable_const x).trans (add_le_add_right ?_ _)) _
  exact h1.trans_le (mul_le_mul_right hb _)

section Paths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*}
  [TopologicalSpace N] [OrbifoldSpace I N] {n : ℕ} {T : MetricFrame I N n}
  {F F' : QuaternionBundle T} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  (h : F'.IsTurn F U b)
include h

/-- Paths of one-forms with imaginary values. -/
private theorem isConnectionPath_formMap {a : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (ha : F.IsConnectionPath a) :
    F'.IsConnectionPath fun t x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a t x) where
  isSmooth := MetricBundle.isSmooth_iff.2 fun p =>
    h.isBundleMap.isFibreMap_forms.cylinder.isSmoothAt (s := fun p : ℝ × N => a p.1 p.2)
      ⟨trivial, trivial⟩ (ha.isSmooth.isSmoothAt _)
  re_eq_zero _ x _ := by
    rw [formMap_one_apply, re_apply_of_map_mul (h.symm_mul x), ha.re_eq_zero]

private theorem isConnectionPath_symm_formMap {a : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (ha : F'.IsConnectionPath a) :
    F.IsConnectionPath fun t x => formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a t x) :=
  h.symm.isConnectionPath_formMap ha

private theorem isConnection_shift : F'.IsConnection b :=
  ⟨MetricBundle.isSmooth_iff.2 fun _ => h.isBundleMap.isSmoothAt_shift trivial,
    h.isBundleMap.re_eq_zero⟩

/-- The paths of connections which correspond. -/
private theorem isConnectionPath_carry_symm {A : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hA : F'.IsConnectionPath A) : F.IsConnectionPath fun t => h.carry.symm (A t) :=
  h.isConnectionPath_symm_formMap (a := fun t x => A t x - b x)
    ⟨hA.isSmooth.sub h.isConnection_shift.path.isSmooth, fun _ _ _ => by
      rw [PiLp.sub_apply, Quaternion.re_sub, hA.re_eq_zero, h.isConnection_shift.2, sub_zero]⟩

private theorem isConnection_carry_symm {A : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hA : F'.IsConnection A) : F.IsConnection (h.carry.symm A) :=
  (h.isConnectionPath_carry_symm hA.path).isConnection 0

variable [CompactSpace N]

/-- The sizes of the connections which correspond. -/
private theorem exists_orderSize_carry_symm_le (m : ℕ) : ∃ K D : ℝ≥0,
    ∀ A, F'.IsConnectionPath A → ∀ p, ∀ i ≤ m,
      F.forms.cylinder.orderSize i (fun p => h.carry.symm (A p.1) p.2) p ≤
        K * (F'.forms.cylinder.orderSize i (fun p => A p.1 p.2) p + D) := by
  obtain ⟨K, hK⟩ := h.symm.exists_orderSize_path_le m
  have hb : F'.IsConnection (-b) := zero_sub b ▸ F'.isConnection_zero.sub h.isConnection_shift
  obtain ⟨D, hD⟩ := hb.1.exists_orderSize_le_of_isCompact isCompact_univ m
  refine ⟨K, D, fun A hA p i hi => (hK (fun p => A p.1 p.2 - b p.2)
    (hA.isSmooth.sub h.isConnection_shift.path.isSmooth) p i hi).trans (mul_le_mul_right ?_ _)⟩
  simp only [sub_eq_add_neg]
  refine (MetricBundle.orderSize_add_le i hA.isSmooth hb.path.isSmooth p).trans
    (add_le_add_right ?_ _)
  exact (F'.forms.orderSize_cylinder i hb.1 p).trans_le
    ((MetricBundle.orderSize_le_orderSize hi).trans (hD _ (mem_univ _)))

end Paths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3} {F F' : QuaternionBundle T}
  {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : F'.IsTurn F U b)

omit [CompactSpace N] in
include h in
/-- The bound of the averages of the derivatives. -/
private theorem majorant_orderSize_le {J : Majorant T.volume} {d K D : ℝ≥0}
    {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {t : ℝ} {x : N} {m : ℕ} {R : ℝ≥0}
    (hb : J.toFun (fun _ => 1) x ≤ d)
    (hK : ∀ p, ∀ i ≤ m, F.forms.cylinder.orderSize i (fun p => h.carry.symm (A p.1) p.2) p ≤
      K * (F'.forms.cylinder.orderSize i (fun p => A p.1 p.2) p + D))
    (hA : F'.IsConnectionPath A) (hR : 1 ≤ R)
    (h1 : ∀ i, 1 ≤ i → i ≤ m → J.toFun
      (fun y => F'.forms.cylinder.orderSize i (fun p => A p.1 p.2) (t, y)) x ≤ R ^ i) {i : ℕ}
    (hi : 1 ≤ i) (him : i ≤ m) : J.toFun (fun y =>
      F.forms.cylinder.orderSize i (fun p => h.carry.symm (A p.1) p.2) (t, y)) x ≤
        (((1 + K * (1 + D * d)) * R : ℝ≥0) : ℝ≥0∞) ^ i := by
  have hg : Measurable fun y => F'.forms.cylinder.orderSize i (fun p => A p.1 p.2) (t, y) :=
    ((hA.isSmooth.continuous_orderSize i).comp (Continuous.prodMk_right t)).measurable
  refine (majorant_le hg (fun y => hK (t, y) i him) hb).trans
    ((mul_le_mul_right (add_le_add_left (h1 i hi him) _) _).trans ?_)
  norm_cast
  calc K * (R ^ i + D * d) ≤ K * (R ^ i + D * d * R ^ i) := by
        rw [mul_assoc D]
        gcongr
        exact le_mul_of_one_le_right' (one_le_pow₀ hR)
    _ = K * (1 + D * d) * R ^ i := by ring
    _ ≤ (1 + K * (1 + D * d)) ^ i * R ^ i := by
        gcongr
        exact le_add_self.trans (le_self_pow₀ le_self_add (by omega))
    _ = _ := (mul_pow _ _ _).symm

private theorem enorm_formMap (V : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) {n : ℕ} (v : PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    ‖formMap 1 (V : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) v‖ₑ = ‖v‖ₑ :=
  enorm_eq_iff_norm_eq.2 (norm_formMap_one V v)

omit [CompactSpace N] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]
  [I.Boundaryless] in
private theorem carry_symm_add (A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : h.carry.symm (A + a) =
    h.carry.symm A + fun x => formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a x) :=
  funext fun x => (congrArg (formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) (add_sub_right_comm _ _ _)).trans
    (map_add _ _ _)

omit [CompactSpace N] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] in
include h in
private theorem isSmooth_apply {f : N → ℍ[ℝ]} (hf : F'.IsSmooth f) :
    F.IsSmooth fun x => U x (f x) :=
  MetricBundle.isSmooth_iff.2 fun x =>
    h.symm.isBundleMap.isSmoothAt_comp (x := x) trivial (hf.isSmoothAt x)

omit [CompactSpace N] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] in
/-- The defect of a gauge transformation between two connections. -/
private theorem enorm_deriv_add_sub {A A' : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {f : N → ℍ[ℝ]}
    (hf : F'.IsSmooth f) (y : N) : ‖WithLp.toLp 2 fun i => F.deriv i (fun x => U x (f x)) y +
      h.carry.symm A y i * U y (f y) - U y (f y) * h.carry.symm A' y i‖ₑ =
        ‖WithLp.toLp 2 fun i => F'.deriv i f y + A y i * f y - f y * A' y i‖ₑ := by
  rw [← enorm_formMap (U y).symm]
  refine congrArg enorm (PiLp.ext fun i => ?_)
  have h1 := h.isBundleMap.deriv_comp i (mem_univ y) ((h.isSmooth_apply hf).isDiffAt y)
  have h2 (A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
      A y i = (U y).symm (h.carry.symm A y i) + b y i := by
    conv_lhs => rw [← h.carry.apply_symm_apply A]
    rw [h.carry_apply, PiLp.add_apply, formMap_one_apply]
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, OpenPartialHomeomorph.refl_apply, id_eq, LinearIsometryEquiv.symm_apply_apply] at h1
  refine (formMap_one_apply _ _ i).trans ?_
  show (U y).symm (F.deriv i (fun x => U x (f x)) y + h.carry.symm A y i * U y (f y) -
    U y (f y) * h.carry.symm A' y i) = F'.deriv i f y + A y i * f y - f y * A' y i
  rw [h1, h2 A, h2 A', Ring.lie_def]
  simp only [map_add, map_sub, h.symm_mul, LinearIsometryEquiv.symm_apply_apply]
  noncomm_ring

/-- The field of a perturbation, for an isomorphic bundle. -/
def sliceField (S : SliceField F) (K : ℝ≥0)
    (hK : ∀ a, F'.cylinder.forms.IsSmooth a → ∀ p, F.cylinder.forms.orderSize 1
      (fun p => formMap 1 (U p.2 : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a p)) p ≤
        K * F'.cylinder.forms.orderSize 1 a p) : SliceField F' :=
  have hle : (S.bound : ℝ≥0∞) ≤ ((1 + K) * S.bound : ℝ≥0) :=
    ENNReal.coe_le_coe.2 (le_mul_of_one_le_left' le_self_add)
  have hc {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F'.IsConnection A) :
      F.IsConnection (h.carry.symm A) := h.isConnection_carry_symm hA
  have hf {a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : F'.IsConnection a) :
      F.IsConnection fun x => formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a x) :=
    h.symm.isConnection_formMap ha
  { toFun := fun A x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (S.toFun (h.carry.symm A) x)
    deriv := fun A a x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (S.deriv (h.carry.symm A) (fun y => formMap 1 (U y : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a y)) x)
    majorant := S.majorant
    bound := (1 + K) * S.bound
    isConnectionPath := fun hA =>
      h.isConnectionPath_formMap (S.isConnectionPath (h.isConnectionPath_carry_symm hA))
    isConnectionPath_deriv := fun hA ha => h.isConnectionPath_formMap (S.isConnectionPath_deriv
      (h.isConnectionPath_carry_symm hA) (h.isConnectionPath_symm_formMap ha))
    hasDerivAt := fun {A} t x hA => by
      have h1 := S.hasDerivAt t x (h.isConnectionPath_carry_symm hA)
      have h2 (y : N) : _root_.deriv (fun s => h.carry.symm (A s) y) t =
          formMap 1 (U y : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (_root_.deriv (fun s => A s y) t) :=
        ((formMap 1 (U y : ℍ[ℝ] →L[ℝ] ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt t
          ((MetricBundle.hasDerivAt_cylinder (hA.isSmooth.isDiffAt
            (t, y))).differentiableAt.hasDerivAt.sub_const (b y))).deriv
      simp only [h2] at h1
      exact (formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt t h1
    deriv_add := fun {A a a'} hA ha ha' => funext fun x => by
      refine (congrArg (formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) ?_).trans (map_add _ _ _)
      refine Eq.trans ?_ (congrFun (S.deriv_add (hc hA) (hf ha) (hf ha')) x)
      exact congrArg (S.deriv _ · x) (funext fun y => map_add _ _ _)
    deriv_smul := fun {A a} c hA ha => funext fun x => by
      refine (congrArg (formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) ?_).trans
        (ContinuousLinearMap.map_smul (formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) c _)
      refine Eq.trans ?_ (congrFun (S.deriv_smul c (hc hA) (hf ha)) x)
      exact congrArg (S.deriv _ · x) (funext fun y =>
        ContinuousLinearMap.map_smul (formMap 1 (U y : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) c _)
    enorm_le := fun x hA => (enorm_formMap _ _).trans_le ((S.enorm_le x (hc hA)).trans hle)
    enorm_mul_sub_le := fun {A A' f} x hA hA' hf => by
      have h1 := S.enorm_mul_sub_le x (hc hA) (hc hA') (h.isSmooth_apply hf)
      rw [← enorm_formMap (U x).symm] at h1
      refine le_trans (le_of_eq (congrArg enorm (PiLp.ext fun i => ?_))) (h1.trans_eq ?_)
      · refine Eq.trans ?_ (formMap_one_apply _ _ i).symm
        show f x * formMap 1 _ _ i - formMap 1 _ _ i * f x = (U x).symm (_ * _ - _ * _)
        simp only [formMap_one_apply, map_sub, h.symm_mul, LinearIsometryEquiv.symm_apply_apply]
      · exact congrFun (congrArg S.majorant.toFun (funext fun y => h.enorm_deriv_add_sub hf y)) x
    enorm_deriv_le := fun {A a} x hA ha => by
      have h1 := S.enorm_deriv_le x (hc hA) (hf ha)
      simp only [enorm_formMap] at h1 ⊢
      exact h1
    enorm_deriv_sub_le := fun {A a a'} x hA ha ha' => by
      have h1 := S.enorm_deriv_sub_le x (hc hA) (hf ha) (hf ha')
      rw [← map_sub, enorm_formMap, carry_symm_add]
      simp only [enorm_formMap] at h1
      exact h1
    enorm_secondDifference_le := fun {A a a' a''} x hA ha ha' ha'' => by
      have h1 := S.enorm_secondDifference_le x (hc hA) (hf ha) (hf ha') (hf ha'')
      rw [← map_sub, ← map_sub, ← map_add, enorm_formMap, carry_symm_add, carry_symm_add,
        carry_symm_add]
      simp only [enorm_formMap] at h1
      exact h1
    measurable_majorant := S.measurable_majorant
    majorant_one_le := fun x => (S.majorant_one_le x).trans hle
    eLpNorm_six_le := fun {a} ha => by
      have h1 := S.eLpNorm_six_le (h.cylinder.symm.isConnection_formMap ha)
      simp only [LinearIsometryEquiv.symm_symm, enorm_formMap] at h1
      refine h1.trans ?_
      refine (mul_le_mul_right (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := K)
        (g := F'.cylinder.forms.orderSize 1 a) (ae_of_all _ (hK a ha.1)) 2) _).trans ?_
      rw [ENNReal.smul_def, smul_eq_mul, ← mul_assoc]
      refine mul_le_mul_left ?_ _
      norm_cast
      rw [mul_comm]
      exact mul_le_mul_left le_add_self _
    orderSize_le := fun m => by
      obtain ⟨C, hC⟩ := S.orderSize_le m
      obtain ⟨K, D, hKD⟩ := h.exists_orderSize_carry_symm_le m
      obtain ⟨L, hL⟩ := h.exists_orderSize_path_le m
      refine ⟨L * (C * (1 + K * (1 + D * S.bound)) ^ m), fun A t x R hA hR h1 => ?_⟩
      have hA' := h.isConnectionPath_carry_symm hA
      have h2 := hC _ t x ((1 + K * (1 + D * S.bound)) * R) hA' (one_le_mul le_self_add hR)
        fun i hi him => h.majorant_orderSize_le (S.majorant_one_le x) (hKD A hA) hA hR h1 hi him
      refine ((hL _ (S.isConnectionPath hA').isSmooth (t, x) m le_rfl).trans
        (mul_le_mul_right h2 _)).trans_eq ?_
      rw [ENNReal.coe_mul _ R, mul_pow]
      push_cast
      ring
    orderSize_deriv_le := fun m => by
      obtain ⟨C, hC⟩ := S.orderSize_deriv_le m
      obtain ⟨K, D, hKD⟩ := h.exists_orderSize_carry_symm_le m
      obtain ⟨L, hL⟩ := h.exists_orderSize_path_le m
      obtain ⟨L', hL'⟩ := h.symm.exists_orderSize_path_le m
      refine ⟨L * (C * L' * (1 + K * (1 + D * S.bound)) ^ m), fun A a t x R B hA ha hR h1 h2 => ?_⟩
      have hA' := h.isConnectionPath_carry_symm hA
      have ha' := h.isConnectionPath_symm_formMap ha
      have h3 := hC _ _ t x ((1 + K * (1 + D * S.bound)) * R) (L' * B) hA' ha'
        (one_le_mul le_self_add hR)
        (fun i hi him => h.majorant_orderSize_le (S.majorant_one_le x) (hKD A hA) hA hR h1 hi him)
        fun i hi => by
          have hg : Measurable fun y => F'.forms.cylinder.orderSize i (fun p => a p.1 p.2) (t, y) :=
            ((ha.isSmooth.continuous_orderSize i).comp (Continuous.prodMk_right t)).measurable
          refine (majorant_le (K := L') (D := 0) hg (fun y => ?_) (S.majorant_one_le x)).trans ?_
          · simpa using hL' _ ha.isSmooth (t, y) i hi
          · rw [ENNReal.coe_zero, zero_mul, add_zero, ENNReal.coe_mul, mul_assoc]
            refine mul_le_mul_right ((h2 i hi).trans (mul_le_mul_right (pow_le_pow_left' ?_ i) _)) _
            exact ENNReal.coe_le_coe.2 (le_mul_of_one_le_left' le_self_add)
      refine ((hL _ (S.isConnectionPath_deriv hA' ha').isSmooth (t, x) m le_rfl).trans
        (mul_le_mul_right h3 _)).trans_eq ?_
      rw [ENNReal.coe_mul _ R, mul_pow]
      push_cast
      ring }

/-- The derivatives of the field along lines. -/
private theorem iteratedDeriv_sliceField {S : SliceField F} {K : ℝ≥0} (hS : S.IsSmoothTerm)
    (hK : ∀ a, F'.cylinder.forms.IsSmooth a → ∀ p, F.cylinder.forms.orderSize 1
      (fun p => formMap 1 (U p.2 : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a p)) p ≤
        K * F'.cylinder.forms.orderSize 1 a p) {A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : F'.IsConnection A) (ha : F'.IsConnection a) (x : N) (m : ℕ) :
    iteratedDeriv m (fun s : ℝ => (h.sliceField S K hK).toFun (A + s • a) x) 0 =
      formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (iteratedDeriv m (fun s : ℝ => S.toFun
        (h.carry.symm A + s • fun y => formMap 1 (U y : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a y)) x) 0) := by
  refine Eq.trans (congrArg (iteratedDeriv m · 0) (funext fun s => ?_))
    (iteratedDeriv_clm _ (hS.contDiff_line (h.isConnection_carry_symm hA).path
      (h.symm.isConnection_formMap ha).path 0 x) m 0)
  refine congrArg (fun B => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (S.toFun B x))
    ((h.carry_symm_add A (s • a)).trans (congrArg _ (funext fun y => ?_)))
  exact ContinuousLinearMap.map_smul (formMap 1 (U y : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) s (a y)

/-- **The field of a smooth perturbation** is that of a smooth one. -/
theorem isSmoothTerm_sliceField {S : SliceField F} {K : ℝ≥0} (hS : S.IsSmoothTerm)
    (hK : ∀ a, F'.cylinder.forms.IsSmooth a → ∀ p, F.cylinder.forms.orderSize 1
      (fun p => formMap 1 (U p.2 : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a p)) p ≤
        K * F'.cylinder.forms.orderSize 1 a p) : (h.sliceField S K hK).IsSmoothTerm := by
  refine
    { isSmoothFamily := fun {d A} hA hA' => ?_
      exists_iteratedDeriv_le := fun m => ?_
      exists_gradient_iteratedDeriv_le := fun m => ?_
      exists_majorant_le := ?_ }
  · have h1 : F.forms.IsSmoothFamily univ fun c => h.carry.symm (A c) :=
      h.symm.isBundleMap.isFibreMap_forms.isSmoothFamily rfl
        (f := fun c x => A c x - b x) (hA.sub h.isConnection_shift.1.isSmoothFamily)
    exact h.isBundleMap.isFibreMap_forms.isSmoothFamily rfl
      (hS.isSmoothFamily h1 fun c => h.isConnection_carry_symm (hA' c))
  · obtain ⟨C, hC⟩ := hS.exists_iteratedDeriv_le m
    refine ⟨C, fun A a x hA ha => ?_⟩
    rw [h.iteratedDeriv_sliceField hS hK hA ha, enorm_formMap]
    refine (hC _ _ x (h.isConnection_carry_symm hA) (h.symm.isConnection_formMap ha)).trans_eq ?_
    simp only [LinearIsometryEquiv.symm_symm, enorm_formMap]
    rfl
  · obtain ⟨C, hC⟩ := hS.exists_iteratedDeriv_le m
    obtain ⟨D, hD⟩ := hS.exists_gradient_iteratedDeriv_le m
    obtain ⟨L, hL⟩ := h.exists_orderSize_path_le 1
    obtain ⟨L', hL'⟩ := h.symm.exists_orderSize_path_le 1
    obtain ⟨P, Q, hPQ⟩ := h.exists_orderSize_carry_symm_le 1
    refine ⟨L * (C + D * (L' + P * Q * S.bound + P)), fun A a t x hA ha => ?_⟩
    have hA' := h.isConnectionPath_carry_symm hA
    have ha' := h.isConnectionPath_symm_formMap ha
    have h0 : (fun p : ℝ × N => iteratedDeriv (m + 1)
        (fun s : ℝ => (h.sliceField S K hK).toFun (A p.1 + s • a p.1) p.2) 0) = fun p =>
        formMap 1 ((U p.2).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (iteratedDeriv (m + 1) (fun s : ℝ => S.toFun
          (h.carry.symm (A p.1) + s • fun y => formMap 1 (U y : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a p.1 y)) p.2)
            0) :=
      funext fun p =>
        h.iteratedDeriv_sliceField hS hK (hA.isConnection p.1) (ha.isConnection p.1) _ _
    have hf := hS.isSmooth_iteratedDeriv hA' ha' (m + 1)
    rw [h0]
    set f : ℝ × N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] := fun p => iteratedDeriv (m + 1) (fun s : ℝ =>
      S.toFun (h.carry.symm (A p.1) +
        s • fun y => formMap 1 (U y : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a p.1 y)) p.2) 0
    have h1 := hL f hf (t, x) 1 le_rfl
    have h2 := hC _ _ x (hA'.isConnection t) (ha'.isConnection t)
    have h3 := hD _ _ t x hA' ha'
    simp only [enorm_formMap] at h2 h3
    show _ ≤ _ * S.majorant.toFun _ _ ^ m *
          (S.majorant.toFun _ _ + S.majorant.toFun _ _ * S.majorant.toFun _ _)
    set u := S.majorant.toFun (fun y => ‖a t y‖ₑ) x
    set v := S.majorant.toFun (fun y => F'.forms.cylinder.orderSize 1 (fun p => a p.1 p.2) (t, y)) x
    set w := S.majorant.toFun (fun y => F'.forms.cylinder.orderSize 1 (fun p => A p.1 p.2) (t, y)) x
    have huv : u ≤ v := S.majorant.mono (fun y => MetricBundle.enorm_le_orderSize _ 1 _ (t, y)) x
    have hm {b : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : F'.IsConnectionPath b) :
        Measurable fun y => F'.forms.cylinder.orderSize 1 (fun p => b p.1 p.2) (t, y) :=
      ((hb.isSmooth.continuous_orderSize 1).comp (Continuous.prodMk_right t)).measurable
    have h4 : S.majorant.toFun (fun y => F.forms.cylinder.orderSize 1
        (fun p => formMap 1 (U p.2 : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a p.1 p.2)) (t, y)) x ≤ L' * v := by
      simpa using majorant_le (K := L') (D := 0) (hm ha)
        (fun y => by simpa using hL' _ ha.isSmooth (t, y) 1 le_rfl) (S.majorant_one_le x)
    have h5 : S.majorant.toFun (fun y => F.forms.cylinder.orderSize 1
        (fun p => h.carry.symm (A p.1) p.2) (t, y)) x ≤ P * (w + Q * S.bound) :=
      majorant_le (hm hA) (fun y => hPQ A hA (t, y) 1 le_rfl) (S.majorant_one_le x)
    calc _ ≤ L * F.forms.cylinder.orderSize 1 f (t, x) := le_add_self.trans h1
      _ ≤ L * (C * u ^ (m + 1) + D * u ^ m * (L' * v + P * (w + Q * S.bound) * u)) :=
          mul_le_mul_right (add_le_add h2 (h3.trans (mul_le_mul_right
            (add_le_add h4 (mul_le_mul_left h5 _)) _))) _
      _ ≤ L * (C * u ^ m * v + D * u ^ m * (L' * v + P * (w * u) + P * Q * S.bound * v)) := by
          rw [pow_succ, ← mul_assoc]
          refine mul_le_mul_right (add_le_add (mul_le_mul_right huv _) (mul_le_mul_right
            (le_trans (le_of_eq ?_) (add_le_add_right (mul_le_mul_right huv _) _)) _)) _
          ring
      _ ≤ _ := by
          refine (le_self_add (b := L * (D * P * u ^ m * v +
            (C + D * (L' + P * Q * S.bound)) * u ^ m * (w * u)))).trans_eq ?_
          push_cast
          ring
  · obtain ⟨C, hC⟩ := hS.exists_majorant_le
    obtain ⟨L, hL⟩ := h.symm.exists_orderSize_cylinder_le 2
    refine ⟨C * L, fun a p ha => ?_⟩
    have h1 := hC _ p (h.cylinder.symm.isConnection_formMap ha)
    simp only [LinearIsometryEquiv.symm_symm, enorm_formMap] at h1
    refine h1.trans ?_
    refine (mul_le_mul_right (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := L)
      (g := F'.cylinder.forms.orderSize 2 a) (ae_of_all _ (hL a ha.1)) 2) _).trans_eq ?_
    rw [ENNReal.smul_def, smul_eq_mul, ← mul_assoc, ENNReal.coe_mul]

include h in
/-- **Perturbations for an isomorphic bundle.** -/
theorem exists_sliceTerm : ∃ K : ℝ≥0, ∀ S : SliceTerm F, ∃ P : SliceTerm F',
    (S.IsSmoothTerm → P.IsSmoothTerm) ∧ (P.majorant = S.majorant ∧ P.bound = K * S.bound) ∧
      (∀ A, P.function (h.carry A) = S.function A) ∧
        ∀ A x, P.toFun (h.carry A) x = formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (S.toFun A x) := by
  obtain ⟨K, hK⟩ := h.symm.exists_orderSize_cylinder_le 1
  refine ⟨1 + K, fun S => ⟨{ h.sliceField S.toSliceField K hK with
    function := fun A => S.function (h.carry.symm A)
    abs_function_le := fun {A} hA => (S.abs_function_le (h.isConnection_carry_symm hA)).trans
      (NNReal.coe_le_coe.2 (le_mul_of_one_le_left' le_self_add))
    function_gaugeTransform := fun {A u} hA hu => ?_
    hasDerivAt_function := fun {A} t hA => ?_ }, fun hS => h.isSmoothTerm_sliceField hS hK,
    ⟨rfl, rfl⟩,
    fun A => congrArg S.function (h.carry.symm_apply_apply A), fun A x => congrArg
      (fun A => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (S.toFun A x))
        (h.carry.symm_apply_apply A)⟩⟩
  · have h1 : F'.IsGaugeEquivalent (h.carry (h.carry.symm A))
        (h.carry (h.carry.symm (F'.gaugeTransform u A))) := by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact ⟨u, hu, rfl⟩
    obtain ⟨v, hv, h2⟩ := h.isGaugeEquivalent_carry.1 h1
    rw [← h2]
    exact S.function_gaugeTransform (h.isConnection_carry_symm hA) hv
  · refine (S.hasDerivAt_function t (h.isConnectionPath_carry_symm hA)).congr_deriv
      (integral_congr_ae (ae_of_all _ fun x => ?_))
    have h1 : _root_.deriv (fun s => h.carry.symm (A s) x) t =
        formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (_root_.deriv (fun s => A s x) t) :=
      ((formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt t
        ((MetricBundle.hasDerivAt_cylinder (hA.isSmooth.isDiffAt
          (t, x))).differentiableAt.hasDerivAt.sub_const (b x))).deriv
    show ⟪S.toFun (h.carry.symm (A t)) x, _⟫ =
      ⟪formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (S.toFun (h.carry.symm (A t)) x), _⟫
    rw [h1, PiLp.inner_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [formMap_one_apply, formMap_one_apply]
      exact ((U x).symm.inner_map_eq_flip _ _).symm

end FurtherProofs.Orbifold.QuaternionBundle.IsTurn
