/-
Perturbations in a compact part for isomorphic bundles over four-orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.RestrictedMajorant
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.BoundedAverages
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Orders
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.TameTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.InsideTerms
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Derivatives

/-!
# Perturbations in a compact part for isomorphic bundles

An isomorphism of two bundles over an orbifold of dimension four carries the connections of one to
those of the other. So it carries the perturbations of the equation of anti-self-duality which live
inside of a compact set along.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.exists_isInside`: **the perturbations**.
-/

open scoped ENNReal NNReal Quaternion
open Set MeasureTheory
open FurtherProofs.InstantonKnot (formMap formMap_one_apply norm_formMap_one re_apply_of_map_mul)
open FurtherProofs.PropertyP (FormSpace Majorant)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

section Averages

variable {M : Type*} [MeasurableSpace M] {μ : Measure M} {J : Majorant μ} {L : Set M} {x : M}

/-- Averages of a function which is bounded by another one and a constant where the averages are
taken. -/
private theorem majorant_le (hL : ∀ f g : M → ℝ≥0∞, EqOn f g L → J.toFun f = J.toFun g)
    {f g : M → ℝ≥0∞} {K D B : ℝ≥0} (hg : Measurable g) (h : ∀ y ∈ L, f y ≤ K * (g y + D))
    (hB : J.toFun (fun _ => 1) x ≤ B) : J.toFun f x ≤ K * (J.toFun g x + D * B) := by
  have h1 : J.toFun (fun _ => (D : ℝ≥0∞)) x = D * J.toFun (fun _ => 1) x := by
    simpa using congrFun (J.smul D (f := fun _ => 1) measurable_const) x
  rw [hL f (L.indicator f) fun y hy => (indicator_of_mem hy f).symm]
  refine (J.mono (fun y => indicator_apply_le' (h y) fun _ => zero_le) x).trans ?_
  rw [J.smul K (f := fun y => g y + D) (hg.add measurable_const)]
  refine mul_le_mul_right ((J.add_le hg measurable_const x).trans (add_le_add_right ?_ _)) _
  exact h1.trans_le (mul_le_mul_right hB _)

/-- Multiples of the averages at the points of a set. -/
private def inner (J : Majorant μ) (hL : MeasurableSet L) (κ : ℝ≥0) : Majorant μ :=
  κ • J.restrict (c := (· ∈ L)) (fun _ => hL.mem trivial) (V := fun p => {_x | p}) fun p => .const p

private theorem inner_of_mem {hL : MeasurableSet L} {κ : ℝ≥0} (hx : x ∈ L) (f : M → ℝ≥0∞) :
    (inner J hL κ).toFun f x = κ * J.toFun f x := by
  refine congrArg (fun g => κ * J.toFun g x) (funext fun y => indicator_of_mem ?_ f)
  exact hx

private theorem inner_of_notMem {hL : MeasurableSet L} {κ : ℝ≥0} (hx : x ∉ L) (f : M → ℝ≥0∞) :
    (inner J hL κ).toFun f x = 0 := by
  have h1 : J.toFun (fun _ => 0) x = 0 := by
    simpa using congrFun (J.smul 0 (f := fun _ => 0) measurable_const) x
  refine (congrArg (fun g => κ * J.toFun g x) (funext fun y => indicator_of_notMem ?_ f)).trans
    (by rw [h1, mul_zero])
  exact hx

end Averages

private theorem enorm_formMap (V : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (v : FormSpace) :
    ‖formMap 1 (V : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) v‖ₑ = ‖v‖ₑ :=
  enorm_eq_iff_norm_eq.2 (norm_formMap_one V v)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F F' : QuaternionBundle T}
  {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → FormSpace} (h : F'.IsTurn F U b) {A A' a : M → FormSpace}

omit [I.Boundaryless] in
private theorem IsTurn.carry_add (A a : M → FormSpace) : h.carry (A + a) =
    h.carry A + fun x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a x) :=
  funext fun x => by
    rw [Pi.add_apply, h.carry_apply, h.carry_apply, Pi.add_apply, map_add, add_right_comm]

/-- The defect of a section between two connections. -/
private theorem IsTurn.enorm_deriv_add_sub {f : M → ℍ[ℝ]} (hf : F.IsSmooth f) (y : M) :
    ‖WithLp.toLp 2 fun i => F'.deriv i (fun x => (U x).symm (f x)) y +
      h.carry A y i * (U y).symm (f y) - (U y).symm (f y) * h.carry A' y i‖ₑ =
        ‖WithLp.toLp 2 fun i => F.deriv i f y + A y i * f y - f y * A' y i‖ₑ := by
  rw [← enorm_formMap (U y).symm
    (WithLp.toLp 2 fun i => F.deriv i f y + A y i * f y - f y * A' y i)]
  refine congrArg enorm (PiLp.ext fun i => ?_)
  have h1 := h.covForm_carry A (hf.isDiffAt y) i
  rw [covForm_apply, covForm_apply, Ring.lie_def, Ring.lie_def] at h1
  have h2 : h.carry A y i - h.carry A' y i = (U y).symm (A y i - A' y i) := by
    rw [h.carry_apply, h.carry_apply, PiLp.add_apply, PiLp.add_apply, formMap_one_apply,
      formMap_one_apply, add_sub_add_right_eq_sub, map_sub]
  refine Eq.trans ?_ (formMap_one_apply _ _ i).symm
  calc _ = F'.deriv i (fun x => (U x).symm (f x)) y +
        (h.carry A y i * (U y).symm (f y) - (U y).symm (f y) * h.carry A y i) +
          (U y).symm (f y) * (h.carry A y i - h.carry A' y i) := by
        rw [mul_sub]
        abel_nf
    _ = _ := by
        rw [h1, h2, ← h.symm_mul, ← map_add, mul_sub]
        refine congrArg (U y).symm ?_
        change _ = F.deriv i f y + A y i * f y - f y * A' y i
        abel

/-- The sizes of the connections which correspond. -/
private theorem IsTurn.exists_orderSize_carry_le {L : Set M} (hL : IsCompact L) (m : ℕ) :
    ∃ K D : ℝ≥0, ∀ A, F.IsConnection A → ∀ i ≤ m, ∀ x ∈ L,
      F'.forms.orderSize i (h.carry A) x ≤ K * (F.forms.orderSize i A x + D) := by
  have hb : F'.forms.IsSmooth b :=
    MetricBundle.isSmooth_iff.2 fun _ => h.isBundleMap.isSmoothAt_shift trivial
  choose K hK using h.exists_orderSize_le hL
  obtain ⟨D, hD⟩ := hb.exists_orderSize_le_of_isCompact hL m
  refine ⟨1 + ∑ i ∈ Finset.range (m + 1), K i, D, fun A hA i hi x hx => ?_⟩
  refine (MetricBundle.orderSize_add_le i (h.isConnection_formMap hA).1 hb x).trans ?_
  have h1 : ((K i : ℝ≥0) : ℝ≥0∞) ≤ (1 + ∑ i ∈ Finset.range (m + 1), K i : ℝ≥0) :=
    ENNReal.coe_le_coe.2 ((Finset.single_le_sum (fun _ _ => zero_le)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).trans le_add_self)
  rw [mul_add]
  refine add_le_add ((hK i A hA.1 x hx).trans (mul_le_mul' h1 le_rfl)) ?_
  exact ((MetricBundle.orderSize_le_orderSize hi).trans (hD x hx)).trans
    (le_mul_of_one_le_left' (ENNReal.coe_le_coe.2 le_self_add))

/-- The bound of the averages of the derivatives. -/
private theorem IsTurn.majorant_orderSize_le [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    {J : Majorant μ} {L : Set M}
    (hL : ∀ f g : M → ℝ≥0∞, EqOn f g L → J.toFun f = J.toFun g) {K D B R : ℝ≥0} {x : M} {m : ℕ}
    (hB : J.toFun (fun _ => 1) x ≤ B) (hK : ∀ i ≤ m, ∀ x ∈ L,
      F'.forms.orderSize i (h.carry A) x ≤ K * (F.forms.orderSize i A x + D))
    (hA : F.IsConnection A) (hR : 1 ≤ R)
    (h1 : ∀ i, 1 ≤ i → i ≤ m → J.toFun (F.forms.orderSize i A) x ≤ R ^ i) {i : ℕ} (hi : 1 ≤ i)
    (him : i ≤ m) : J.toFun (F'.forms.orderSize i (h.carry A)) x ≤
      (((1 + K * (1 + D * B)) * R : ℝ≥0) : ℝ≥0∞) ^ i := by
  refine (majorant_le hL (hA.1.continuous_orderSize i).measurable (hK i him) hB).trans
    ((mul_le_mul_right (add_le_add_left (h1 i hi him) _) _).trans ?_)
  norm_cast
  calc K * (R ^ i + D * B) ≤ K * (R ^ i + D * B * R ^ i) := by
        rw [mul_assoc D]
        gcongr
        exact le_mul_of_one_le_right' (one_le_pow₀ hR)
    _ = K * (1 + D * B) * R ^ i := by ring
    _ ≤ (1 + K * (1 + D * B)) ^ i * R ^ i := by
        gcongr
        exact le_add_self.trans (le_self_pow₀ le_self_add (by omega))
    _ = _ := (mul_pow _ _ _).symm

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]

include h in
/-- The averages of one-forms are bounded on the space of sixth powers. -/
private theorem IsTurn.exists_eLpNorm_six_le (P : Perturbation F') {L : Set M} (hL : IsCompact L)
    (hJ : ∀ f g : M → ℝ≥0∞, EqOn f g L → P.majorant.toFun f = P.majorant.toFun g) :
    ∃ N : ℝ≥0, ∀ a, F.IsConnection a → eLpNorm (P.majorant.toFun fun y => ‖a y‖ₑ) 6 T.volume ≤
      N * eLpNorm (F.forms.orderSize 1 a) 2 T.volume := by
  obtain ⟨θ, hθ, hc, hθ1⟩ := T.exists_isBoundedCutoff hL
  obtain ⟨K, hK⟩ := h.exists_orderSize_le hc 1
  obtain ⟨B, hB⟩ := (MetricBundle.isSmooth_trivial.2 hθ.contMDiff).exists_orderSize_le_of_isCompact
    (T := T) (V := ℝ) hc 1
  obtain ⟨C, hC⟩ := F.forms.isParallelPairing_smul.exists_orderSize_le_mul 1 B
  refine ⟨P.bound * (K * C), fun a ha => ?_⟩
  have h1 : F.IsConnection fun x => θ x • a x := ha.smul hθ.contMDiff
  have h2 : P.majorant.toFun (fun y => ‖a y‖ₑ) = P.majorant.toFun fun y =>
      ‖formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (θ y • a y)‖ₑ := hJ _ _ fun y hy => by
    rw [enorm_formMap, (hθ1 y hy).self_of_nhds, one_smul]
  rw [h2, ENNReal.coe_mul, mul_assoc]
  refine (P.eLpNorm_six_le (h.isConnection_formMap h1)).trans (mul_le_mul_right ?_ _)
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := K * C)
    (g := F.forms.orderSize 1 a) (ae_of_all _ fun x => ?_) 2).trans_eq (ENNReal.smul_def _ _)
  by_cases hx : x ∈ tsupport θ
  · refine (hK _ h1.1 x hx).trans ?_
    rw [ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul_right (hC θ a x (MetricBundle.isSmooth_trivial.2 hθ.contMDiff) ha.1
      (hB x hx)) _
  · refine (MetricBundle.orderSize_eq_zero_of_notMem_tsupport 1
      (notMem_tsupport_iff_eventuallyEq.2 ?_)).trans_le zero_le
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
    rw [hy, Pi.zero_apply, zero_smul, map_zero, Pi.zero_apply]

omit [T2Space M] in
include h in
/-- The error of a section which intertwines two connections. -/
private theorem IsTurn.enorm_mul_sub_le {P : Perturbation F'} {f : M → ℍ[ℝ]}
    (hA : F.IsConnection A) (hA' : F.IsConnection A') (hf : F.IsSmooth f) (x : M) :
    ‖WithLp.toLp 2 fun i =>
      f x * formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (P.toFun (h.carry A') x) i -
        formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (P.toFun (h.carry A) x) i * f x‖ₑ ≤
      P.majorant.toFun (fun y => ‖WithLp.toLp 2 fun i =>
        F.deriv i f y + A y i * f y - f y * A' y i‖ₑ) x := by
  have h1 := P.enorm_mul_sub_le x (h.isConnection_carry.2 hA) (h.isConnection_carry.2 hA')
    (f := fun x => (U x).symm (f x)) (MetricBundle.isSmooth_iff.2 fun x =>
      h.isBundleMap.isSmoothAt_comp trivial (hf.isSmoothAt x))
  rw [← enorm_formMap (U x)] at h1
  refine le_trans (le_of_eq (congrArg enorm (PiLp.ext fun i => ?_))) (h1.trans_eq ?_)
  · simp [formMap_one_apply, h.isBundleMap.map_mul]
  · exact congrFun (congrArg P.majorant.toFun (funext fun y => h.enorm_deriv_add_sub hf y)) x

/-- The averages of the perturbation `P` are taken over the compact set `L`, and those of constants
are bounded. -/
private structure IsBounded (P : Perturbation F') (L : Set M) (B : ℝ≥0) : Prop where
  isCompact : IsCompact L
  support_subset : P.support ⊆ L
  majorant_congr {f g : M → ℝ≥0∞} : EqOn f g L → P.majorant.toFun f = P.majorant.toFun g
  majorant_one_le (x : M) : P.majorant.toFun (fun _ => 1) x ≤ B

namespace IsBounded

variable {P : Perturbation F'} {L : Set M} {B : ℝ≥0} (hP : IsBounded P L B) {x : M}
include hP

omit [I.Boundaryless] [T2Space M] in
private theorem toFun_eq_zero (A : M → FormSpace) (hx : x ∉ L) : P.toFun A x = 0 :=
  P.eq_zero fun h => hx (hP.support_subset h)

private theorem deriv_eq_zero (hA : F'.IsConnection A) (ha : F'.IsConnection a) (hx : x ∉ L) :
    P.deriv A a x = 0 :=
  P.deriv_eq_zero_of_isOpen hA ha hP.isCompact.isClosed.isOpen_compl
    (fun B _ _ hy => hP.toFun_eq_zero B hy) hx

omit [I.Boundaryless] in
/-- Where the terms vanish. -/
private theorem notMem_tsupport {s : M → FormSpace} (hs : ∀ x ∉ L, s x = 0) (hx : x ∉ L) :
    x ∉ tsupport fun x => formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (s x) := by
  refine notMem_tsupport_iff_eventuallyEq.2 ?_
  filter_upwards [hP.isCompact.isClosed.isOpen_compl.mem_nhds hx] with y hy
  rw [hs y hy, map_zero, Pi.zero_apply]

include h

/-- The derivatives of the terms. -/
private theorem exists_orderSize_le (m : ℕ) : ∃ C : ℝ≥0, ∀ (A : M → FormSpace) (x : M) (R : ℝ≥0),
    F.IsConnection A → 1 ≤ R →
    (∀ i, 1 ≤ i → i ≤ m → x ∈ L → P.majorant.toFun (F.forms.orderSize i A) x ≤ R ^ i) →
      F.values.orderSize m
        (fun x => formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (P.toFun (h.carry A) x)) x ≤ C * R ^ m := by
  obtain ⟨C, hC⟩ := P.orderSize_le m
  obtain ⟨K, D, hKD⟩ := h.exists_orderSize_carry_le hP.isCompact m
  obtain ⟨V, hV⟩ := h.symm.exists_orderSize_values_le hP.isCompact m
  refine ⟨V * (C * (1 + K * (1 + D * B)) ^ m), fun A x R hA hR h1 => ?_⟩
  by_cases hx : x ∈ L
  · have h2 := hC _ x ((1 + K * (1 + D * B)) * R) (h.isConnection_carry.2 hA)
      (one_le_mul le_self_add hR) fun i hi him => h.majorant_orderSize_le
        (fun _ _ => hP.majorant_congr) (hP.majorant_one_le x) (hKD A hA) hA hR
          (fun i hi him => h1 i hi him hx) hi him
    refine ((hV _ (P.isSmooth (h.isConnection_carry.2 hA)) x hx).trans
      (mul_le_mul_right h2 _)).trans_eq ?_
    rw [ENNReal.coe_mul _ R, mul_pow]
    push_cast
    ring
  · rw [MetricBundle.orderSize_eq_zero_of_notMem_tsupport m
      (hP.notMem_tsupport (fun x hx => hP.toFun_eq_zero _ hx) hx)]
    exact zero_le

/-- The derivatives of the derivative. -/
private theorem exists_orderSize_deriv_le (m : ℕ) : ∃ C : ℝ≥0, ∀ (A a : M → FormSpace) (x : M)
    (R b : ℝ≥0), F.IsConnection A → F.IsConnection a → 1 ≤ R →
    (∀ i, 1 ≤ i → i ≤ m → x ∈ L → P.majorant.toFun (F.forms.orderSize i A) x ≤ R ^ i) →
    (∀ i ≤ m, x ∈ L → P.majorant.toFun (F.forms.orderSize i a) x ≤ b * R ^ i) →
      F.values.orderSize m (fun x => formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (P.deriv (h.carry A)
        (fun y => formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a y)) x)) x ≤ C * b * R ^ m := by
  obtain ⟨C, hC⟩ := P.orderSize_deriv_le m
  obtain ⟨K, D, hKD⟩ := h.exists_orderSize_carry_le hP.isCompact m
  obtain ⟨V, hV⟩ := h.symm.exists_orderSize_values_le hP.isCompact m
  choose K' hK' using h.exists_orderSize_le hP.isCompact
  let W := ∑ i ∈ Finset.range (m + 1), K' i
  refine ⟨V * (C * W * (1 + K * (1 + D * B)) ^ m), fun A a x R b hA ha hR h1 h1' => ?_⟩
  have hA' := h.isConnection_carry.2 hA
  have ha' := h.isConnection_formMap ha
  by_cases hx : x ∈ L
  · have h2 := hC _ _ x ((1 + K * (1 + D * B)) * R) (W * b) hA' ha' (one_le_mul le_self_add hR)
      (fun i hi him => h.majorant_orderSize_le (fun _ _ => hP.majorant_congr) (hP.majorant_one_le x)
        (hKD A hA) hA hR (fun i hi him => h1 i hi him hx) hi him) fun i him => by
      refine (majorant_le (K := K' i) (D := 0) (fun _ _ => hP.majorant_congr)
        (ha.1.continuous_orderSize i).measurable (fun y hy => ?_) (hP.majorant_one_le x)).trans ?_
      · simpa using hK' i a ha.1 y hy
      · rw [ENNReal.coe_zero, zero_mul, add_zero, ENNReal.coe_mul, mul_assoc]
        refine mul_le_mul' (ENNReal.coe_le_coe.2 (Finset.single_le_sum (fun _ _ => zero_le)
          (Finset.mem_range.2 (Nat.lt_succ_of_le him)))) ((h1' i him hx).trans
            (mul_le_mul_right (pow_le_pow_left' ?_ i) _))
        exact ENNReal.coe_le_coe.2 (le_mul_of_one_le_left' le_self_add)
    refine ((hV _ (P.isSmooth_deriv hA' ha') x hx).trans (mul_le_mul_right h2 _)).trans_eq ?_
    rw [ENNReal.coe_mul _ R, mul_pow]
    push_cast
    ring
  · rw [MetricBundle.orderSize_eq_zero_of_notMem_tsupport m
      (hP.notMem_tsupport (fun x hx => hP.deriv_eq_zero hA' ha' hx) hx)]
    exact zero_le

/-- **The perturbation for the other bundle.** -/
private theorem exists_isInside : ∃ Q : Perturbation F, Q.IsInside L ∧ Q.support = P.support ∧
    ∀ A x, Q.toFun A x = formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (P.toFun (h.carry A) x) := by
  have hL := hP.isCompact
  have hc {A : M → FormSpace} (hA : F.IsConnection A) : F'.IsConnection (h.carry A) :=
    h.isConnection_carry.2 hA
  have hf {a : M → FormSpace} (ha : F.IsConnection a) :
      F'.IsConnection fun x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a x) :=
    h.isConnection_formMap ha
  have hv {s : M → FormSpace} (hs : F'.values.IsSmooth s) :
      F.values.IsSmooth fun x => formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (s x) :=
    h.symm.isSmooth_values hs
  obtain ⟨K, D, hKD⟩ := h.exists_orderSize_carry_le hL 1
  obtain ⟨K', hK'⟩ := h.exists_orderSize_le hL 1
  obtain ⟨V, hV⟩ : ∃ V : ℝ≥0, ∀ s, F'.values.IsSmooth s → ∀ x ∈ L, F.values.orderSize 1
      (fun x => formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (s x)) x ≤ V * F'.values.orderSize 1 s x :=
    h.symm.exists_orderSize_values_le hL 1
  obtain ⟨N, hN⟩ := h.exists_eLpNorm_six_le P hL fun _ _ => hP.majorant_congr
  let κ : ℝ≥0 := 1 + V * (1 + K' + K * D * B + K)
  let J : Majorant T.volume := inner P.majorant hL.isClosed.measurableSet κ
  have hκ {x : M} (hx : x ∈ L) (f : M → ℝ≥0∞) : P.majorant.toFun f x ≤ J.toFun f x := by
    rw [inner_of_mem hx]
    exact le_mul_of_one_le_left' (ENNReal.coe_le_coe.2 le_self_add)
  have hJ {f g : M → ℝ≥0∞} (hfg : EqOn f g L) : J.toFun f = J.toFun g := funext fun x => by
    by_cases hx : x ∈ L
    · rw [inner_of_mem hx, inner_of_mem hx, hP.majorant_congr hfg]
    · rw [inner_of_notMem hx, inner_of_notMem hx]
  have hg {s : M → FormSpace} (hs : F'.values.IsSmooth s) {x : M} (hx : x ∈ L) :
      ‖F.values.gradient (fun x => formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (s x)) x‖ₑ ≤
        V * (‖s x‖ₑ + ‖F'.values.gradient s x‖ₑ) := le_add_self.trans (hV s hs x hx)
  -- the averages of the derivatives of first order
  have hA1 {A : M → FormSpace} (hA : F.IsConnection A) (x : M) :
      P.majorant.toFun (F'.forms.orderSize 1 (h.carry A)) x ≤
        K * (P.majorant.toFun (F.forms.orderSize 1 A) x + D * B) :=
    majorant_le (fun _ _ => hP.majorant_congr) (hA.1.continuous_orderSize 1).measurable
      (hKD A hA 1 le_rfl) (hP.majorant_one_le x)
  have ha1 {a : M → FormSpace} (ha : F.IsConnection a) (x : M) :
      P.majorant.toFun (F'.forms.orderSize 1
        fun x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a x)) x ≤
        K' * P.majorant.toFun (F.forms.orderSize 1 a) x := by
    simpa using majorant_le (D := 0) (fun _ _ => hP.majorant_congr)
      (ha.1.continuous_orderSize 1).measurable (fun y hy => by simpa using hK' a ha.1 y hy)
        (hP.majorant_one_le x)
  have e1 {A : M → FormSpace} (x : M) (hA : F.IsConnection A) : ‖F.values.gradient
      (fun x => formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (P.toFun (h.carry A) x)) x‖ₑ ≤
        (P.bound + V * (2 * P.bound + K * D * B) + κ * N : ℝ≥0) +
          J.toFun (F.forms.orderSize 1 A) x := by
    by_cases hx : x ∈ L
    swap
    · rw [F.values.gradient_eq_zero_of_notMem_tsupport
        (hP.notMem_tsupport (fun x hx => hP.toFun_eq_zero _ hx) hx), enorm_zero]
      exact zero_le
    refine (hg (P.isSmooth (hc hA)) hx).trans ((mul_le_mul_right (add_le_add (P.enorm_le x (hc hA))
      ((P.enorm_gradient_le x (hc hA)).trans (add_le_add le_rfl (hA1 hA x)))) _).trans ?_)
    rw [inner_of_mem hx]
    generalize P.majorant.toFun (F.forms.orderSize 1 A) x = w
    refine (le_self_add (b := P.bound + κ * N + (1 + V * (1 + K' + K * D * B)) * w)).trans_eq ?_
    push_cast [κ]
    ring
  have e2 {A a : M → FormSpace} (x : M) (hA : F.IsConnection A) (ha : F.IsConnection a) :
      ‖F.values.gradient (fun x => formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (P.deriv (h.carry A)
        (fun y => formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a y)) x)) x‖ₑ ≤
          J.toFun (F.forms.orderSize 1 a) x +
            J.toFun (F.forms.orderSize 1 A) x * J.toFun (fun y => ‖a y‖ₑ) x := by
    by_cases hx : x ∈ L
    swap
    · rw [F.values.gradient_eq_zero_of_notMem_tsupport
        (hP.notMem_tsupport (fun x hx => hP.deriv_eq_zero (hc hA) (hf ha) hx) hx), enorm_zero]
      exact zero_le
    have h1 := P.enorm_deriv_le x (hc hA) (hf ha)
    have h2 := P.enorm_gradient_deriv_le x (hc hA) (hf ha)
    simp only [enorm_formMap] at h1 h2
    refine (hg (P.isSmooth_deriv (hc hA) (hf ha)) hx).trans ((mul_le_mul_right (add_le_add h1
      (h2.trans (add_le_add (ha1 ha x) (mul_le_mul_left (hA1 hA x) _)))) _).trans ?_)
    have h3 : P.majorant.toFun (fun y => ‖a y‖ₑ) x ≤ P.majorant.toFun (F.forms.orderSize 1 a) x :=
      P.majorant.mono (fun y => F.forms.enorm_le_orderSize 1 a y) x
    simp only [J, inner_of_mem hx]
    generalize P.majorant.toFun (F.forms.orderSize 1 A) x = w
    generalize P.majorant.toFun (F.forms.orderSize 1 a) x = v at h3 ⊢
    generalize P.majorant.toFun (fun y => ‖a y‖ₑ) x = u at h3 ⊢
    calc _ = V * (1 + K * D * B) * u + V * K' * v + V * K * (w * u) := by ring
      _ ≤ V * (1 + K * D * B) * v + V * K' * v + V * K * (w * u) := by gcongr
      _ ≤ κ * v + κ * w * (κ * u) := by
        refine (le_self_add (b := (1 + V * K) * v + (1 + V * (1 + K' + K * D * B) +
          κ * (V * (1 + K' + K * D * B + K))) * (w * u))).trans_eq ?_
        push_cast [κ]
        ring
  refine ⟨{
    toFun := fun A x => formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (P.toFun (h.carry A) x)
    deriv := fun A a x => formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (P.deriv (h.carry A)
      (fun y => formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a y)) x)
    majorant := J
    bound := P.bound + V * (2 * P.bound + K * D * B) + κ * N
    support := P.support
    isSmooth := fun hA => hv (P.isSmooth (hc hA))
    apply_zero := fun x hA => by rw [formMap_one_apply, P.apply_zero x (hc hA), map_zero]
    re_eq_zero := fun x i hA => by
      rw [formMap_one_apply, re_apply_of_map_mul (h.isBundleMap.map_mul x),
        P.re_eq_zero x i (hc hA)]
    eq_zero := fun hx => by rw [P.eq_zero hx, map_zero]
    enorm_mul_sub_le := fun x hA hA' hf' => by
      by_cases hx : x ∈ L
      · exact (h.enorm_mul_sub_le hA hA' hf' x).trans (hκ hx _)
      · refine (enorm_eq_zero.2 (PiLp.ext fun i => ?_)).trans_le zero_le
        simp [hP.toFun_eq_zero _ hx]
    enorm_le := fun x hA => (enorm_formMap _ _).trans_le ((P.enorm_le x (hc hA)).trans
      (ENNReal.coe_le_coe.2 (le_self_add.trans le_self_add)))
    enorm_gradient_le := e1
    isSmooth_deriv := fun hA ha => hv (P.isSmooth_deriv (hc hA) (hf ha))
    deriv_add := fun {A a b} hA ha hb => funext fun x => by
      refine (congrArg (formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) ?_).trans (map_add _ _ _)
      refine Eq.trans ?_ (congrFun (P.deriv_add (hc hA) (hf ha) (hf hb)) x)
      exact congrArg (P.deriv _ · x) (funext fun y => map_add _ _ _)
    deriv_smul := fun {A a} c hA ha => funext fun x => by
      refine (congrArg (formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) ?_).trans
        (ContinuousLinearMap.map_smul (formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) c _)
      refine Eq.trans ?_ (congrFun (P.deriv_smul c (hc hA) (hf ha)) x)
      exact congrArg (P.deriv _ · x) (funext fun y =>
        ContinuousLinearMap.map_smul (formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) c _)
    enorm_deriv_le := fun {A a} x hA ha => by
      by_cases hx : x ∈ L
      · have h1 := P.enorm_deriv_le x (hc hA) (hf ha)
        simp only [enorm_formMap] at h1 ⊢
        exact h1.trans (hκ hx _)
      · rw [hP.deriv_eq_zero (hc hA) (hf ha) hx]
        simp
    enorm_sub_le := fun {A a} x hA ha => by
      by_cases hx : x ∈ L
      · have h1 := P.enorm_sub_le x (hc hA) (hf ha)
        rw [← h.carry_add] at h1
        simp only [enorm_formMap, ← map_sub] at h1 ⊢
        exact h1.trans (pow_le_pow_left' (hκ hx _) 2)
      · rw [hP.toFun_eq_zero _ hx, hP.toFun_eq_zero _ hx, hP.deriv_eq_zero (hc hA) (hf ha) hx]
        simp
    enorm_deriv_sub_le := fun {A a b} x hA ha hb => by
      by_cases hx : x ∈ L
      · have h1 := P.enorm_deriv_sub_le x (hc hA) (hf ha) (hf hb)
        rw [← h.carry_add] at h1
        simp only [enorm_formMap, ← map_sub] at h1 ⊢
        exact h1.trans (mul_le_mul' (hκ hx _) (hκ hx _))
      · rw [hP.deriv_eq_zero (hc (hA.add hb)) (hf ha) hx, hP.deriv_eq_zero (hc hA) (hf ha) hx]
        simp
    enorm_gradient_deriv_le := e2
    enorm_secondDifference_le := fun {A a b d} x hA ha hb hd => by
      by_cases hx : x ∈ L
      · have h1 := P.enorm_secondDifference_le x (hc hA) (hf ha) (hf hb) (hf hd)
        rw [← h.carry_add, ← h.carry_add, ← h.carry_add] at h1
        simp only [enorm_formMap, ← map_sub, ← map_add] at h1 ⊢
        exact h1.trans (mul_le_mul' (mul_le_mul' (hκ hx _) (hκ hx _)) (hκ hx _))
      · rw [hP.deriv_eq_zero (hc ((hA.add hb).add hd)) (hf ha) hx,
          hP.deriv_eq_zero (hc (hA.add hb)) (hf ha) hx,
          hP.deriv_eq_zero (hc (hA.add hd)) (hf ha) hx, hP.deriv_eq_zero (hc hA) (hf ha) hx]
        simp
    exists_isCompact := fun _ => ⟨L, hL, fun _ _ hfg x _ => congrFun (hJ hfg) x⟩
    eLpNorm_six_le := fun {a} ha => by
      refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := κ)
        (g := P.majorant.toFun fun y => ‖a y‖ₑ) (ae_of_all _ fun x => ?_) 6).trans ?_
      · by_cases hx : x ∈ L
        · exact (inner_of_mem hx _).le
        · exact (inner_of_notMem hx _).trans_le zero_le
      · rw [ENNReal.smul_def, smul_eq_mul]
        refine (mul_le_mul_right (hN a ha) _).trans ?_
        rw [← mul_assoc, ← ENNReal.coe_mul]
        exact mul_le_mul_left (ENNReal.coe_le_coe.2 le_add_self) _
    orderSize_le := fun m => by
      obtain ⟨C, hC⟩ := hP.exists_orderSize_le h m
      exact ⟨C, fun A x R hA hR h1 => hC A x R hA hR fun i hi him hx =>
        (hκ hx _).trans (h1 i hi him)⟩
    orderSize_deriv_le := fun m => by
      obtain ⟨C, hC⟩ := hP.exists_orderSize_deriv_le h m
      exact ⟨C, fun A a x R b hA ha hR h1 h2 => hC A a x R b hA ha hR
        (fun i hi him hx => (hκ hx _).trans (h1 i hi him))
          fun i him hx => (hκ hx _).trans (h2 i him)⟩ }, ⟨hP.support_subset, hJ, fun f _ hx =>
      inner_of_notMem (hL := hL.isClosed.measurableSet) hx f⟩, rfl, fun _ _ => rfl⟩

end IsBounded

/-- **Perturbations in a compact part** for isomorphic bundles: the values of both perturbations at
connections which correspond are the same up to the isomorphism. -/
theorem IsTurn.exists_isInside {P' : Perturbation F'} (hP' : P'.HasCompactDomain) {K : Set M}
    (hK : IsCompact K) (hPK : P'.support ⊆ K) :
    ∃ (P : Perturbation F) (L : Set M), IsCompact L ∧ P.IsInside L ∧ P.support = P'.support ∧
      ∀ A, F.IsConnection A → ∀ x, P'.toFun (h.carry A) x =
        formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (P.toFun A x) := by
  obtain ⟨P₁, h1, -, h3, ⟨L, hL, hJ⟩, B, hB⟩ := hP'.exists_majorant_one_le
  have hP : IsBounded P₁ (K ∪ L) B := ⟨hK.union hL, (h3.trans_subset hPK).trans subset_union_left,
    fun hfg => hJ _ _ (hfg.mono subset_union_right), hB⟩
  obtain ⟨P, h4, h5, h6⟩ := hP.exists_isInside h
  refine ⟨P, K ∪ L, hP.isCompact, h4, h5.trans h3, fun A _ x => PiLp.ext fun i => ?_⟩
  rw [formMap_one_apply, h6, formMap_one_apply, LinearIsometryEquiv.symm_apply_apply, h1]

end FurtherProofs.Orbifold.QuaternionBundle
