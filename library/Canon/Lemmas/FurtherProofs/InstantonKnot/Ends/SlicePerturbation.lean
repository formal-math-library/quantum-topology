/-
Slice terms as perturbations of the equation of anti-self-duality over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CylinderEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceMajorant
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SliceForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.TimeWeight

/-!
# Slice terms as perturbations

A perturbation of the Chern-Simons function on a closed three-manifold adds its gradient to the
equation of anti-self-duality over the cylinder.  With a function of the time as a weight this is a
perturbation of the equation on the four-manifold.

## Main definition

* `FurtherProofs.InstantonKnot.SliceTerm.perturbation S φ hφ hφ'`: the perturbation.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.enorm_toFun_add_sub_sub_le`: the remainder of the
  gradient.
* `FurtherProofs.InstantonKnot.SliceTerm.hasCompactDomain_perturbation`: weights of compact
  support.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace Majorant)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Spread

variable {N : Type*} {φ : ℝ → ℝ} {b c : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The forms `b t` on the slices with the weight `φ`, as values of the deformation operator. -/
private def spread (φ : ℝ → ℝ) (b : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (p : ℝ × N) : FormSpace :=
  φ p.1 • headForm 3 ℍ[ℝ] (b p.1 p.2)

private theorem spread_zero (p : ℝ × N) : spread φ b p 0 = 0 :=
  (PiLp.smul_apply _ _ _ _).trans (smul_zero _)

private theorem spread_succ (p : ℝ × N) (i : Fin 3) :
    spread φ b p i.succ = φ p.1 • b p.1 p.2 i := rfl

private theorem spread_eq_zero {p : ℝ × N} (hp : p.1 ∉ tsupport φ) : spread φ b p = 0 := by
  rw [spread, image_eq_zero_of_notMem_tsupport hp, zero_smul]

private theorem spread_sub (p : ℝ × N) :
    spread φ b p - spread φ c p = spread φ (fun t y => b t y - c t y) p := by
  rw [spread, spread, ← smul_sub, ← map_sub, spread]

private theorem spread_add (p : ℝ × N) :
    spread φ b p + spread φ c p = spread φ (fun t y => b t y + c t y) p := by
  rw [spread, spread, ← smul_add, ← map_add, spread]

private theorem mul_spread_sub (f : ℝ × N → ℍ[ℝ]) (p : ℝ × N) :
    (WithLp.toLp 2 fun i => f p * spread φ b p i - spread φ c p i * f p) =
      spread φ (fun t y => WithLp.toLp 2 fun i => f (t, y) * b t y i - c t y i * f (t, y)) p := by
  refine PiLp.ext fun i => Fin.cases ?_ (fun i => ?_) i
  · rw [PiLp.toLp_apply, spread_zero, spread_zero, spread_zero, mul_zero, zero_mul, sub_zero]
  · rw [PiLp.toLp_apply, spread_succ, spread_succ, spread_succ, mul_smul_comm, smul_mul_assoc,
      ← smul_sub]

private theorem enorm_spread (p : ℝ × N) : ‖spread φ b p‖ₑ = ‖φ p.1‖ₑ * ‖b p.1 p.2‖ₑ := by
  rw [spread, enorm_smul, ← ofReal_norm (headForm _ _ _), norm_headForm, ofReal_norm]

private theorem enorm_timeSlice_le (a : ℝ × N → FormSpace) (p : ℝ × N) :
    ‖timeSlice a p.1 p.2‖ₑ ≤ ‖a p‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_tailForm_le (a p))

private theorem notMem_tsupport_spread [TopologicalSpace N] {p : ℝ × N} (hp : p.1 ∉ tsupport φ) :
    p ∉ tsupport (spread φ b) := fun h => hp <|
  closure_minimal (t := Prod.fst ⁻¹' tsupport φ)
    (fun q (hq : spread φ b q ≠ 0) => by_contra fun h => hq (spread_eq_zero h))
      ((isClosed_tsupport φ).preimage continuous_fst) h

end Spread

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {φ : ℝ → ℝ}

private theorem enorm_gradient_le_orderSize {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : MetricBundle T.cylinder V} (f : ℝ × N → V)
    (p : ℝ × N) : ‖G.gradient f p‖ₑ ≤ G.orderSize 1 f p := by
  rw [MetricBundle.orderSize_succ]
  exact le_add_self

section Slice

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] (S : SliceTerm F)

namespace SliceTerm

/-- **The second order remainder** of the gradient. -/
theorem enorm_toFun_add_sub_sub_le {A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A)
    (ha : F.IsConnection a) (x : N) : ‖S.toFun (A + a) x - S.toFun A x - S.deriv A a x‖ₑ ≤
      S.majorant.toFun (fun y => ‖a y‖ₑ) x ^ 2 := by
  set K := S.majorant.toFun (fun y => ‖a y‖ₑ) x
  rcases eq_or_ne K ⊤ with hK | hK
  · simp [hK]
  have h1 (s : ℝ) : HasDerivAt (fun s : ℝ => S.toFun (A + s • a) x - s • S.deriv A a x)
      (S.deriv (A + s • a) a x - S.deriv A a x) s := by
    have h2 := S.hasDerivAt s x (hA.line ha)
    have h3 : (fun y => _root_.deriv (fun s : ℝ => (A + s • a) y) s) = a := funext fun y =>
      (((hasDerivAt_id s).smul_const (a y)).const_add (A y)).deriv.trans (one_smul ℝ _)
    rw [h3] at h2
    exact (h2.sub ((hasDerivAt_id s).smul_const (S.deriv A a x))).congr_deriv (by simp)
  have h4 := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := (K ^ 2).toReal)
    (fun s _ => (h1 s).hasDerivWithinAt) fun s hs => by
      rw [← toReal_enorm]
      refine ENNReal.toReal_mono (by simp [hK]) ((S.enorm_deriv_sub_le x hA ha
        (ha.const_smul s)).trans ?_)
      rw [sq]
      refine mul_le_mul' (S.majorant.mono (fun y => ?_) x) le_rfl
      rw [Pi.smul_apply, enorm_smul]
      refine mul_le_of_le_one_left' ?_
      rw [Real.enorm_of_nonneg hs.1]
      exact ENNReal.ofReal_le_one.2 hs.2.le
  rw [← ENNReal.ofReal_toReal (ENNReal.pow_ne_top hK), ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (congrArg norm ?_)) h4)
  simp only [one_smul, zero_smul, add_zero, sub_zero]
  abel

/-- The averages of continuous functions are finite. -/
private theorem majorant_ne_top [CompactSpace N] {g : N → ℝ} (hg : Continuous g) {u : N → ℝ≥0∞}
    (h : ∀ y, u y ≤ ENNReal.ofReal (g y)) (x : N) : S.majorant.toFun u x ≠ ⊤ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have h1 : S.majorant.toFun u x ≤ C.toNNReal * S.majorant.toFun (fun _ => 1) x := by
    rw [← congrFun (S.majorant.smul C.toNNReal measurable_const) x]
    refine S.majorant.mono (fun y => ?_) x
    rw [mul_one]
    exact (h y).trans (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC y (mem_univ y))))
  exact (h1.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
    ((S.majorant_one_le x).trans_lt ENNReal.coe_lt_top))).ne

private theorem majorant_orderSize_one_ne_top [CompactSpace N]
    {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnectionPath A) (t : ℝ) (x : N) :
    S.majorant.toFun (fun y => F.forms.cylinder.orderSize 1 (fun p => A p.1 p.2) (t, y)) x ≠ ⊤ := by
  have h1 := hA.isSmooth.continuous_norm
  have h2 := (MetricBundle.isSmooth_gradient hA.isSmooth).continuous_norm
  refine S.majorant_ne_top ((h1.add h2).comp (Continuous.prodMk_right t)) (fun y => ?_) x
  rw [MetricBundle.orderSize_succ, MetricBundle.orderSize_zero, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact le_rfl

end SliceTerm

end Slice

variable [BoundarylessManifold I N]

private theorem isParallel_headForm_values (F : QuaternionBundle T) :
    IsParallel F.forms.cylinder F.cylinder.values (headForm 3 ℍ[ℝ]) :=
  F.toMetricBundle.cylinder_values ▸ F.toMetricBundle.isParallel_headForm

private theorem isSmooth_spread (hφ : ContDiff ℝ ∞ φ) {b : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hb : F.IsConnectionPath b) : F.cylinder.values.IsSmooth (spread φ b) :=
  ((isParallel_headForm_values F).isSmooth hb.isSmooth).smul (hφ.contMDiff.comp contMDiff_fst)

private theorem exists_orderSize_spread_le (F : QuaternionBundle T) (hφ : ContDiff ℝ ∞ φ)
    (hφ' : ∀ k, ∃ C, ∀ t, |iteratedDeriv k φ t| ≤ C) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ b, F.IsConnectionPath b → ∀ p, F.cylinder.values.orderSize m (spread φ b) p ≤
      C * F.forms.cylinder.orderSize m (fun p => b p.1 p.2) p := by
  obtain ⟨C, hC⟩ := T.exists_orderSize_smul_le m hφ hφ'
  refine ⟨C, fun b hb p => (hC _ F.cylinder.values _
    ((isParallel_headForm_values F).isSmooth hb.isSmooth) p).trans (mul_le_mul' le_rfl ?_)⟩
  exact (isParallel_headForm_values F).orderSize_le (fun v => (norm_headForm v).le) m hb.isSmooth p

private theorem orderSize_timeSlice_le {a : ℝ × N → FormSpace} (ha : F.cylinder.IsConnection a)
    (m : ℕ) (p : ℝ × N) : F.forms.cylinder.orderSize m (fun p => timeSlice a p.1 p.2) p ≤
      F.cylinder.forms.orderSize m a p :=
  F.toMetricBundle.isParallel_tailForm.orderSize_le norm_tailForm_le m ha.1 p

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]

/-- Averages at the points of a set. -/
def _root_.FurtherProofs.PropertyP.Majorant.indicator {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (J : Majorant μ) {s : Set X} (hs : MeasurableSet s) : Majorant μ where
  toFun f := s.indicator (J.toFun f)
  bound := J.bound
  mono h _ := indicator_le_indicator (J.mono h _)
  add_le hf hg := by
    rw [← indicator_add']
    exact fun _ => indicator_le_indicator (J.add_le hf hg _)
  smul c f hf := by
    rw [J.smul c hf]
    exact funext fun x => indicator_const_mul _ _ _ _
  measurable hf := (J.measurable hf).indicator hs
  eLpNorm_le {f p} hf hp := (eLpNorm_indicator_le _).trans (J.eLpNorm_le hf hp)

namespace SliceTerm

variable (S : SliceTerm F)

private theorem enorm_mul_sub_slice_le {A B : ℝ × N → FormSpace} {f : ℝ × N → ℍ[ℝ]}
    (hA : F.cylinder.IsConnection A) (hB : F.cylinder.IsConnection B) (hf : F.cylinder.IsSmooth f)
    (p : ℝ × N) : ‖WithLp.toLp 2 fun i => f p * S.toFun (timeSlice B p.1) p.2 i -
        S.toFun (timeSlice A p.1) p.2 i * f p‖ₑ ≤
      S.majorant.toFun (fun y => ‖WithLp.toLp 2 fun i => F.cylinder.deriv i f (p.1, y) +
        A (p.1, y) i * f (p.1, y) - f (p.1, y) * B (p.1, y) i‖ₑ) p.2 := by
  refine (S.enorm_mul_sub_le p.2 (hA.isConnectionPath_timeSlice.isConnection _)
    (hB.isConnectionPath_timeSlice.isConnection _) (hf.slice p.1)).trans
      (S.majorant.mono (fun y => ?_) p.2)
  refine le_trans (le_of_eq (congrArg enorm ?_)) (enorm_timeSlice_le (fun q =>
    WithLp.toLp 2 fun i => F.cylinder.deriv i f q + A q i * f q - f q * B q i) (p.1, y))
  refine PiLp.ext fun i => ?_
  have h := MetricBundle.cylinder_deriv_succ (hf.isDiffAt (p.1, y)) i
  exact congrArg (· + _ - _) h.symm

variable (hφ : ContDiff ℝ ∞ φ) (hφ' : ∀ k, ∃ C, ∀ t, |iteratedDeriv k φ t| ≤ C)
include hφ hφ'

private theorem exists_enorm_gradient_le : ∃ K : ℝ≥0, ∀ A, F.IsConnectionPath A → ∀ t x,
    ‖F.cylinder.values.gradient (spread φ fun t => S.toFun (A t)) (t, x)‖ₑ ≤
      K + K * S.majorant.toFun
        (fun y => F.forms.cylinder.orderSize 1 (fun p => A p.1 p.2) (t, y)) x := by
  obtain ⟨C, hC⟩ := exists_orderSize_spread_le F hφ hφ' 1
  obtain ⟨D, hD⟩ := S.orderSize_le 1
  refine ⟨max 1 (C * D), fun A hA t x => ?_⟩
  set J := S.majorant.toFun (fun y => F.forms.cylinder.orderSize 1 (fun p => A p.1 p.2) (t, y)) x
  rcases eq_or_ne J ⊤ with hJ | hJ
  · rw [hJ, ENNReal.mul_top (by simp), add_top]
    exact le_top
  have h1 := hD A t x (max 1 J.toNNReal) hA (le_max_left _ _) fun i h1 h2 => by
    obtain rfl := le_antisymm h2 h1
    rw [pow_one, ENNReal.coe_max, ENNReal.coe_toNNReal hJ]
    exact le_max_right _ _
  refine (enorm_gradient_le_orderSize _ _).trans ((hC _ (S.isConnectionPath hA) (t, x)).trans
    ((mul_le_mul' le_rfl h1).trans ?_))
  rw [pow_one, ENNReal.coe_max, ENNReal.coe_toNNReal hJ, ← mul_assoc, ← ENNReal.coe_mul,
    ← mul_one_add]
  exact mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_right _ _)) (max_le le_self_add le_add_self)

private theorem exists_enorm_gradient_deriv_le [CompactSpace N] : ∃ K : ℝ≥0, ∀ A a,
    F.IsConnectionPath A → F.IsConnectionPath a → ∀ t x,
    ‖F.cylinder.values.gradient (spread φ fun t => S.deriv (A t) (a t)) (t, x)‖ₑ ≤
      K * (S.majorant.toFun
          (fun y => F.forms.cylinder.orderSize 1 (fun p => a p.1 p.2) (t, y)) x +
        S.majorant.toFun
          (fun y => F.forms.cylinder.orderSize 1 (fun p => A p.1 p.2) (t, y)) x *
            S.majorant.toFun (fun y => ‖a t y‖ₑ) x) := by
  obtain ⟨C, hC⟩ := exists_orderSize_spread_le F hφ hφ' 1
  obtain ⟨D, hD⟩ := S.orderSize_deriv_le 1
  refine ⟨2 * (C * D), fun A a hA ha t x => ?_⟩
  have hab : S.majorant.toFun (fun y => ‖a t y‖ₑ) x ≤ S.majorant.toFun
      (fun y => F.forms.cylinder.orderSize 1 (fun p => a p.1 p.2) (t, y)) x :=
    S.majorant.mono (fun y => F.forms.cylinder.enorm_le_orderSize 1 (fun p => a p.1 p.2) (t, y)) x
  obtain ⟨α, hα⟩ := ENNReal.canLift.prf _ (S.majorant_orderSize_one_ne_top hA t x)
  obtain ⟨β, hβ⟩ := ENNReal.canLift.prf _ (S.majorant_orderSize_one_ne_top ha t x)
  obtain ⟨γ, hγ⟩ := ENNReal.canLift.prf _
    (ne_top_of_le_ne_top (S.majorant_orderSize_one_ne_top ha t x) hab)
  have h0 : S.majorant.toFun (fun y => F.forms.cylinder.orderSize 0 (fun p => a p.1 p.2) (t, y)) x =
      γ := hγ.symm
  rw [← hα, ← hβ, ← hγ]
  rw [← hβ, ← hγ, ENNReal.coe_le_coe] at hab
  have h1 (ε : ℝ≥0) (hε : ε ∈ Ioi 0) :
      ‖F.cylinder.values.gradient (spread φ fun t => S.deriv (A t) (a t)) (t, x)‖ₑ ≤
        ((C * D * (2 * β + α * γ + (1 + α) * ε) : ℝ≥0) : ℝ≥0∞) := by
    have hB : 0 < γ + ε := add_pos_of_nonneg_of_pos zero_le hε
    have h2 := hD A a t x (max 1 (max α (β / (γ + ε)))) (γ + ε) hA ha (le_max_left _ _)
      (fun i h1 h2 => by
        obtain rfl := le_antisymm h2 h1
        rw [← hα, pow_one, ENNReal.coe_le_coe]
        exact (le_max_left _ _).trans (le_max_right _ _)) fun i hi => by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
        · rw [h0, pow_zero, mul_one, ENNReal.coe_le_coe]
          exact le_self_add
        · rw [← hβ, pow_one, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
          refine le_trans (le_of_eq (mul_div_cancel₀ β hB.ne').symm) ?_
          exact mul_le_mul' le_rfl ((le_max_right _ _).trans (le_max_right _ _))
    refine (enorm_gradient_le_orderSize _ _).trans ((hC _ (S.isConnectionPath_deriv hA ha)
      (t, x)).trans ((mul_le_mul' le_rfl h2).trans ?_))
    have h3 : (γ + ε) * max 1 (max α (β / (γ + ε))) ≤ 2 * β + α * γ + (1 + α) * ε := by
      rw [mul_max_of_nonneg _ _ hB.le, mul_max_of_nonneg _ _ hB.le, mul_div_cancel₀ β hB.ne']
      refine max_le ?_ (max_le ?_ ?_)
      · nlinarith
      · nlinarith
      · nlinarith
    rw [pow_one, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    calc C * (D * (γ + ε) * max 1 (max α (β / (γ + ε))))
        = C * D * ((γ + ε) * max 1 (max α (β / (γ + ε)))) := by ring
      _ ≤ _ := mul_le_mul' le_rfl h3
  have h4 : Continuous fun ε : ℝ≥0 =>
      ((C * D * (2 * β + α * γ + (1 + α) * ε) : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.continuous_coe.comp (by fun_prop)
  refine (ge_of_tendsto ((h4.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono h1)).trans ?_
  rw [mul_zero, add_zero, ← ENNReal.coe_mul, ← ENNReal.coe_add, ← ENNReal.coe_mul,
    ENNReal.coe_le_coe]
  calc C * D * (2 * β + α * γ) ≤ C * D * (2 * (β + α * γ)) := by
        refine mul_le_mul' le_rfl ?_
        rw [mul_add]
        exact add_le_add le_rfl (le_mul_of_one_le_left' one_le_two)
    _ = _ := by ring

omit hφ hφ' in
variable (φ) in
/-- `K` bounds the weight `φ` and the gradients of the terms with this weight. -/
private structure IsWeightBound (K : ℝ≥0) : Prop where
  one_le : 1 ≤ K
  enorm_le (t : ℝ) : ‖φ t‖ₑ ≤ K
  gradient_le (A) : F.IsConnectionPath A → ∀ t x,
    ‖F.cylinder.values.gradient (spread φ fun t => S.toFun (A t)) (t, x)‖ₑ ≤
      K + K * S.majorant.toFun
        (fun y => F.forms.cylinder.orderSize 1 (fun p => A p.1 p.2) (t, y)) x
  gradient_deriv_le (A a) : F.IsConnectionPath A → F.IsConnectionPath a → ∀ t x,
    ‖F.cylinder.values.gradient (spread φ fun t => S.deriv (A t) (a t)) (t, x)‖ₑ ≤
      K * (S.majorant.toFun
          (fun y => F.forms.cylinder.orderSize 1 (fun p => a p.1 p.2) (t, y)) x +
        S.majorant.toFun
          (fun y => F.forms.cylinder.orderSize 1 (fun p => A p.1 p.2) (t, y)) x *
            S.majorant.toFun (fun y => ‖a t y‖ₑ) x)

private theorem exists_isWeightBound [CompactSpace N] : ∃ K, S.IsWeightBound φ K := by
  obtain ⟨C, hC⟩ := S.exists_enorm_gradient_le hφ hφ'
  obtain ⟨D, hD⟩ := S.exists_enorm_gradient_deriv_le hφ hφ'
  obtain ⟨B, hB⟩ := hφ' 0
  refine ⟨1 + B.toNNReal + C + D, ?_, fun t => ?_, fun A hA t x => (hC A hA t x).trans ?_,
    fun A a hA ha t x => (hD A a hA ha t x).trans (mul_le_mul' ?_ le_rfl)⟩
  · rw [add_assoc, add_assoc]
    exact le_self_add
  · rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (q := B) (by simpa using hB t)).trans
      (ENNReal.coe_le_coe.2 ?_)
    rw [add_assoc, add_right_comm]
    exact le_add_self
  · have h : (C : ℝ≥0∞) ≤ ((1 + B.toNNReal + C + D : ℝ≥0) : ℝ≥0∞) := by
      refine ENNReal.coe_le_coe.2 ?_
      rw [add_right_comm]
      exact le_add_self
    exact add_le_add h (mul_le_mul' h le_rfl)
  · exact ENNReal.coe_le_coe.2 le_add_self

/-- A bound for the weight and the terms with it. -/
private def weightBound [CompactSpace N] : ℝ≥0 := (S.exists_isWeightBound hφ hφ').choose

private theorem isWeightBound [CompactSpace N] : S.IsWeightBound φ (S.weightBound hφ hφ') :=
  (S.exists_isWeightBound hφ hφ').choose_spec

variable [CompactSpace N] [SecondCountableTopology N]

variable (φ) in
/-- **A slice term as a perturbation** over the cylinder, with the weight `φ`. -/
def perturbation : Perturbation F.cylinder :=
  let K := S.weightBound hφ hφ'
  have hK : 1 ≤ (K : ℝ≥0∞) := ENNReal.one_le_coe_iff.2 (S.isWeightBound hφ hφ').one_le
  have hKφ : ∀ t, ‖φ t‖ₑ ≤ K := (S.isWeightBound hφ hφ').enorm_le
  have hs : MeasurableSet (Prod.fst ⁻¹' tsupport φ : Set (ℝ × N)) :=
    measurable_fst (isClosed_tsupport φ).measurableSet
  have hJ {f : ℝ × N → ℝ≥0∞} {p : ℝ × N} (hp : p.1 ∈ tsupport φ) :
      (K • S.cylinderMajorant.indicator hs).toFun f p =
        K * S.majorant.toFun (fun y => f (p.1, y)) p.2 :=
    congrArg ((K : ℝ≥0∞) * ·) (indicator_of_mem (s := Prod.fst ⁻¹' tsupport φ) hp _)
  have hle {p : ℝ × N} {b : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {c : ℝ≥0∞}
      (h : p.1 ∈ tsupport φ → K * ‖b p.1 p.2‖ₑ ≤ c) : ‖spread φ b p‖ₑ ≤ c := by
    by_cases hp : p.1 ∈ tsupport φ
    · rw [enorm_spread]
      exact (mul_le_mul' (hKφ p.1) le_rfl).trans (h hp)
    · simp [spread_eq_zero hp]
  { toFun := fun A => spread φ fun t => S.toFun (timeSlice A t)
    deriv := fun A a => spread φ fun t => S.deriv (timeSlice A t) (timeSlice a t)
    majorant := K • S.cylinderMajorant.indicator hs
    bound := K * (1 + S.bound)
    support := Prod.fst ⁻¹' tsupport φ
    isSmooth := fun hA => isSmooth_spread hφ (S.isConnectionPath hA.isConnectionPath_timeSlice)
    apply_zero := fun p _ => spread_zero p
    re_eq_zero := fun p i hA => by
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [spread_zero, Quaternion.re_zero]
      · rw [spread_succ, Quaternion.re_smul,
          (S.isConnection (hA.isConnectionPath_timeSlice.isConnection _)).2, smul_zero]
    eq_zero := fun hp => spread_eq_zero hp
    enorm_mul_sub_le := fun {A B f} p hA hB hf => by
      refine (congrArg enorm (mul_spread_sub f p)).trans_le (hle fun hp => ?_)
      rw [hJ hp]
      exact mul_le_mul' le_rfl (S.enorm_mul_sub_slice_le hA hB hf p)
    enorm_le := fun p hA => hle fun hp => by
      rw [ENNReal.coe_mul]
      exact mul_le_mul' le_rfl ((S.enorm_le p.2
        (hA.isConnectionPath_timeSlice.isConnection _)).trans (ENNReal.coe_le_coe.2 le_add_self))
    enorm_gradient_le := fun {A} p hA => by
      by_cases hp : p.1 ∈ tsupport φ
      · refine (((S.isWeightBound hφ hφ').gradient_le _ hA.isConnectionPath_timeSlice p.1
          p.2)).trans (add_le_add (ENNReal.coe_le_coe.2 (le_mul_of_one_le_right' le_self_add)) ?_)
        rw [hJ hp]
        exact mul_le_mul' le_rfl (S.majorant.mono (fun y => orderSize_timeSlice_le hA 1 (p.1, y)) _)
      · rw [MetricBundle.gradient_eq_zero_of_notMem_tsupport (notMem_tsupport_spread hp)]
        simp
    isSmooth_deriv := fun hA ha => isSmooth_spread hφ
      (S.isConnectionPath_deriv hA.isConnectionPath_timeSlice ha.isConnectionPath_timeSlice)
    deriv_add := fun {A a b} hA ha hb => funext fun p => by
      have h := S.deriv_add (hA.isConnectionPath_timeSlice.isConnection p.1)
        (ha.isConnectionPath_timeSlice.isConnection p.1)
        (hb.isConnectionPath_timeSlice.isConnection p.1)
      refine Eq.trans ?_ (spread_add p).symm
      exact congrArg (fun v => φ p.1 • headForm 3 ℍ[ℝ] v) (congrFun h p.2)
    deriv_smul := fun {A a} c hA ha => funext fun p => by
      have h := S.deriv_smul c (hA.isConnectionPath_timeSlice.isConnection p.1)
        (ha.isConnectionPath_timeSlice.isConnection p.1)
      refine (congrArg (fun v => φ p.1 • headForm 3 ℍ[ℝ] v) (congrFun h p.2)).trans ?_
      rw [Pi.smul_apply, map_smul, smul_comm]
      rfl
    enorm_deriv_le := fun {A a} p hA ha => hle fun hp => by
      rw [hJ hp]
      exact mul_le_mul' le_rfl ((S.enorm_deriv_le p.2
        (hA.isConnectionPath_timeSlice.isConnection _)
        (ha.isConnectionPath_timeSlice.isConnection _)).trans
          (S.majorant.mono (fun y => enorm_timeSlice_le a (p.1, y)) _))
    enorm_sub_le := fun {A a} p hA ha => by
      refine (congrArg enorm ((congrArg (· - _) (spread_sub p)).trans (spread_sub p))).trans_le
        (hle fun hp => ?_)
      rw [hJ hp, mul_pow]
      exact mul_le_mul' (le_self_pow hK two_ne_zero) ((S.enorm_toFun_add_sub_sub_le
        (hA.isConnectionPath_timeSlice.isConnection _)
        (ha.isConnectionPath_timeSlice.isConnection _) p.2).trans
          (pow_le_pow_left' (S.majorant.mono (fun y => enorm_timeSlice_le a (p.1, y)) _) 2))
    enorm_deriv_sub_le := fun {A a b} p hA ha hb => by
      refine (congrArg enorm (spread_sub p)).trans_le (hle fun hp => ?_)
      rw [hJ hp, hJ hp, mul_mul_mul_comm]
      exact mul_le_mul' (le_mul_of_one_le_left' hK) ((S.enorm_deriv_sub_le p.2
        (hA.isConnectionPath_timeSlice.isConnection _)
        (ha.isConnectionPath_timeSlice.isConnection _)
        (hb.isConnectionPath_timeSlice.isConnection _)).trans
          (mul_le_mul' (S.majorant.mono (fun y => enorm_timeSlice_le b (p.1, y)) _)
            (S.majorant.mono (fun y => enorm_timeSlice_le a (p.1, y)) _)))
    enorm_gradient_deriv_le := fun {A a} p hA ha => by
      by_cases hp : p.1 ∈ tsupport φ
      · refine ((S.isWeightBound hφ hφ').gradient_deriv_le _ _ hA.isConnectionPath_timeSlice
          ha.isConnectionPath_timeSlice p.1 p.2).trans ?_
        rw [hJ hp, hJ hp, hJ hp, mul_add, mul_mul_mul_comm]
        exact add_le_add
          (mul_le_mul' le_rfl (S.majorant.mono (fun y => orderSize_timeSlice_le ha 1 (p.1, y)) _))
          (mul_le_mul' (le_mul_of_one_le_left' hK) (mul_le_mul'
            (S.majorant.mono (fun y => orderSize_timeSlice_le hA 1 (p.1, y)) _)
            (S.majorant.mono (fun y => enorm_timeSlice_le a (p.1, y)) _)))
      · rw [MetricBundle.gradient_eq_zero_of_notMem_tsupport (notMem_tsupport_spread hp)]
        simp
    enorm_secondDifference_le := fun {A a b c} p hA ha hb hc => by
      refine (congrArg enorm ((congrArg (· + _) ((congrArg (· - _) (spread_sub p)).trans
        (spread_sub p))).trans (spread_add p))).trans_le (hle fun hp => ?_)
      rw [hJ hp, hJ hp, hJ hp]
      refine (mul_le_mul' ((le_mul_of_one_le_left' hK).trans (le_mul_of_one_le_left' hK))
        ((S.enorm_secondDifference_le p.2
          (hA.isConnectionPath_timeSlice.isConnection _)
          (ha.isConnectionPath_timeSlice.isConnection _)
          (hb.isConnectionPath_timeSlice.isConnection _)
          (hc.isConnectionPath_timeSlice.isConnection _)).trans
            (mul_le_mul' (mul_le_mul' (S.majorant.mono (fun y => enorm_timeSlice_le b (p.1, y)) _)
              (S.majorant.mono (fun y => enorm_timeSlice_le c (p.1, y)) _))
                (S.majorant.mono (fun y => enorm_timeSlice_le a (p.1, y)) _)))).trans_eq ?_
      ring
    exists_isCompact := fun {L} hL => by
      refine ⟨(Prod.fst '' L) ×ˢ univ, (hL.image continuous_fst).prod isCompact_univ,
        fun f h hfh p hp => congrArg ((K : ℝ≥0∞) * ·) ?_⟩
      have h1 : (fun y => f (p.1, y)) = fun y => h (p.1, y) :=
        funext fun y => hfh ⟨⟨p, hp, rfl⟩, mem_univ y⟩
      exact indicator_eq_indicator Iff.rfl (congrArg (S.majorant.toFun · p.2) h1)
    eLpNorm_six_le := fun {a} ha => by
      refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := K)
        (g := S.cylinderMajorant.toFun fun y => ‖a y‖ₑ) (ae_of_all _ fun p => ?_) 6).trans ?_
      · exact mul_le_mul' le_rfl (indicator_le_self _ _ p)
      rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, mul_assoc]
      exact mul_le_mul' le_rfl ((S.eLpNorm_six_le ha).trans
        (mul_le_mul' (ENNReal.coe_le_coe.2 le_add_self) le_rfl))
    orderSize_le := fun m => by
      obtain ⟨C, hC⟩ := exists_orderSize_spread_le F hφ hφ' m
      obtain ⟨D, hD⟩ := S.orderSize_le m
      refine ⟨C * D, fun A p R hA hR h => ?_⟩
      by_cases hp : p.1 ∈ tsupport φ
      · refine (hC _ (S.isConnectionPath hA.isConnectionPath_timeSlice) p).trans ?_
        rw [ENNReal.coe_mul, mul_assoc]
        refine mul_le_mul' le_rfl (hD _ p.1 p.2 R hA.isConnectionPath_timeSlice hR
          fun i h1 h2 => ?_)
        refine le_trans ?_ (h i h1 h2)
        rw [hJ hp]
        exact (S.majorant.mono (fun y => orderSize_timeSlice_le hA i (p.1, y)) _).trans
          (le_mul_of_one_le_left' hK)
      · rw [MetricBundle.orderSize_eq_zero_of_notMem_tsupport m (notMem_tsupport_spread hp)]
        exact zero_le
    orderSize_deriv_le := fun m => by
      obtain ⟨C, hC⟩ := exists_orderSize_spread_le F hφ hφ' m
      obtain ⟨D, hD⟩ := S.orderSize_deriv_le m
      refine ⟨C * D, fun A a p R B hA ha hR h h' => ?_⟩
      by_cases hp : p.1 ∈ tsupport φ
      · refine (hC _ (S.isConnectionPath_deriv hA.isConnectionPath_timeSlice
          ha.isConnectionPath_timeSlice) p).trans ?_
        rw [ENNReal.coe_mul, mul_assoc, mul_assoc, ← mul_assoc (D : ℝ≥0∞)]
        refine mul_le_mul' le_rfl (hD _ _ p.1 p.2 R B hA.isConnectionPath_timeSlice
          ha.isConnectionPath_timeSlice hR (fun i h1 h2 => le_trans ?_ (h i h1 h2))
          fun i hi => le_trans ?_ (h' i hi)) <;> rw [hJ hp]
        · exact (S.majorant.mono (fun y => orderSize_timeSlice_le hA i (p.1, y)) _).trans
            (le_mul_of_one_le_left' hK)
        · exact (S.majorant.mono (fun y => orderSize_timeSlice_le ha i (p.1, y)) _).trans
            (le_mul_of_one_le_left' hK)
      · rw [MetricBundle.orderSize_eq_zero_of_notMem_tsupport m (notMem_tsupport_spread hp)]
        exact zero_le }

theorem perturbation_toFun (A : ℝ × N → FormSpace) (p : ℝ × N) :
    (S.perturbation φ hφ hφ').toFun A p =
      φ p.1 • headForm 3 ℍ[ℝ] (S.toFun (timeSlice A p.1) p.2) := rfl

theorem perturbation_deriv (A a : ℝ × N → FormSpace) (p : ℝ × N) :
    (S.perturbation φ hφ hφ').deriv A a p =
      φ p.1 • headForm 3 ℍ[ℝ] (S.deriv (timeSlice A p.1) (timeSlice a p.1) p.2) := rfl

/-- The averages are those of the slices where the weight does not vanish. -/
theorem exists_majorant_eq : ∃ K : ℝ≥0, 1 ≤ K ∧ (∀ t, ‖φ t‖ₑ ≤ K) ∧
    ∀ f p, (S.perturbation φ hφ hφ').majorant.toFun f p = K * (Prod.fst ⁻¹' tsupport φ).indicator
      (fun p => S.majorant.toFun (fun y => f (p.1, y)) p.2) p :=
  ⟨S.weightBound hφ hφ', (S.isWeightBound hφ hφ').one_le, (S.isWeightBound hφ hφ').enorm_le,
    fun _ _ => rfl⟩

/-- The averages at a point are those of the slice, if the weight does not vanish near its time. -/
theorem majorant_perturbation_congr {f h : ℝ × N → ℝ≥0∞} {p : ℝ × N}
    (hfh : p.1 ∈ tsupport φ → ∀ y, f (p.1, y) = h (p.1, y)) :
    (S.perturbation φ hφ hφ').majorant.toFun f p =
      (S.perturbation φ hφ hφ').majorant.toFun h p := by
  refine congrArg ((S.weightBound hφ hφ' : ℝ≥0∞) * ·) ?_
  by_cases hp : p.1 ∈ tsupport φ
  · exact indicator_eq_indicator Iff.rfl
      (congrArg (S.majorant.toFun · p.2) (funext fun y => hfh hp y))
  · exact (indicator_of_notMem (s := Prod.fst ⁻¹' tsupport φ) hp _).trans
      (indicator_of_notMem (s := Prod.fst ⁻¹' tsupport φ) hp _).symm

/-- A weight of compact support gives a perturbation which depends on a compact part of the
cylinder. -/
theorem hasCompactDomain_perturbation (hc : HasCompactSupport φ) :
    (S.perturbation φ hφ hφ').HasCompactDomain :=
  ⟨tsupport φ ×ˢ univ, hc.isCompact.prod isCompact_univ, fun _ _ hfh => funext fun _ =>
    S.majorant_perturbation_congr hφ hφ' fun hp y => hfh ⟨hp, mem_univ y⟩⟩

end SliceTerm

end FurtherProofs.InstantonKnot
