/-
Solutions of the linearised equation at a static connection over a four-orbifold with ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.BoundedEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.DecayingOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CovariantDivergence

/-!
# The second order of the charge at a static connection

Over a four-orbifold with cylindrical ends let `A` solve the equation of anti-self-duality, with a
perturbation `P`, without curvature in the direction of the first vector.  Let `a` be a solution of
the linearised equation which decays exponentially.  The charge of `A + t a` does not depend on `t`.
If the pairing of `P (A + t a)` with the curvature in the direction of the first vector has the
integral zero for all `t`, then the terms of second order show that the derivative of this
curvature in the direction of `a` is zero.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.ae_covExtDeriv_zero_eq_zero`.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion RealInnerProductSpace
open Set MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A a : M → FormSpace}

/-- The curvature along a line of connections. -/
private theorem curvature_add_smul (hA : F.IsConnection A) (ha : F.IsConnection a) (t : ℝ)
    (i j : Fin 4) (x : M) : F.curvature (A + t • a) i j x =
      F.curvature A i j x + t • (F.covExtDeriv A a i j x + t • ⁅a x i, a x j⁆) := by
  have h := curvature_add (hA.1.isDiffAt x) ((ha.const_smul t).1.isDiffAt x) i j
  rw [covExtDeriv_smul (ha.1.isDiffAt x)] at h
  refine h.trans ?_
  simp only [Pi.smul_apply, PiLp.smul_apply, Ring.lie_def, smul_mul_smul_comm]
  module

/-- Two terms of the equation along a line, up to terms of third order. -/
private theorem abs_inner_add_le {e s r ρ : ℍ[ℝ]} {g m t : ℝ} (ht : |t| ≤ 1) (he : ‖e‖ ≤ g)
    (hs : ‖s‖ ≤ g) (hr : ‖r‖ ≤ g) (hρ : ‖ρ‖ ≤ |t| ^ 2 * m) :
    |⟪t • (e + t • s), -(t • e) + t ^ 2 • r + ρ⟫ + t ^ 2 * ‖e‖ ^ 2| ≤
      |t| ^ 3 * (3 * (g * g) + 2 * (g * m)) := by
  have h1 : ⟪t • (e + t • s), -(t • e) + t ^ 2 • r + ρ⟫ + t ^ 2 * ‖e‖ ^ 2 =
      t ^ 3 * ⟪e, r⟫ - t ^ 3 * ⟪s, e⟫ + t ^ 4 * ⟪s, r⟫ + t * ⟪e, ρ⟫ + t ^ 2 * ⟪s, ρ⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      inner_neg_right]
    ring
  have h2 {u v : ℍ[ℝ]} {b : ℝ} (c : ℝ) (hu : ‖u‖ ≤ g) (hv : ‖v‖ ≤ b) :
      |c * ⟪u, v⟫| ≤ |c| * (g * b) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm u v).trans
      (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))) (abs_nonneg c)
  have hg : 0 ≤ g := (norm_nonneg _).trans he
  have hm : 0 ≤ |t| ^ 2 * m := (norm_nonneg _).trans hρ
  have h3 : |t| * (|t| ^ 3 * (g * g)) ≤ |t| ^ 3 * (g * g) :=
    mul_le_of_le_one_left (by positivity) ht
  have h4 : |t| * (|t| * (g * (|t| ^ 2 * m))) ≤ |t| * (g * (|t| ^ 2 * m)) :=
    mul_le_of_le_one_left (by positivity) ht
  have a1 := abs_le.1 (h2 (t ^ 3) he hr)
  have a2 := abs_le.1 (h2 (t ^ 3) hs he)
  have a3 := abs_le.1 (h2 (t ^ 4) hs hr)
  have a4 := abs_le.1 (h2 t he hρ)
  have a5 := abs_le.1 (h2 (t ^ 2) hs hρ)
  simp only [abs_pow] at a1 a2 a3 a5
  have a6 : |t| ^ 4 * (g * g) = |t| * (|t| ^ 3 * (g * g)) := by ring
  have a7 : |t| ^ 2 * (g * (|t| ^ 2 * m)) = |t| * (|t| * (g * (|t| ^ 2 * m))) := by ring
  have a8 : |t| ^ 3 * (3 * (g * g) + 2 * (g * m)) =
    3 * (|t| ^ 3 * (g * g)) + 2 * (|t| * (g * (|t| ^ 2 * m))) := by ring
  rw [h1, a8, abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2]

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [T2Space M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε}

omit [T2Space M] in
/-- The derivative of the curvature and the commutators of a decaying form have an integrable
bound. -/
private theorem exists_bound (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (ha : a ∈ W.decayingForms) :
    ∃ (B : ℝ) (g : M → ℝ), Integrable g T.volume ∧ ∀ x, 0 ≤ g x ∧ g x ≤ B ∧
      ∀ i j, ‖F.covExtDeriv A a i j x‖ ≤ g x ∧ ‖⁅a x i, a x j⁆‖ ≤ g x := by
  obtain ⟨K, hK⟩ := hb
  obtain ⟨ha, δ, hδ, hs⟩ := ha
  obtain ⟨C, hC⟩ := hs 1
  obtain ⟨hC0, D, hD⟩ := exists_norm_le_of_exp (W := W) ha.1 hδ hC
  have hC1 (x : M) : ‖F.forms.gradient a x‖ ≤ C * Real.exp (-δ * W.time x) := by
    have h1 := (le_add_self : ‖F.forms.gradient a x‖ₑ ≤ F.forms.orderSize 1 a x).trans (hC x)
    rwa [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  obtain ⟨c, hc⟩ := ((W.isEndSystem.isCompact_le 0).image
    W.isEndSystem.contMDiff.continuous).bddBelow
  have hc' (x : M) : min c 0 ≤ W.time x := by
    rcases le_or_gt (W.time x) 0 with hx | hx
    · exact (min_le_left _ _).trans (hc ⟨x, hx, rfl⟩)
    · exact (min_le_right _ _).trans hx.le
  have hL : 0 ≤ 2 + 4 * |K| + 2 * |D| := by positivity
  refine ⟨(2 + 4 * |K| + 2 * |D|) * C * Real.exp (-δ * min c 0),
    fun x => (2 + 4 * |K| + 2 * |D|) * C * Real.exp (-δ * W.time x),
    (W.isEndSystem.integrable_exp hδ).const_mul _, fun x => ?_⟩
  beta_reduce
  refine ⟨by positivity, ?_, fun i j => ?_⟩
  · have h1 : -δ * W.time x ≤ -δ * min c 0 := mul_le_mul_of_nonpos_left (hc' x) (by linarith)
    gcongr
  set s := C * Real.exp (-δ * W.time x)
  have hs0 : 0 ≤ s := by positivity
  have hg (i j : Fin 4) : ‖F.forms.deriv i a x j‖ ≤ s := (PiLp.norm_apply_le _ j).trans
    ((PiLp.norm_apply_le (F.forms.gradient a x) i).trans (hC1 x))
  have hl {b : M → FormSpace} {B : ℝ} (hb : ‖b x‖ ≤ B) (i j : Fin 4) :
      ‖⁅b x i, a x j⁆‖ ≤ 2 * (B * s) := (PropertyP.Local.norm_lie_le _ _).trans <|
    mul_le_mul_of_nonneg_left (mul_le_mul ((PiLp.norm_apply_le _ i).trans hb)
      ((PiLp.norm_apply_le _ j).trans (hC0 x)) (norm_nonneg _) ((norm_nonneg _).trans hb))
        zero_le_two
  have h2 : (2 + 4 * |K| + 2 * |D|) * C * Real.exp (-δ * W.time x) =
    2 * s + 4 * (|K| * s) + 2 * (|D| * s) := by ring
  rw [h2]
  have hK' := hl ((hK x).trans (le_abs_self K))
  have hD' := hl ((hD x).trans (le_abs_self D))
  constructor
  · rw [covExtDeriv, MetricBundle.extDeriv]
    have h1 := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (hg i j) (hg j i))) (hK' i j))) (hK' j i))
    have h3 : 0 ≤ |D| * s := by positivity
    linarith
  · have h3 : 0 ≤ |K| * s := by positivity
    linarith [hD' i j]

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [OrbifoldSpace I M] [I.Boundaryless]
  [TopologicalSpace M] [BorelSpace M] in
/-- The components of a measurable form are measurable. -/
private theorem stronglyMeasurable_apply {b : M → FormSpace} (hb : StronglyMeasurable b)
    (k : Fin 4) : StronglyMeasurable fun x => b x k :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) k).continuous.comp_stronglyMeasurable hb

omit [I.Boundaryless] [T2Space M] [MeasurableSpace E] [BorelSpace E] in
/-- The components of the commutators of two forms are measurable. -/
private theorem stronglyMeasurable_lie (hA : F.IsConnection A) (ha : F.IsConnection a)
    (i j : Fin 4) : StronglyMeasurable fun x => ⁅A x i, a x j⁆ := by
  have h1 := stronglyMeasurable_apply hA.1.stronglyMeasurable i
  have h2 := stronglyMeasurable_apply ha.1.stronglyMeasurable j
  exact (h1.mul h2).sub (h2.mul h1)

omit [I.Boundaryless] [T2Space M] [MeasurableSpace E] [BorelSpace E] in
/-- The components of the derivative of the curvature are measurable. -/
private theorem stronglyMeasurable_covExtDeriv (hA : F.IsConnection A) (ha : F.IsConnection a)
    (i j : Fin 4) : StronglyMeasurable (F.covExtDeriv A a i j) :=
  (((stronglyMeasurable_apply (ha.1.stronglyMeasurable_deriv i) j).sub (stronglyMeasurable_apply
    (ha.1.stronglyMeasurable_deriv j) i)).add (stronglyMeasurable_lie hA ha i j)).sub
      (stronglyMeasurable_lie hA ha j i)

/-- **The second order of the charge at a static connection.** -/
theorem Ends.ae_covExtDeriv_zero_eq_zero {P : Perturbation F} (hA : F.IsConnection A)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (h0 : ∀ x (k : Fin 3), F.curvature A 0 k.succ x = 0)
    (hs : ∀ x (k : Fin 3), F.selfDualCurvature A k x + P.toFun A x k.succ = 0)
    (ha : a ∈ W.decayingForms) (h : ∀ x, F.deformation A a x + P.deriv A a x = 0)
    (hP : ∀ t : ℝ, ∫ x, ∑ k : Fin 3, ⟪F.curvature (A + t • a) 0 k.succ x,
      P.toFun (A + t • a) x k.succ⟫ ∂T.volume = 0) :
    ∀ᵐ x ∂T.volume, ∀ k : Fin 3, F.covExtDeriv A a 0 k.succ x = 0 := by
  obtain ⟨B, g, hgi, hg⟩ := exists_bound hb ha
  obtain ⟨ha, δ, hδ, hd⟩ := ha
  obtain ⟨C, hC⟩ := hd 1
  have h2 := (exists_isJet_of_exp (W := W) ha.1 hδ hC).1
  obtain ⟨-, D, hD⟩ := exists_norm_le_of_exp (W := W) ha.1 hδ hC
  have hB (t : ℝ) : F.IsConnection (A + t • a) := hA.add (ha.const_smul t)
  -- the curvature along the line
  have hs' (x : M) (k : Fin 3) :
      F.curvature A (k + 1).succ (k + 2).succ x = -P.toFun A x k.succ := by
    have h1 := hs x k
    rw [selfDualCurvature, PropertyP.selfDual, h0, zero_add] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hF0 (t : ℝ) (x : M) (k : Fin 3) : F.curvature (A + t • a) 0 k.succ x =
      t • (F.covExtDeriv A a 0 k.succ x + t • ⁅a x 0, a x k.succ⁆) := by
    rw [curvature_add_smul hA ha, h0, zero_add]
  have hn (t : ℝ) (x : M) (i j : Fin 4) :
      ‖t • (F.covExtDeriv A a i j x + t • ⁅a x i, a x j⁆)‖ ≤ |t| * (1 + |t|) * g x := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (abs_nonneg t)
    rw [norm_smul, Real.norm_eq_abs, add_mul, one_mul]
    exact add_le_add ((hg x).2.2 i j).1
      (mul_le_mul_of_nonneg_left ((hg x).2.2 i j).2 (abs_nonneg t))
  have hPn {A : M → FormSpace} (hA : F.IsConnection A) (x : M) (k : Fin 4) :
      ‖P.toFun A x k‖ ≤ P.bound := by
    refine (PiLp.norm_apply_le _ k).trans ?_
    have h1 := P.enorm_le x hA
    rwa [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff P.bound.coe_nonneg] at h1
  have hF1 (t : ℝ) (x : M) (k : Fin 3) :
      ‖F.curvature (A + t • a) (k + 1).succ (k + 2).succ x‖ ≤
        P.bound + |t| * (1 + |t|) * B := by
    rw [curvature_add_smul hA ha, hs']
    refine (norm_add_le _ _).trans (add_le_add ((norm_neg _).trans_le (hPn hA x _))
      ((hn t x _ _).trans (mul_le_mul_of_nonneg_left (hg x).2.1 (by positivity))))
  -- the charge does not change along the line
  have hE (t : ℝ) : F.HasBoundedEnergy W.time (A + t • a) := by
    obtain ⟨V, hV⟩ := W.isEndSystem.exists_volume_Icc_le
    refine ⟨6 * (P.bound + |t| * (1 + |t|) * B) ^ 2 * V, ?_⟩
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn'
    have h1 : {x | W.time x ∈ Icc (n : ℝ) (n + 1)} ⊆
        {x | 0 < W.time x ∧ W.time x ∈ Icc (n : ℝ) (n + 1)} := fun x hx =>
      ⟨(Nat.cast_pos.2 hn').trans_le hx.1, hx⟩
    have h3 := (measure_mono h1).trans (hV n (n + 1))
    rw [add_sub_cancel_left, ENNReal.ofReal_one, mul_one] at h3
    refine (Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const
      (C := 6 * (P.bound + |t| * (1 + |t|) * B) ^ 2) (h3.trans_lt ENNReal.coe_lt_top)
        fun x _ => ?_).trans (mul_le_mul_of_nonneg_left
          ((ENNReal.toReal_mono ENNReal.coe_ne_top h3).trans_eq (ENNReal.coe_toReal V))
            (by positivity)))
    have hb {u : ℍ[ℝ]} (hu : ‖u‖ ≤ P.bound + |t| * (1 + |t|) * B) :
        ‖u‖ ^ 2 ≤ (P.bound + |t| * (1 + |t|) * B) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
    rw [Real.norm_of_nonneg (F.energyDensity_nonneg _ _), energyDensity]
    refine (Finset.sum_le_sum fun k _ => add_le_add (hb ?_) (hb (hF1 t x k))).trans_eq ?_
    · rw [hF0]
      exact ((hn t x _ _).trans (mul_le_mul_of_nonneg_left (hg x).2.1 (by positivity))).trans
        (le_add_of_nonneg_left P.bound.coe_nonneg)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
  have hc (t : ℝ) : Integrable (F.chargeDensity (A + t • a)) T.volume := by
    refine (hgi.const_mul (3 * (|t| * (1 + |t|) * (P.bound + |t| * (1 + |t|) * B)))).mono'
      (continuous_chargeDensity (hB t)).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [chargeDensity, norm_neg]
    refine (norm_sum_le_of_le _ fun k _ => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul ((hF0 t x k) ▸ hn t x _ _) (hF1 t x k) (norm_nonneg _) ?_)).trans_eq ?_
    · exact mul_nonneg (by positivity) (hg x).1
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
  have hA0 : F.chargeDensity A = 0 := funext fun x => by simp [chargeDensity, h0]
  have hc0 (t : ℝ) : ∫ x, F.chargeDensity (A + t • a) x ∂T.volume = 0 := by
    have hn : T.IsNear (A + t • a) A := by
      refine ⟨?_, |t| * D, fun x => ?_⟩
      · simp only [Pi.add_apply, add_sub_cancel_left]
        exact h2.const_smul t
      · simpa [norm_smul] using mul_le_mul_of_nonneg_left (hD x) (abs_nonneg t)
    have h1 := integral_chargeDensity_sub_eq_zero_of_memLp W.isEndSystem.isExhaustion hA (hB t)
      hn.memLp_two hn.memLp_four (by simpa using hE 0) (hE t) (by simpa [hA0] using hc t)
    simpa [hA0] using h1
  -- the averages of the form
  have ham : Measurable fun y => ‖a y‖ₑ := ha.1.stronglyMeasurable.enorm
  set m : M → ℝ≥0∞ := P.majorant.toFun fun y => ‖a y‖ₑ
  have hm : Measurable m := P.majorant.measurable ham
  have hm2 : ∫⁻ x, m x ^ 2 ∂T.volume < ⊤ := by
    have h1 : eLpNorm m 2 T.volume < ⊤ := (P.majorant.eLpNorm_le ham one_le_two).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ((eLpNorm_enorm a).trans_lt h2.2))
    simpa using (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero
      ENNReal.ofNat_ne_top).1 h1
  have hρ (t : ℝ) {x : M} (hx : m x ^ 2 < ⊤) (k : Fin 4) :
      ‖(P.toFun (A + t • a) x - P.toFun A x - t • P.deriv A a x) k‖ ≤
        |t| ^ 2 * (m x ^ 2).toReal := by
    refine (PiLp.norm_apply_le _ k).trans ?_
    have h1 := P.enorm_sub_le x hA (ha.const_smul t)
    have h3 : (fun y => ‖(t • a) y‖ₑ) = fun y => (‖t‖₊ : ℝ≥0∞) * ‖a y‖ₑ :=
      funext fun y => enorm_smul t (a y)
    rw [P.deriv_smul t hA ha, h3, congrFun (P.majorant.smul ‖t‖₊ ham) x, mul_pow] at h1
    have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hx.ne) h1
    simpa using h4
  have hmi : Integrable (fun x => (m x ^ 2).toReal) T.volume :=
    integrable_toReal_of_lintegral_ne_top (hm.pow_const 2).aemeasurable hm2.ne
  have hmt : ∀ᵐ x ∂T.volume, m x ^ 2 < ⊤ := ae_lt_top (hm.pow_const 2) hm2.ne
  -- the terms of second order
  set q : M → ℝ := fun x => ∑ k : Fin 3, ‖F.covExtDeriv A a 0 k.succ x‖ ^ 2
  set p : ℝ → M → ℝ := fun t x =>
    ∑ k : Fin 3, ⟪F.curvature (A + t • a) 0 k.succ x, P.toFun (A + t • a) x k.succ⟫
  set G : M → ℝ := fun x => 9 * (B * g x) + 6 * (B * (m x ^ 2).toReal)
  have hG : Integrable G T.volume := ((hgi.const_mul B).const_mul 9).add
    ((hmi.const_mul B).const_mul 6)
  have hpq {t : ℝ} (ht : |t| ≤ 1) {x : M} (hx : m x ^ 2 < ⊤) :
      p t x - F.chargeDensity (A + t • a) x + t ^ 2 * q x ≤ |t| ^ 3 * G x := by
    have h1 (k : Fin 3) : ⟪F.curvature (A + t • a) 0 k.succ x, P.toFun (A + t • a) x k.succ⟫ +
        ⟪F.curvature (A + t • a) 0 k.succ x,
          F.curvature (A + t • a) (k + 1).succ (k + 2).succ x⟫ +
        t ^ 2 * ‖F.covExtDeriv A a 0 k.succ x‖ ^ 2 ≤
          |t| ^ 3 * (3 * (g x * g x) + 2 * (g x * (m x ^ 2).toReal)) := by
      have h3 : F.covExtDeriv A a 0 k.succ x + F.covExtDeriv A a (k + 1).succ (k + 2).succ x +
        P.deriv A a x k.succ = 0 := congrArg (· k.succ) (h x)
      have h4 : P.toFun (A + t • a) x k.succ +
          F.curvature (A + t • a) (k + 1).succ (k + 2).succ x =
            -(t • F.covExtDeriv A a 0 k.succ x) + t ^ 2 • ⁅a x (k + 1).succ, a x (k + 2).succ⁆ +
              (P.toFun (A + t • a) x - P.toFun A x - t • P.deriv A a x) k.succ := by
        rw [curvature_add_smul hA ha, hs', eq_sub_of_add_eq' (eq_neg_of_add_eq_zero_left h3)]
        simp only [PiLp.sub_apply, PiLp.smul_apply]
        module
      rw [← inner_add_right, hF0, h4]
      exact (le_abs_self _).trans (abs_inner_add_le ht ((hg x).2.2 0 k.succ).1
        ((hg x).2.2 0 k.succ).2 ((hg x).2.2 (k + 1).succ (k + 2).succ).2 (hρ t hx k.succ))
    have h3 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h1 k
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    rw [chargeDensity, sub_neg_eq_add]
    refine h3.trans ?_
    have h4 : g x * g x ≤ B * g x := mul_le_mul_of_nonneg_right (hg x).2.1 (hg x).1
    have h5 : g x * (m x ^ 2).toReal ≤ B * (m x ^ 2).toReal :=
      mul_le_mul_of_nonneg_right (hg x).2.1 ENNReal.toReal_nonneg
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    push_cast
    linarith
  have hem (k : Fin 3) := stronglyMeasurable_covExtDeriv hA ha 0 k.succ
  have hqi : Integrable q T.volume := by
    refine ((hgi.const_mul B).const_mul 3).mono' (Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
      ((hem k).norm.pow 2).aestronglyMeasurable) (.of_forall fun x => ?_)
    refine (norm_sum_le_of_le _ fun k _ => (?_ : _ ≤ B * g x)).trans_eq ?_
    · rw [norm_pow, norm_norm, sq]
      exact mul_le_mul (((hg x).2.2 _ _).1.trans (hg x).2.1) ((hg x).2.2 _ _).1 (norm_nonneg _)
        ((hg x).1.trans (hg x).2.1)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
  have hpi (t : ℝ) : Integrable (p t) T.volume := by
    refine (hgi.const_mul (3 * (|t| * (1 + |t|) * P.bound))).mono'
      (Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_) (.of_forall fun x => ?_)
    · simp only [hF0]
      exact ((((hem k).add ((stronglyMeasurable_lie ha ha 0 k.succ).const_smul t)).const_smul
        t).inner (stronglyMeasurable_apply (P.isSmooth (hB t)).stronglyMeasurable
          k.succ)).aestronglyMeasurable
    · refine (norm_sum_le_of_le _ fun k _ => (abs_real_inner_le_norm _ _).trans
        (mul_le_mul ((hF0 t x k) ▸ hn t x _ _) (hPn (hB t) x _) (norm_nonneg _) ?_)).trans_eq ?_
      · exact mul_nonneg (by positivity) (hg x).1
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  have hpc (t : ℝ) : Integrable (fun x => p t x - F.chargeDensity (A + t • a) x) T.volume :=
    (hpi t).sub (hc t)
  have hle (t : ℝ) (h0 : 0 < t) (h1 : t ≤ 1) : ∫ x, q x ∂T.volume ≤ t * ∫ x, G x ∂T.volume := by
    have ht : |t| = t := abs_of_pos h0
    have h3 : t ^ 2 * ∫ x, q x ∂T.volume ≤ t ^ 3 * ∫ x, G x ∂T.volume := by
      have h4 : ∫ x, (p t x - F.chargeDensity (A + t • a) x + t ^ 2 * q x) ∂T.volume =
          t ^ 2 * ∫ x, q x ∂T.volume := by
        rw [integral_add (hpc t) (hqi.const_mul _), integral_sub (hpi t) (hc t), hP, hc0, sub_zero,
          zero_add, integral_const_mul]
      rw [← h4, ← integral_const_mul]
      refine integral_mono_ae ((hpc t).add (hqi.const_mul _)) (hG.const_mul _) ?_
      filter_upwards [hmt] with x hx
      simpa only [ht] using hpq (t := t) (ht.trans_le h1) hx
    refine le_of_mul_le_mul_left (h3.trans_eq ?_) (pow_pos h0 2)
    ring
  have hq0 : ∫ x, q x ∂T.volume = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun x => Finset.sum_nonneg fun k _ => sq_nonneg _)
    have h3 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (∫ x, G x ∂T.volume)
    rw [zero_mul] at h3
    exact ge_of_tendsto' h3 fun n => hle _ (by positivity) (by
      rw [div_le_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)])
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => Finset.sum_nonneg fun k _ =>
    sq_nonneg _) hqi).1 hq0] with x hx k
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg
    fun k _ => sq_nonneg _).1 hx k (Finset.mem_univ k)))

end FurtherProofs.Orbifold.QuaternionBundle
