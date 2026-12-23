/-
Sums and multiples of perturbations of the equation of anti-self-duality.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Perturbation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Torsion
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.OrderSize
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.PerturbationSum

/-!
# Sums of perturbations

The sum of two perturbations of the equation of anti-self-duality, and the multiples of one by real
numbers, are perturbations.

## Main definitions

* The instances `Add` and `SMul ℝ` on `FurtherProofs.Orbifold.Perturbation F`.
* `FurtherProofs.Orbifold.IsOrderBound`: constants for the derivatives of a given order.
* `FurtherProofs.Orbifold.Perturbation.rescale`: multiples with small averages.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.orderSize_const_smul`: the sizes of the derivatives of
  multiples of sections.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace Majorant)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless]

/-- The sizes of the derivatives of all orders of a multiple of a smooth section. -/
theorem MetricBundle.orderSize_const_smul {n : ℕ} {T : MetricFrame I M n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {f : M → V} (m : ℕ) (hf : F.IsSmooth f) (c : ℝ) (x : M) :
    F.orderSize m (fun y => c • f y) x = ‖c‖ₑ * F.orderSize m f x := by
  induction m generalizing V with
  | zero => exact enorm_smul c (f x)
  | succ m ih =>
    rw [orderSize_succ, orderSize_succ, funext fun y => gradient_const_smul (hf.isDiffAt y) c,
      ih (isSmooth_gradient hf), enorm_smul, mul_add]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] in
/-- The norm of a form is measurable. -/
private theorem measurable_enorm {a : M → FormSpace} (ha : F.IsConnection a) :
    Measurable fun y => ‖a y‖ₑ := by
  simpa only [ofReal_norm] using ha.1.continuous_norm.measurable.ennreal_ofReal

/-- **Sums of perturbations.** -/
instance : Add (Perturbation F) where
  add P Q :=
    { toFun := fun A => P.toFun A + Q.toFun A
      deriv := fun A a => P.deriv A a + Q.deriv A a
      majorant := P.majorant + Q.majorant
      bound := P.bound + Q.bound
      support := P.support ∪ Q.support
      isSmooth := fun hA => (P.isSmooth hA).add (Q.isSmooth hA)
      apply_zero := fun x hA => by
        simp [P.apply_zero x hA, Q.apply_zero x hA]
      re_eq_zero := fun x i hA => by
        simp [P.re_eq_zero x i hA, Q.re_eq_zero x i hA]
      eq_zero := fun hx => by
        simp [P.eq_zero fun h => hx (Or.inl h), Q.eq_zero fun h => hx (Or.inr h)]
      enorm_mul_sub_le := fun {A B f} x hA hB hf => by
        refine le_trans (le_of_eq (congrArg _ ?_)) ((enorm_add_le _ _).trans (add_le_add
          (P.enorm_mul_sub_le x hA hB hf) (Q.enorm_mul_sub_le x hA hB hf)))
        ext i : 1
        simp only [Pi.add_apply, PiLp.add_apply, mul_add, add_mul]
        abel
      enorm_le := fun x hA => (enorm_add_le _ _).trans
        (by rw [ENNReal.coe_add]; exact add_le_add (P.enorm_le x hA) (Q.enorm_le x hA))
      enorm_gradient_le := fun x hA => by
        have h := F.values.gradient_add ((P.isSmooth hA).isDiffAt x) ((Q.isSmooth hA).isDiffAt x)
        refine (congrArg enorm h).trans_le ((enorm_add_le _ _).trans ((add_le_add
          (P.enorm_gradient_le x hA) (Q.enorm_gradient_le x hA)).trans_eq ?_))
        rw [ENNReal.coe_add, Majorant.add_toFun, add_add_add_comm]
      isSmooth_deriv := fun hA ha => (P.isSmooth_deriv hA ha).add (Q.isSmooth_deriv hA ha)
      deriv_add := fun hA ha hb => by
        rw [P.deriv_add hA ha hb, Q.deriv_add hA ha hb, add_add_add_comm]
      deriv_smul := fun c hA ha => by rw [P.deriv_smul c hA ha, Q.deriv_smul c hA ha, smul_add]
      enorm_deriv_le := fun x hA ha => (enorm_add_le _ _).trans
        (add_le_add (P.enorm_deriv_le x hA ha) (Q.enorm_deriv_le x hA ha))
      enorm_sub_le := fun {A a} x hA ha => by
        refine le_trans (le_of_eq (congrArg _ ?_)) ((enorm_add_le _ _).trans ((add_le_add
          (P.enorm_sub_le x hA ha) (Q.enorm_sub_le x hA ha)).trans ?_))
        · simp only [Pi.add_apply]
          abel
        · rw [Majorant.add_toFun, add_sq]
          exact add_le_add le_self_add le_rfl
      enorm_deriv_sub_le := fun {A a b} x hA ha hb => by
        refine le_trans (le_of_eq (congrArg _ ?_)) ((enorm_add_le _ _).trans ((add_le_add
          (P.enorm_deriv_sub_le x hA ha hb) (Q.enorm_deriv_sub_le x hA ha hb)).trans ?_))
        · simp only [Pi.add_apply]
          abel
        · rw [Majorant.add_toFun, Majorant.add_toFun, add_mul]
          exact add_le_add (mul_le_mul_right le_self_add _) (mul_le_mul_right le_add_self _)
      enorm_gradient_deriv_le := fun {A a} x hA ha => by
        have h := F.values.gradient_add ((P.isSmooth_deriv hA ha).isDiffAt x)
          ((Q.isSmooth_deriv hA ha).isDiffAt x)
        refine (congrArg enorm h).trans_le ((enorm_add_le _ _).trans ((add_le_add
          (P.enorm_gradient_deriv_le x hA ha) (Q.enorm_gradient_deriv_le x hA ha)).trans ?_))
        rw [add_add_add_comm]
        refine add_le_add le_rfl ?_
        rw [Majorant.add_toFun, Majorant.add_toFun, add_mul]
        exact add_le_add (mul_le_mul_right le_self_add _) (mul_le_mul_right le_add_self _)
      enorm_secondDifference_le := fun {A a b c} x hA ha hb hc => by
        refine le_trans (le_of_eq (congrArg _ ?_)) ((enorm_add_le _ _).trans ((add_le_add
          (P.enorm_secondDifference_le x hA ha hb hc)
            (Q.enorm_secondDifference_le x hA ha hb hc)).trans ?_))
        · simp only [Pi.add_apply]
          abel
        · rw [Majorant.add_toFun, Majorant.add_toFun, Majorant.add_toFun, mul_add]
          exact add_le_add (mul_le_mul_left (mul_le_mul' le_self_add le_self_add) _)
            (mul_le_mul_left (mul_le_mul' le_add_self le_add_self) _)
      exists_isCompact := fun hK => by
        obtain ⟨L, hL, hP⟩ := P.exists_isCompact hK
        obtain ⟨L', hL', hQ⟩ := Q.exists_isCompact hK
        exact ⟨L ∪ L', hL.union hL', fun f h hfh x hx => congrArg₂ (· + ·)
          (hP f h (hfh.mono subset_union_left) hx) (hQ f h (hfh.mono subset_union_right) hx)⟩
      eLpNorm_six_le := fun {a} ha => by
        have h1 := measurable_enorm ha
        refine (eLpNorm_add_le (P.majorant.measurable h1).aestronglyMeasurable
          (Q.majorant.measurable h1).aestronglyMeasurable (by norm_num)).trans ?_
        rw [ENNReal.coe_add, add_mul]
        exact add_le_add (P.eLpNorm_six_le ha) (Q.eLpNorm_six_le ha)
      orderSize_le := fun m => by
        obtain ⟨C, hC⟩ := P.orderSize_le m
        obtain ⟨D, hD⟩ := Q.orderSize_le m
        refine ⟨C + D, fun A x R hA hR h => (MetricBundle.orderSize_add_le m (P.isSmooth hA)
          (Q.isSmooth hA) x).trans ?_⟩
        rw [ENNReal.coe_add, add_mul]
        exact add_le_add (hC A x R hA hR fun i h1 h2 => le_self_add.trans (h i h1 h2))
          (hD A x R hA hR fun i h1 h2 => le_add_self.trans (h i h1 h2))
      orderSize_deriv_le := fun m => by
        obtain ⟨C, hC⟩ := P.orderSize_deriv_le m
        obtain ⟨D, hD⟩ := Q.orderSize_deriv_le m
        refine ⟨C + D, fun A a x R B hA ha hR h h' => (MetricBundle.orderSize_add_le m
          (P.isSmooth_deriv hA ha) (Q.isSmooth_deriv hA ha) x).trans ?_⟩
        rw [ENNReal.coe_add, add_mul, add_mul]
        exact add_le_add (hC A a x R B hA ha hR (fun i h1 h2 => le_self_add.trans (h i h1 h2))
            fun i hi => le_self_add.trans (h' i hi))
          (hD A a x R B hA ha hR (fun i h1 h2 => le_add_self.trans (h i h1 h2))
            fun i hi => le_add_self.trans (h' i hi)) }

/-- The derivatives of order `m` of the terms `f A` and `f' A a` are bounded by averages `J` of the
derivatives of the forms, with the constant `C`. -/
structure IsOrderBound (F : QuaternionBundle T) (J : Majorant T.volume)
    (f : (M → FormSpace) → M → FormSpace) (f' : (M → FormSpace) → (M → FormSpace) → M → FormSpace)
    (m : ℕ) (C : ℝ≥0) : Prop where
  orderSize_le {A : M → FormSpace} {x : M} {R : ℝ≥0} : F.IsConnection A → 1 ≤ R →
    (∀ i, 1 ≤ i → i ≤ m → J.toFun (F.forms.orderSize i A) x ≤ R ^ i) →
      F.values.orderSize m (f A) x ≤ C * R ^ m
  orderSize_deriv_le {A a : M → FormSpace} {x : M} {R B : ℝ≥0} : F.IsConnection A →
    F.IsConnection a → 1 ≤ R →
    (∀ i, 1 ≤ i → i ≤ m → J.toFun (F.forms.orderSize i A) x ≤ R ^ i) →
    (∀ i ≤ m, J.toFun (F.forms.orderSize i a) x ≤ B * R ^ i) →
      F.values.orderSize m (f' A a) x ≤ C * B * R ^ m

namespace Perturbation

variable (P : Perturbation F)

omit [I.Boundaryless] in
theorem exists_isOrderBound (m : ℕ) :
    ∃ C : ℝ≥0, IsOrderBound F P.majorant P.toFun P.deriv m C := by
  obtain ⟨C, hC⟩ := P.orderSize_le m
  obtain ⟨D, hD⟩ := P.orderSize_deriv_le m
  refine ⟨C + D, fun hA hR h => (hC _ _ _ hA hR h).trans ?_,
    fun hA ha hR h h' => (hD _ _ _ _ _ hA ha hR h h').trans ?_⟩
  · exact mul_le_mul' (ENNReal.coe_le_coe.2 le_self_add) le_rfl
  · exact mul_le_mul' (mul_le_mul' (ENNReal.coe_le_coe.2 le_add_self) le_rfl) le_rfl

end Perturbation

theorem IsOrderBound.smul {P : Perturbation F} {m : ℕ} {C : ℝ≥0}
    (h : IsOrderBound F P.majorant P.toFun P.deriv m C) (c : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    IsOrderBound F (t • P.majorant) (fun A => c • P.toFun A) (fun A a => c • P.deriv A a) m
      (‖c‖₊ * C * (1 + t⁻¹) ^ (m + 1)) := by
  obtain ⟨s, hst⟩ : ∃ s, s = 1 + t⁻¹ := ⟨_, rfl⟩
  have hs : 1 ≤ s := hst ▸ le_self_add
  rw [← hst]
  have h1 {y : ℝ≥0∞} {z : ℝ≥0} (hy : t * y ≤ z) : y ≤ (s * z : ℝ≥0) := by
    rw [ENNReal.mul_le_iff_le_inv (ENNReal.coe_ne_zero.2 ht.ne') ENNReal.coe_ne_top,
      ← ENNReal.coe_inv ht.ne', ← ENNReal.coe_mul] at hy
    exact hy.trans (ENNReal.coe_le_coe.2 (mul_le_mul' (hst ▸ le_add_self) le_rfl))
  have hA {A : M → FormSpace} {x : M} {R : ℝ≥0}
      (hR : ∀ i, 1 ≤ i → i ≤ m → (t • P.majorant).toFun (F.forms.orderSize i A) x ≤ R ^ i) (i : ℕ)
      (hi : 1 ≤ i) (him : i ≤ m) :
      P.majorant.toFun (F.forms.orderSize i A) x ≤ ((s * R : ℝ≥0) : ℝ≥0∞) ^ i := by
    refine (h1 (z := R ^ i) (by exact_mod_cast hR i hi him)).trans ?_
    rw [← ENNReal.coe_pow, mul_pow]
    exact ENNReal.coe_le_coe.2 (mul_le_mul' (le_self_pow₀ hs (by omega)) le_rfl)
  constructor
  · intro A x R hA' hR h2
    refine (MetricBundle.orderSize_const_smul m (P.isSmooth hA') c x).trans_le ?_
    refine (mul_le_mul' le_rfl (h.orderSize_le hA' (one_le_mul hs hR) (hA h2))).trans ?_
    have h4 : ‖c‖₊ * (C * (s * R) ^ m) ≤ ‖c‖₊ * C * s ^ (m + 1) * R ^ m :=
      (show _ = ‖c‖₊ * C * s ^ m * R ^ m by ring).trans_le (by gcongr; simp)
    rw [enorm_eq_nnnorm]
    exact_mod_cast h4
  · intro A a x R B hA' ha hR h2 h3
    refine (MetricBundle.orderSize_const_smul m (P.isSmooth_deriv hA' ha) c x).trans_le ?_
    refine (mul_le_mul' le_rfl (h.orderSize_deriv_le (B := s * B) hA' ha (one_le_mul hs hR)
      (hA h2) fun i hi => ?_)).trans ?_
    · refine (h1 (z := B * R ^ i) (by exact_mod_cast h3 i hi)).trans ?_
      have h4 : s * (B * R ^ i) ≤ s * B * (s * R) ^ i := by
        rw [mul_assoc, mul_pow]
        gcongr
        exact le_mul_of_one_le_left' (one_le_pow₀ hs)
      exact_mod_cast h4
    · have h4 : ‖c‖₊ * (C * (s * B) * (s * R) ^ m) = ‖c‖₊ * C * s ^ (m + 1) * B * R ^ m := by
        ring
      rw [enorm_eq_nnnorm]
      exact_mod_cast h4.le

/-- **Multiples of perturbations.**  The averages of the multiple by `c` are those of the
perturbation multiplied by `t`.  Small multiples have small averages. -/
def Perturbation.rescale (P : Perturbation F) (c : ℝ) {t : ℝ≥0} (ht : 0 < t) (h1 : ‖c‖₊ ≤ t)
    (h3 : ‖c‖₊ ≤ t ^ 3) : Perturbation F :=
  have hc : ‖c‖ₑ ≤ t := ENNReal.coe_le_coe.2 h1
  have hc3 : ‖c‖ₑ ≤ t * t * t := by
    have h : ‖c‖₊ ≤ t * t * t := h3.trans_eq (by ring)
    exact_mod_cast h
  have hc2 : ‖c‖ₑ ≤ t * t := by
    have h : ‖c‖₊ ≤ t * t := by
      rcases le_total t 1 with ht' | ht'
      · exact h3.trans_eq (pow_succ t 2) |>.trans (mul_le_of_le_one_right' ht') |>.trans_eq (sq t)
      · exact h1.trans (le_mul_of_one_le_left' ht')
    exact_mod_cast h
  { toFun := fun A => c • P.toFun A
    deriv := fun A a => c • P.deriv A a
    majorant := t • P.majorant
    bound := t * P.bound
    support := P.support
    isSmooth := fun hA => (P.isSmooth hA).const_smul c
    apply_zero := fun x hA => by simp [P.apply_zero x hA]
    re_eq_zero := fun x i hA => by simp [P.re_eq_zero x i hA]
    eq_zero := fun hx => by simp [P.eq_zero hx]
    enorm_mul_sub_le := fun {A B f} x hA hB hf => by
      refine le_trans (le_of_eq ?_) (mul_le_mul' hc (P.enorm_mul_sub_le x hA hB hf))
      rw [← enorm_smul]
      refine congrArg _ ?_
      ext i : 1
      simp only [Pi.smul_apply, PiLp.smul_apply, mul_smul_comm, smul_mul_assoc, smul_sub]
    enorm_le := fun x hA => by
      rw [Pi.smul_apply, enorm_smul, ENNReal.coe_mul]
      exact mul_le_mul' hc (P.enorm_le x hA)
    enorm_gradient_le := fun {A} x hA => by
      have h := F.values.gradient_const_smul ((P.isSmooth hA).isDiffAt x) c
      refine (congrArg enorm h).trans_le ?_
      rw [enorm_smul, ENNReal.coe_mul, Majorant.smul_toFun, ← mul_add]
      exact mul_le_mul' hc (P.enorm_gradient_le x hA)
    isSmooth_deriv := fun hA ha => (P.isSmooth_deriv hA ha).const_smul c
    deriv_add := fun hA ha hb => by rw [P.deriv_add hA ha hb, smul_add]
    deriv_smul := fun r hA ha => by rw [P.deriv_smul r hA ha, smul_comm]
    enorm_deriv_le := fun x hA ha => by
      rw [Pi.smul_apply, enorm_smul]
      exact mul_le_mul' hc (P.enorm_deriv_le x hA ha)
    enorm_sub_le := fun {A a} x hA ha => by
      simp only [Pi.smul_apply]
      rw [← smul_sub, ← smul_sub, enorm_smul, Majorant.smul_toFun, mul_pow, sq (t : ℝ≥0∞)]
      exact mul_le_mul' hc2 (P.enorm_sub_le x hA ha)
    enorm_deriv_sub_le := fun {A a b} x hA ha hb => by
      simp only [Pi.smul_apply]
      rw [← smul_sub, enorm_smul, Majorant.smul_toFun, Majorant.smul_toFun, mul_mul_mul_comm]
      exact mul_le_mul' hc2 (P.enorm_deriv_sub_le x hA ha hb)
    enorm_gradient_deriv_le := fun {A a} x hA ha => by
      have h := F.values.gradient_const_smul ((P.isSmooth_deriv hA ha).isDiffAt x) c
      refine (congrArg enorm h).trans_le ?_
      rw [enorm_smul]
      refine (mul_le_mul_right (P.enorm_gradient_deriv_le x hA ha) _).trans ?_
      rw [mul_add, Majorant.smul_toFun, Majorant.smul_toFun, Majorant.smul_toFun,
        mul_mul_mul_comm]
      exact add_le_add (mul_le_mul' hc le_rfl) (mul_le_mul' hc2 le_rfl)
    enorm_secondDifference_le := fun {A a b d} x hA ha hb hd => by
      simp only [Pi.smul_apply]
      rw [← smul_sub, ← smul_sub, ← smul_add, enorm_smul, Majorant.smul_toFun,
        Majorant.smul_toFun, Majorant.smul_toFun]
      exact (mul_le_mul' hc3 (P.enorm_secondDifference_le x hA ha hb hd)).trans_eq (by ring)
    exists_isCompact := fun hK => by
      obtain ⟨L, hL, hP⟩ := P.exists_isCompact hK
      exact ⟨L, hL, fun f h hfh x hx => congrArg (_ * ·) (hP f h hfh hx)⟩
    eLpNorm_six_le := fun {a} ha => by
      refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := t)
        (g := P.majorant.toFun fun y => ‖a y‖ₑ) (ae_of_all _ fun x => le_rfl) 6).trans ?_
      rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, mul_assoc]
      exact mul_le_mul_right (P.eLpNorm_six_le ha) _
    orderSize_le := fun m =>
      let ⟨_, hC⟩ := P.exists_isOrderBound m
      ⟨_, fun _ _ _ => (hC.smul c ht).orderSize_le⟩
    orderSize_deriv_le := fun m =>
      let ⟨_, hC⟩ := P.exists_isOrderBound m
      ⟨_, fun _ _ _ _ _ => (hC.smul c ht).orderSize_deriv_le⟩ }

instance : SMul ℝ (Perturbation F) where
  smul c P := P.rescale c (t := 1 + ‖c‖₊) (by positivity) le_add_self
    (le_add_self.trans (le_self_pow₀ le_self_add three_ne_zero))

namespace Perturbation

variable (P Q : Perturbation F) (c : ℝ) (A a : M → FormSpace)

@[simp]
theorem add_toFun : (P + Q).toFun A = P.toFun A + Q.toFun A := rfl

@[simp]
theorem add_deriv : (P + Q).deriv A a = P.deriv A a + Q.deriv A a := rfl

@[simp]
theorem smul_toFun : (c • P).toFun A = c • P.toFun A := rfl

@[simp]
theorem smul_deriv : (c • P).deriv A a = c • P.deriv A a := rfl

omit [I.Boundaryless] in
@[simp]
theorem zero_toFun : (0 : Perturbation F).toFun A = 0 := rfl

omit [I.Boundaryless] in
@[simp]
theorem zero_deriv : (0 : Perturbation F).deriv A a = 0 := rfl

variable {P Q}

theorem HasCompactDomain.add (hP : P.HasCompactDomain) (hQ : Q.HasCompactDomain) :
    (P + Q).HasCompactDomain := by
  obtain ⟨K, hK, hPK⟩ := hP
  obtain ⟨L, hL, hQL⟩ := hQ
  exact ⟨K ∪ L, hK.union hL, fun f h hfh => congrArg₂ (· + ·)
    (hPK f h (hfh.mono subset_union_left)) (hQL f h (hfh.mono subset_union_right))⟩

theorem HasCompactDomain.smul (hP : P.HasCompactDomain) (c : ℝ) : (c • P).HasCompactDomain := by
  obtain ⟨K, hK, hPK⟩ := hP
  exact ⟨K, hK, fun f h hfh => congrArg (fun (u : M → ℝ≥0∞) x => _ * u x) (hPK f h hfh)⟩

end Perturbation

end FurtherProofs.Orbifold
