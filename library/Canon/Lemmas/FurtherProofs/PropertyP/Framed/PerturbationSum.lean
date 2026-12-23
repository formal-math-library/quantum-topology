/-
Sums and multiples of perturbations of the equation of anti-self-duality.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.PerturbationSum.Basic

/-!
# Sums of perturbations

The sum of two perturbations of the equation of anti-self-duality, and the multiples of one by real
numbers, are perturbations.

## Main definitions

* The instances `Add` and `SMul ℝ` on `FurtherProofs.PropertyP.Perturbation e q`.

## Main results

* `FurtherProofs.PropertyP.orderSize_add_le`, `FurtherProofs.PropertyP.orderSize_smul`: the
  sizes of the derivatives of sums and multiples of forms.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x}

/-- The sizes of the derivatives of a sum of smooth forms. -/
private theorem sum_formSize_frameDeriv_add_le {a b : Fin 3 → M → ℍ[ℝ]}
    (ha : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i)) (hb : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (b i)) (x : M) :
    ∑ k, formSize (fun i => frameDeriv e k ((a + b) i)) x ≤
      ∑ k, formSize (fun i => frameDeriv e k (a i)) x +
        ∑ k, formSize (fun i => frameDeriv e k (b i)) x := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  refine le_trans (le_of_eq ?_) (formSize_add_le _ _ x)
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  exact frameDeriv_fun_add e k ((ha i).mdifferentiableAt (by simp))
    ((hb i).mdifferentiableAt (by simp))

/-- Multiples of smooth functions. -/
private theorem contMDiff_smul_form (c : ℝ) {f : M → ℍ[ℝ]} (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (c • f) :=
  (c • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hf

/-- The sizes of the derivatives of a multiple of a form. -/
private theorem sum_formSize_frameDeriv_smul (c : ℝ) {a : Fin 3 → M → ℍ[ℝ]}
    (ha : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i)) (x : M) :
    ∑ k, formSize (fun i => frameDeriv e k ((c • a) i)) x =
      ‖c‖ₑ * ∑ k, formSize (fun i => frameDeriv e k (a i)) x := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← formSize_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  exact frameDeriv_clm_apply e k (c • ContinuousLinearMap.id ℝ ℍ[ℝ])
    ((ha i).mdifferentiableAt (by simp))

section Order

variable [IsManifold I ∞ M]

/-- The sizes of the derivatives of all orders of a sum of smooth forms. -/
theorem orderSize_add_le (he : IsLocalFrameOn I E ∞ e univ) (m : ℕ) {a b : Fin 3 → M → ℍ[ℝ]}
    (ha : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i)) (hb : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (b i)) (x : M) :
    orderSize e m (a + b) x ≤ orderSize e m a x + orderSize e m b x := by
  induction m generalizing a b with
  | zero => exact formSize_add_le a b x
  | succ m ih =>
    have h1 : ∀ k, (fun j => frameDeriv e k ((a + b) j)) =
        (fun j => frameDeriv e k (a j)) + fun j => frameDeriv e k (b j) := fun k =>
      funext fun j => funext fun x => frameDeriv_fun_add e k ((ha j).mdifferentiableAt (by simp))
        ((hb j).mdifferentiableAt (by simp))
    have h2 : ∀ k, orderSize e m (fun j => frameDeriv e k ((a + b) j)) x ≤
        orderSize e m (fun j => frameDeriv e k (a j)) x +
          orderSize e m (fun j => frameDeriv e k (b j)) x := fun k => by
      rw [h1]
      exact ih (fun j => contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) (ha j))
        fun j => contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) (hb j)
    refine (add_le_add (ih ha hb) (Finset.sum_le_sum fun k _ => h2 k)).trans_eq ?_
    rw [Finset.sum_add_distrib, add_add_add_comm]
    rfl

/-- The sizes of the derivatives of all orders of a multiple of a smooth form. -/
theorem orderSize_smul (he : IsLocalFrameOn I E ∞ e univ) (m : ℕ) (c : ℝ) {a : Fin 3 → M → ℍ[ℝ]}
    (ha : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i)) (x : M) :
    orderSize e m (c • a) x = ‖c‖ₑ * orderSize e m a x := by
  induction m generalizing a with
  | zero => exact formSize_smul c a x
  | succ m ih =>
    have h1 : ∀ k, (fun j => frameDeriv e k ((c • a) j)) = c • fun j => frameDeriv e k (a j) :=
      fun k => funext fun j => funext fun x =>
        frameDeriv_clm_apply e k (c • ContinuousLinearMap.id ℝ ℍ[ℝ])
          ((ha j).mdifferentiableAt (by simp))
    have h2 : ∀ k, orderSize e m (fun j => frameDeriv e k ((c • a) j)) x =
        ‖c‖ₑ * orderSize e m (fun j => frameDeriv e k (a j)) x := fun k => by
      rw [h1]
      exact ih fun j => contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) (ha j)
    simp only [orderSize, ih ha, h2, mul_add, Finset.mul_sum]

end Order

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [IsManifold I ∞ M] {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M] in
private theorem measurable_formSize {a : Fin 4 → M → ℍ[ℝ]} (ha : IsConnection I q a) :
    Measurable (formSize a) :=
  Finset.measurable_fun_sum _ fun i _ => (ha i).1.continuous.enorm.measurable

/-- **Sums of perturbations.** -/
instance : Add (Perturbation (I := I) e q) where
  add P Q :=
    { toFun := fun A => P.toFun A + Q.toFun A
      deriv := fun A a => P.deriv A a + Q.deriv A a
      majorant := P.majorant + Q.majorant
      bound := P.bound + Q.bound
      support := P.support ∪ Q.support
      contMDiff := fun i hA => (P.contMDiff i hA).add (Q.contMDiff i hA)
      re_eq_zero := fun i x hA => by
        simp [P.re_eq_zero i x hA, Q.re_eq_zero i x hA]
      isTwisted := fun i hA g x => by
        simp only [Pi.add_apply, P.isTwisted i hA g x, Q.isTwisted i hA g x, mul_add, add_mul]
      eq_zero := fun i x hx => by
        simp [P.eq_zero i fun h => hx (Or.inl h), Q.eq_zero i fun h => hx (Or.inr h)]
      gaugeTransform := fun i x hA hu => by
        simp only [Pi.add_apply, P.gaugeTransform i x hA hu, Q.gaugeTransform i x hA hu, mul_add,
          add_mul]
      formSize_mul_sub_le := fun {A B f} x hA hB hf hfG => by
        refine le_trans (le_of_eq (congrFun (congrArg formSize ?_) x))
          ((formSize_add_le _ _ x).trans (add_le_add (P.formSize_mul_sub_le x hA hB hf hfG)
            (Q.formSize_mul_sub_le x hA hB hf hfG)))
        funext i y
        simp only [Pi.add_apply, mul_add, add_mul]
        abel
      formSize_le := fun x hA => (formSize_add_le _ _ x).trans
        (by rw [ENNReal.coe_add]; exact add_le_add (P.formSize_le x hA) (Q.formSize_le x hA))
      jetSize_le := fun x hA => (sum_formSize_frameDeriv_add_le (fun i => P.contMDiff i hA)
        (fun i => Q.contMDiff i hA) x).trans
          ((add_le_add (P.jetSize_le x hA) (Q.jetSize_le x hA)).trans_eq (by
            rw [ENNReal.coe_add, Majorant.add_toFun, add_add_add_comm]))
      contMDiff_deriv := fun i hA ha => (P.contMDiff_deriv i hA ha).add (Q.contMDiff_deriv i hA ha)
      deriv_add := fun hA ha hb => by
        rw [P.deriv_add hA ha hb, Q.deriv_add hA ha hb, add_add_add_comm]
      deriv_smul := fun c hA ha => by rw [P.deriv_smul c hA ha, Q.deriv_smul c hA ha, smul_add]
      formSize_deriv_le := fun x hA ha => (formSize_add_le _ _ x).trans
        (add_le_add (P.formSize_deriv_le x hA ha) (Q.formSize_deriv_le x hA ha))
      formSize_sub_le := fun {A a} x hA ha => by
        refine le_trans (le_of_eq (congrFun (congrArg formSize ?_) x))
          ((formSize_add_le _ _ x).trans ((add_le_add (P.formSize_sub_le x hA ha)
            (Q.formSize_sub_le x hA ha)).trans ?_))
        · abel
        · rw [Majorant.add_toFun, add_sq]
          exact add_le_add le_self_add le_rfl
      formSize_deriv_sub_le := fun {A a b} x hA ha hb => by
        refine le_trans (le_of_eq (congrFun (congrArg formSize ?_) x))
          ((formSize_add_le _ _ x).trans ((add_le_add (P.formSize_deriv_sub_le x hA ha hb)
            (Q.formSize_deriv_sub_le x hA ha hb)).trans ?_))
        · abel
        · rw [Majorant.add_toFun, Majorant.add_toFun, add_mul]
          exact add_le_add (mul_le_mul_right le_self_add _) (mul_le_mul_right le_add_self _)
      jetSize_deriv_le := fun {A a} x hA ha =>
        (sum_formSize_frameDeriv_add_le (fun i => P.contMDiff_deriv i hA ha)
          (fun i => Q.contMDiff_deriv i hA ha) x).trans
            ((add_le_add (P.jetSize_deriv_le x hA ha) (Q.jetSize_deriv_le x hA ha)).trans (by
              rw [add_add_add_comm]
              refine add_le_add le_rfl ?_
              rw [Majorant.add_toFun, Majorant.add_toFun, add_mul]
              exact add_le_add (mul_le_mul_right le_self_add _) (mul_le_mul_right le_add_self _)))
      formSize_secondDifference_le := fun {A a b c} x hA ha hb hc => by
        refine le_trans (le_of_eq (congrFun (congrArg formSize ?_) x))
          ((formSize_add_le _ _ x).trans ((add_le_add (P.formSize_secondDifference_le x hA ha hb hc)
            (Q.formSize_secondDifference_le x hA ha hb hc)).trans ?_))
        · abel
        · rw [Majorant.add_toFun, Majorant.add_toFun, Majorant.add_toFun, mul_add]
          exact add_le_add (mul_le_mul_left (mul_le_mul' le_self_add le_self_add) _)
            (mul_le_mul_left (mul_le_mul' le_add_self le_add_self) _)
      exists_isCompact := fun hK => by
        obtain ⟨L, hL, hP⟩ := P.exists_isCompact hK
        obtain ⟨L', hL', hQ⟩ := Q.exists_isCompact hK
        exact ⟨L ∪ L', hL.union hL', fun f h hfh x hx => congrArg₂ (· + ·)
          (hP f h (hfh.mono subset_union_left) hx) (hQ f h (hfh.mono subset_union_right) hx)⟩
      eLpNorm_six_le := fun {a} ha => by
        have h1 := measurable_formSize ha
        refine (eLpNorm_add_le (P.majorant.measurable h1).aestronglyMeasurable
          (Q.majorant.measurable h1).aestronglyMeasurable (by norm_num)).trans ?_
        rw [ENNReal.coe_add, add_mul]
        exact add_le_add (P.eLpNorm_six_le ha) (Q.eLpNorm_six_le ha)
      orderSize_le := fun m he => by
        obtain ⟨C, hC⟩ := P.orderSize_le m he
        obtain ⟨D, hD⟩ := Q.orderSize_le m he
        refine ⟨C + D, fun A x R hA hR h => (orderSize_add_le he m (fun i => P.contMDiff i hA)
          (fun i => Q.contMDiff i hA) x).trans ?_⟩
        rw [ENNReal.coe_add, add_mul]
        exact add_le_add (hC A x R hA hR fun i h1 h2 => le_self_add.trans (h i h1 h2))
          (hD A x R hA hR fun i h1 h2 => le_add_self.trans (h i h1 h2))
      orderSize_deriv_le := fun m he => by
        obtain ⟨C, hC⟩ := P.orderSize_deriv_le m he
        obtain ⟨D, hD⟩ := Q.orderSize_deriv_le m he
        refine ⟨C + D, fun A a x R B hA ha hR h h' => (orderSize_add_le he m
          (fun i => P.contMDiff_deriv i hA ha) (fun i => Q.contMDiff_deriv i hA ha) x).trans ?_⟩
        rw [ENNReal.coe_add, add_mul, add_mul]
        exact add_le_add (hC A a x R B hA ha hR (fun i h1 h2 => le_self_add.trans (h i h1 h2))
            fun i hi => le_self_add.trans (h' i hi))
          (hD A a x R B hA ha hR (fun i h1 h2 => le_add_self.trans (h i h1 h2))
            fun i hi => le_add_self.trans (h' i hi)) }

/-- **Multiples of perturbations.** -/
instance : SMul ℝ (Perturbation (I := I) e q) where
  smul c P :=
    have hc : ‖c‖ₑ ≤ ((1 + ‖c‖₊ : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_add]
      exact le_add_self
    have hc1 : 1 ≤ ((1 + ‖c‖₊ : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_add]
      exact le_self_add
    have hc2 : ‖c‖ₑ ≤ ((1 + ‖c‖₊ : ℝ≥0) : ℝ≥0∞) * ((1 + ‖c‖₊ : ℝ≥0) : ℝ≥0∞) :=
      hc.trans (le_mul_of_one_le_left' hc1)
    have hc3 : ‖c‖ₑ ≤ ((1 + ‖c‖₊ : ℝ≥0) : ℝ≥0∞) * ((1 + ‖c‖₊ : ℝ≥0) : ℝ≥0∞) *
        ((1 + ‖c‖₊ : ℝ≥0) : ℝ≥0∞) :=
      hc2.trans (le_mul_of_one_le_right' hc1)
    { toFun := fun A => c • P.toFun A
      deriv := fun A a => c • P.deriv A a
      majorant := (1 + ‖c‖₊ : ℝ≥0) • P.majorant
      bound := (1 + ‖c‖₊) * P.bound
      support := P.support
      contMDiff := fun i hA => contMDiff_smul_form c (P.contMDiff i hA)
      re_eq_zero := fun i x hA => by simp [P.re_eq_zero i x hA]
      isTwisted := fun i hA g x => by
        simp only [Pi.smul_apply, P.isTwisted i hA g x, mul_smul_comm, smul_mul_assoc]
      eq_zero := fun i x hx => by simp [P.eq_zero i hx]
      gaugeTransform := fun i x hA hu => by
        simp only [Pi.smul_apply, P.gaugeTransform i x hA hu, mul_smul_comm, smul_mul_assoc]
      formSize_mul_sub_le := fun {A B f} x hA hB hf hfG => by
        refine le_trans (le_of_eq ?_) (mul_le_mul' hc (P.formSize_mul_sub_le x hA hB hf hfG))
        rw [← formSize_smul]
        refine congrFun (congrArg formSize ?_) x
        funext i y
        simp only [Pi.smul_apply, mul_smul_comm, smul_mul_assoc, smul_sub]
      formSize_le := fun x hA => by
        rw [formSize_smul, ENNReal.coe_mul]
        exact mul_le_mul' hc (P.formSize_le x hA)
      jetSize_le := fun {A} x hA => by
        rw [sum_formSize_frameDeriv_smul c (fun i => P.contMDiff i hA), ENNReal.coe_mul,
          Majorant.smul_toFun, ← mul_add]
        exact mul_le_mul' hc (P.jetSize_le x hA)
      contMDiff_deriv := fun i hA ha => contMDiff_smul_form c (P.contMDiff_deriv i hA ha)
      deriv_add := fun hA ha hb => by rw [P.deriv_add hA ha hb, smul_add]
      deriv_smul := fun r hA ha => by rw [P.deriv_smul r hA ha, smul_comm]
      formSize_deriv_le := fun x hA ha => by
        rw [formSize_smul]
        exact mul_le_mul' hc (P.formSize_deriv_le x hA ha)
      formSize_sub_le := fun {A a} x hA ha => by
        rw [← smul_sub, ← smul_sub, formSize_smul, Majorant.smul_toFun, mul_pow,
          sq ((_ : ℝ≥0) : ℝ≥0∞)]
        exact mul_le_mul' hc2 (P.formSize_sub_le x hA ha)
      formSize_deriv_sub_le := fun {A a b} x hA ha hb => by
        rw [← smul_sub, formSize_smul, Majorant.smul_toFun, Majorant.smul_toFun, mul_mul_mul_comm]
        exact mul_le_mul' hc2 (P.formSize_deriv_sub_le x hA ha hb)
      jetSize_deriv_le := fun {A a} x hA ha => by
        rw [sum_formSize_frameDeriv_smul c (fun i => P.contMDiff_deriv i hA ha)]
        refine (mul_le_mul_right (P.jetSize_deriv_le x hA ha) _).trans ?_
        rw [mul_add, Majorant.smul_toFun, Majorant.smul_toFun, Majorant.smul_toFun,
          mul_mul_mul_comm]
        exact add_le_add (mul_le_mul' hc le_rfl) (mul_le_mul' hc2 le_rfl)
      formSize_secondDifference_le := fun {A a b d} x hA ha hb hd => by
        rw [← smul_sub, ← smul_sub, ← smul_add, formSize_smul, Majorant.smul_toFun,
          Majorant.smul_toFun, Majorant.smul_toFun]
        exact (mul_le_mul' hc3 (P.formSize_secondDifference_le x hA ha hb hd)).trans_eq (by ring)
      exists_isCompact := fun hK => by
        obtain ⟨L, hL, hP⟩ := P.exists_isCompact hK
        exact ⟨L, hL, fun f h hfh x hx => congrArg (_ * ·) (hP f h hfh hx)⟩
      eLpNorm_six_le := fun {a} ha => by
        refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := 1 + ‖c‖₊)
          (g := P.majorant.toFun (formSize a)) (ae_of_all _ fun x => le_rfl) 6).trans ?_
        rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, mul_assoc]
        exact mul_le_mul_right (P.eLpNorm_six_le ha) _
      orderSize_le := fun m he => by
        obtain ⟨C, hC⟩ := P.orderSize_le m he
        refine ⟨‖c‖₊ * C, fun A x R hA hR h => ?_⟩
        rw [orderSize_smul he m c fun i => P.contMDiff i hA, ENNReal.coe_mul, mul_assoc]
        exact mul_le_mul_right (hC A x R hA hR fun i h1 h2 =>
          (le_mul_of_one_le_left' hc1).trans (h i h1 h2)) _
      orderSize_deriv_le := fun m he => by
        obtain ⟨C, hC⟩ := P.orderSize_deriv_le m he
        refine ⟨‖c‖₊ * C, fun A a x R B hA ha hR h h' => ?_⟩
        rw [orderSize_smul he m c fun i => P.contMDiff_deriv i hA ha, ENNReal.coe_mul, mul_assoc,
          mul_assoc, ← mul_assoc (C : ℝ≥0∞)]
        exact mul_le_mul_right (hC A a x R B hA ha hR (fun i h1 h2 =>
          (le_mul_of_one_le_left' hc1).trans (h i h1 h2)) fun i hi =>
            (le_mul_of_one_le_left' hc1).trans (h' i hi)) _ }

namespace Perturbation

variable (P Q : Perturbation (I := I) e q) (c : ℝ) (A a : Fin 4 → M → ℍ[ℝ])

@[simp]
theorem add_toFun : (P + Q).toFun A = P.toFun A + Q.toFun A := rfl

@[simp]
theorem add_deriv : (P + Q).deriv A a = P.deriv A a + Q.deriv A a := rfl

@[simp]
theorem smul_toFun : (c • P).toFun A = c • P.toFun A := rfl

@[simp]
theorem smul_deriv : (c • P).deriv A a = c • P.deriv A a := rfl

@[simp]
theorem zero_toFun : (0 : Perturbation (I := I) e q).toFun A = 0 := rfl

@[simp]
theorem zero_deriv : (0 : Perturbation (I := I) e q).deriv A a = 0 := rfl

variable {P Q}

theorem hasCompactDomain_zero : (0 : Perturbation (I := I) e q).HasCompactDomain :=
  ⟨∅, isCompact_empty, fun _ _ _ => rfl⟩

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

end FurtherProofs.PropertyP
