/-
The term of the parallel circles of a flat tube as a perturbation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TermEstimates
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeMajorant

/-!
# The term of the parallel circles is a perturbation

The holonomies around the circles parallel to the axis of a flat tube give a term of the equation of
anti-self-duality.  With the integrals over the circles as a majorant it is a perturbation, with
support in a shell of the tube.

## Main result

* `FurtherProofs.InstantonKnot.FlatTube.exists_perturbation`
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {ℓ c σ ρ R r : ℝ}

omit [FiniteDimensional ℝ E] in
/-- Values of the deformation operator are imaginary if they are so in a gauge. -/
theorem QuaternionBundle.re_eq_zero_of_values_turn (F : QuaternionBundle T) {k : T.Index} {x : M}
    {a : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (h : ∀ i, (F.values.turn k x a i).re = 0) (i : Fin 4) :
    (a i).re = 0 := by
  have h1 : (PropertyP.valueTurn (T.turn k x)).mulVec (fun j => (a j).re) = 0 := by
    funext i
    have h2 := h i
    rw [MetricBundle.values_turn_apply] at h2
    simpa [Matrix.mulVec, dotProduct, F.re_turn, Fin.sum_univ_four] using h2
  have h2 := congrArg (PropertyP.valueTurn (T.turn k x)).transpose.mulVec h1
  rw [Matrix.mulVec_mulVec, mul_eq_one_comm.1 (valueTurn_mul_transpose (T.turn_mem k x)),
    Matrix.one_mulVec, Matrix.mulVec_zero] at h2
  exact congrFun h2 i

namespace FlatTube

variable (U : FlatTube T ℓ c σ ρ) {F : QuaternionBundle T}
  (A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ])

omit [FiniteDimensional ℝ E] in
theorem circleTerm_of_notMem {x : M} (hx : x ∉ U.shell R) : U.circleTerm F R r A x = 0 := by
  rw [circleTerm, MetricBundle.ofGauge, indicator_of_notMem hx]

omit [FiniteDimensional ℝ E] in
/-- The term has no part which is a section. -/
private theorem circleTerm_apply_zero (hσ : σ < R / 2) (hR : R < ρ) (x : M) :
    U.circleTerm F R r A x 0 = 0 := by
  by_cases hx : x ∈ U.shell R
  · have hx' : x ∈ T.source U.gauge := by
      obtain ⟨v, hv, rfl⟩ := hx
      exact U.map_mem ⟨hσ.trans_le hv.1, hv.2.trans_lt hR⟩
    have h := F.isParallel_values_proj.turn hx' (U.circleTerm F R r A x)
    rw [circleTerm, MetricBundle.ofGauge, indicator_of_mem hx,
      LinearIsometryEquiv.apply_symm_apply] at h
    rw [circleTerm, MetricBundle.ofGauge, indicator_of_mem hx]
    refine (F.turn U.gauge x).injective (h.trans ?_)
    simp
  · rw [U.circleTerm_of_notMem A hx, PiLp.zero_apply]

omit [FiniteDimensional ℝ E] in
/-- The term is imaginary. -/
theorem re_circleTerm (x : M) (i : Fin 4) : (U.circleTerm F R r A x i).re = 0 := by
  by_cases hx : x ∈ U.shell R
  · refine F.re_eq_zero_of_values_turn (k := U.gauge) (x := x) (fun i => ?_) i
    rw [circleTerm, MetricBundle.ofGauge, indicator_of_mem hx, LinearIsometryEquiv.apply_symm_apply]
    by_cases hi : i = 1
    · subst hi
      simp [rotationAxis]
    · simp [hi]
  · rw [U.circleTerm_of_notMem A hx, PiLp.zero_apply, Quaternion.re_zero]

/-- **The term of the parallel circles is a perturbation.** -/
theorem exists_perturbation [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
    [BorelSpace M] (F : QuaternionBundle T) (hℓ : 0 < ℓ) (hc : 0 < c)
    (hR0 : 0 < R) (hσ : σ < R / 2) (hR : R < ρ) (hr : 0 < r) : ∃ P : Perturbation F,
      DependsOn P.majorant.toFun (U.shell R) ∧ P.support = U.shell R ∧
        ∀ A, P.toFun A = U.circleTerm F R r A := by
  obtain ⟨χ, hχ⟩ := exists_isShellWeight hσ hR
  have hG := hasBoundedDerivs_axisField hR0 hr
  obtain ⟨D, hD⟩ := U.exists_enorm_path_le (F := F) hχ hℓ hσ hR
  obtain ⟨C₀, h₀⟩ := (hG 0).exists_enorm_le
  obtain ⟨C₁, h₁⟩ := (hG 1).fderiv.exists_enorm_le
  obtain ⟨C₂, h₂⟩ := exists_enorm_sub_sub_fderiv_le (hG 2)
  obtain ⟨C₃, h₃⟩ := (hG 2).fderiv.exists_enorm_sub_le
  obtain ⟨C₄, h₄⟩ := (hG 3).fderiv.exists_enorm_secondDifference_le
  obtain ⟨C₅, h₅⟩ := U.exists_enorm_mul_circleTerm_sub_le (F := F) hℓ hc hR0 hσ hR hr
  obtain ⟨C₆, h₆⟩ := U.exists_orderSize_one_term_le (F := F) hχ hℓ hR0 hσ hR hr
  obtain ⟨C₇, h₇⟩ := U.exists_orderSize_one_termDeriv_le (F := F) hχ hℓ hR0 hσ hR hr
  obtain ⟨C₈, h₈⟩ := U.exists_eLpNorm_six_shellAverage_le F.forms hℓ hc hσ hR
  obtain ⟨L, hL1, hL⟩ : ∃ L : ℝ≥0, 1 ≤ L ∧ ∀ i : Fin 7, ![C₁, C₂, C₃, C₄, C₅, C₆, C₇] i ≤ L :=
    ⟨1 + Finset.univ.sup ![C₁, C₂, C₃, C₄, C₅, C₆, C₇], le_self_add,
      fun i => (Finset.le_sup (Finset.mem_univ i)).trans le_add_self⟩
  set K := L * (1 + D)
  have hLK : L ≤ K := le_mul_of_one_le_right' le_self_add
  set J : PropertyP.Majorant T.volume := K • U.majorant hℓ hc hσ hR
  have hJ {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : R / 2 ≤ ‖v.2‖) (hv' : ‖v.2‖ ≤ R)
      (f : M → ℝ≥0∞) : J.toFun f (U.map v) = K * U.average f v.2 :=
    congrArg ((K : ℝ≥0∞) * ·) (U.shellAverage_map hσ hR hv hv' f)
  have hpath {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : R / 2 ≤ ‖v.2‖) (hv' : ‖v.2‖ ≤ R)
      {a : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (ha : F.IsConnection a) :
      L * ‖((0 : EuclideanSpace ℝ (Fin 3)), U.path F χ a v)‖ₑ ≤
        J.toFun (fun y => ‖a y‖ₑ) (U.map v) := by
    rw [hJ hv hv', ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul' le_rfl ((hD a ha.1 v hv hv').trans
      (mul_le_mul' (ENNReal.coe_le_coe.2 le_add_self) le_rfl))
  have hord {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]} {x : M} (hx : x ∉ U.shell R) (m : ℕ) :
      F.values.orderSize m (U.spread F R h) x = 0 :=
    MetricBundle.orderSize_eq_zero_of_notMem_tsupport m fun h' => hx (closure_minimal
      (fun y (hy : U.spread F R h y ≠ 0) => by_contra fun h' => hy (U.spread_of_notMem F h' _))
        (U.isCompact_shell hℓ hσ hR).isClosed h')
  have hgrad (f : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (x : M) :
      ‖F.values.gradient f x‖ₑ ≤ F.values.orderSize 1 f x := by
    rw [MetricBundle.orderSize_succ]
    exact le_add_self
  have hle {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : R / 2 ≤ ‖v.2‖) (hv' : ‖v.2‖ ≤ R)
      (f : M → ℝ≥0∞) : U.average f v.2 ≤ J.toFun f (U.map v) :=
    (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2 (hL1.trans hLK))).trans_eq (hJ hv hv' f).symm
  have hdom (f h : M → ℝ≥0∞) (hfh : EqOn f h (U.shell R)) : J.toFun f = J.toFun h :=
    funext fun x => congrArg ((K : ℝ≥0∞) * ·) (congrFun (indicator_congr (s := U.shell R)
      (f := fun x => U.average f (U.coord x).2) (g := fun x => U.average h (U.coord x).2) (by
        rintro _ ⟨v, hv, rfl⟩
        dsimp only
        rw [U.coord_map_snd ⟨hσ.trans_le hv.1, hv.2.trans_lt hR⟩]
        exact lintegral_congr fun s => hfh ⟨(s, v.2), hv, rfl⟩)) x)
  let P : Perturbation F :=
    { toFun := U.circleTerm F R r
      deriv := fun A a => U.spread F R (U.termDeriv F R r χ A a)
      majorant := J
      bound := C₀ + L + K * C₈
      support := U.shell R
      isSmooth := fun hA => U.isSmooth_circleTerm hℓ hR0 hσ hR hr hA
      apply_zero := fun x _ => U.circleTerm_apply_zero _ hσ hR x
      re_eq_zero := fun x i _ => U.re_circleTerm _ x i
      eq_zero := fun hx => U.circleTerm_of_notMem _ hx
      enorm_mul_sub_le := fun {A B f} x hA hB hf => by
        by_cases hx : x ∈ U.shell R
        · obtain ⟨v, hv, rfl⟩ := hx
          rw [hJ hv.1 hv.2]
          exact (h₅ A B f hA hB hf v hv.1 hv.2).trans
            (mul_le_mul' (ENNReal.coe_le_coe.2 ((hL 4).trans hLK)) le_rfl)
        · refine (congrArg enorm (PiLp.ext fun i => ?_)).trans_le
            ((enorm_zero (E := PiLp 2 fun _ : Fin 4 => ℍ[ℝ])).trans_le zero_le)
          simp [U.circleTerm_of_notMem _ hx]
      enorm_le := fun {A} x hA => by
        rw [← U.spread_term hχ hσ hR hA]
        exact U.enorm_spread_le F hσ hR fun v _ _ _ => (h₀ _).trans
          (ENNReal.coe_le_coe.2 (le_self_add.trans le_self_add))
      enorm_gradient_le := fun {A} x hA => by
        rw [← U.spread_term hχ hσ hR hA]
        refine (hgrad _ x).trans ?_
        by_cases hx : x ∈ U.shell R
        · obtain ⟨v, hv, rfl⟩ := hx
          rw [hJ hv.1 hv.2]
          refine (h₆ A hA.1 v hv.1 hv.2).trans ((mul_one_add _ _).trans_le (add_le_add
            (ENNReal.coe_le_coe.2 ((hL 5).trans (le_add_self.trans le_self_add)))
            (mul_le_mul' (ENNReal.coe_le_coe.2 ((hL 5).trans hLK)) le_rfl)))
        · rw [hord hx]
          exact zero_le
      isSmooth_deriv := fun hA ha =>
        U.isSmooth_spread F hℓ hσ hR (U.isShellFunction_termDeriv hχ hR0 hr hA.1 ha.1)
      deriv_add := fun {A a b} hA ha hb => by
        rw [← U.spread_add]
        refine congrArg (U.spread F R) (funext fun v => ?_)
        rw [Pi.add_apply, termDeriv, termDeriv, termDeriv, U.path_add hχ ha.1 hb.1, ← map_add,
          Prod.mk_add_mk, add_zero]
      deriv_smul := fun {A a} t hA ha => by
        rw [← U.spread_smul]
        refine congrArg (U.spread F R) (funext fun v => ?_)
        rw [Pi.smul_apply, termDeriv, termDeriv, U.path_smul hχ t ha.1, ← map_smul, Prod.smul_mk,
          smul_zero]
      enorm_deriv_le := fun {A a} x hA ha => by
        refine U.enorm_spread_le F hσ hR fun v hv hv' hx => ?_
        rw [← hx]
        exact (ContinuousLinearMap.le_opENorm _ _).trans ((mul_le_mul' ((h₁ _).trans
          (ENNReal.coe_le_coe.2 (hL 0))) le_rfl).trans (hpath hv hv' ha))
      enorm_sub_le := fun {A a} x hA ha => by
        rw [← U.spread_term hχ hσ hR (hA.add ha), ← U.spread_term hχ hσ hR hA, ← Pi.sub_apply,
          ← Pi.sub_apply, ← U.spread_sub, ← U.spread_sub]
        refine U.enorm_spread_le F hσ hR fun v hv hv' hx => ?_
        rw [← hx]
        have h := h₂ (U.state F χ A v) (0, U.path F χ a v)
        rw [← U.state_add hχ hA.1 ha.1] at h
        refine h.trans (le_trans ?_ (pow_le_pow_left' (hpath hv hv' ha) 2))
        rw [mul_pow]
        exact mul_le_mul' ((ENNReal.coe_le_coe.2 (hL 1)).trans
          (le_self_pow (ENNReal.one_le_coe_iff.2 hL1) two_ne_zero)) le_rfl
      enorm_deriv_sub_le := fun {A a b} x hA ha hb => by
        rw [← Pi.sub_apply, ← U.spread_sub]
        refine U.enorm_spread_le F hσ hR fun v hv hv' hx => ?_
        rw [← hx, Pi.sub_apply, termDeriv, termDeriv, U.state_add hχ hA.1 hb.1, ← sub_apply]
        refine (ContinuousLinearMap.le_opENorm _ _).trans ((mul_le_mul' (h₃ _ _) le_rfl).trans
          (le_trans ?_ (mul_le_mul' (hpath hv hv' hb) (hpath hv hv' ha))))
        exact mul_le_mul' (mul_le_mul' (ENNReal.coe_le_coe.2 (hL 2)) le_rfl)
          (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2 hL1))
      enorm_gradient_deriv_le := fun {A a} x hA ha => by
        refine (hgrad _ x).trans ?_
        by_cases hx : x ∈ U.shell R
        · obtain ⟨v, hv, rfl⟩ := hx
          refine (h₇ A a hA.1 ha.1 v hv.1 hv.2).trans ((mul_le_mul'
            (ENNReal.coe_le_coe.2 ((hL 6).trans hLK)) le_rfl).trans ?_)
          rw [hJ hv.1 hv.2, hJ hv.1 hv.2, mul_add, ← mul_assoc]
          exact add_le_add le_rfl (mul_le_mul' le_rfl (hle hv.1 hv.2 _))
        · rw [hord hx]
          exact zero_le
      enorm_secondDifference_le := fun {A a b c} x hA ha hb hc => by
        rw [← Pi.sub_apply, ← Pi.sub_apply, ← Pi.add_apply, ← U.spread_sub, ← U.spread_sub,
          ← U.spread_add]
        refine U.enorm_spread_le F hσ hR fun v hv hv' hx => ?_
        rw [← hx, Pi.add_apply, Pi.sub_apply, Pi.sub_apply, termDeriv, termDeriv, termDeriv,
          termDeriv, U.state_add hχ (hA.add hb).1 hc.1, U.state_add hχ hA.1 hb.1,
          U.state_add hχ hA.1 hc.1, ← sub_apply, ← sub_apply, ← add_apply]
        refine (ContinuousLinearMap.le_opENorm _ _).trans ((mul_le_mul' (h₄ _ _ _) le_rfl).trans
          (le_trans ?_ (mul_le_mul' (mul_le_mul' (hpath hv hv' hb) (hpath hv hv' hc))
            (hpath hv hv' ha))))
        have h1 := ENNReal.one_le_coe_iff.2 hL1
        exact mul_le_mul' (mul_le_mul' (mul_le_mul' (ENNReal.coe_le_coe.2 (hL 3)) le_rfl)
          (le_mul_of_one_le_left' h1)) (le_mul_of_one_le_left' h1)
      exists_isCompact := fun {L} hL => ⟨U.shell R, U.isCompact_shell hℓ hσ hR,
        fun f h hfh x _ => congrFun (hdom f h hfh) x⟩
      eLpNorm_six_le := fun {a} ha => by
        refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := K)
          (g := U.shellAverage R fun y => ‖a y‖ₑ) (ae_of_all _ fun x => le_rfl) 6).trans ?_
        rw [ENNReal.smul_def, smul_eq_mul]
        refine (mul_le_mul' le_rfl (h₈ a ha.1)).trans ?_
        rw [← mul_assoc, ← ENNReal.coe_mul]
        exact mul_le_mul' (ENNReal.coe_le_coe.2 le_add_self) le_rfl
      orderSize_le := fun m => by
        obtain ⟨C, hC⟩ := U.exists_orderSize_term_le (F := F) hχ hℓ hR0 hσ hR hr m
        refine ⟨C, fun A x Q hA hQ h => ?_⟩
        rw [← U.spread_term hχ hσ hR hA]
        by_cases hx : x ∈ U.shell R
        · obtain ⟨v, hv, rfl⟩ := hx
          exact hC A hA.1 v hv.1 hv.2 Q hQ fun i hi hi' => (hle hv.1 hv.2 _).trans (h i hi hi')
        · rw [hord hx]
          exact zero_le
      orderSize_deriv_le := fun m => by
        obtain ⟨C, hC⟩ := U.exists_orderSize_termDeriv_le (F := F) hχ hℓ hR0 hσ hR hr m
        refine ⟨C, fun A a x Q B hA ha hQ h h' => ?_⟩
        by_cases hx : x ∈ U.shell R
        · obtain ⟨v, hv, rfl⟩ := hx
          exact hC A a hA.1 ha.1 v hv.1 hv.2 Q B hQ (fun i hi hi' =>
            (hle hv.1 hv.2 _).trans (h i hi hi')) fun i hi => (hle hv.1 hv.2 _).trans (h' i hi)
        · rw [hord hx]
          exact zero_le }
  exact ⟨P, hdom, rfl, fun _ => rfl⟩

end FlatTube

end FurtherProofs.InstantonKnot
