/-
The formal transport of the Knizhnik–Zamolodchikov connection in the two parts of the library.
-/
import Canon.Bridge.Proofs.KZ.Monodromy
import Canon.Published2.KZ.Connection
import Canon.Published2.KZ.FormalTransport

/-!
# The formal transport along a path

In the proofs on the monodromy the formal transport of the Knizhnik–Zamolodchikov connection along a
path is a relation: the operator over `ℂ⟦ħ⟧` has the coefficients at time one of a solution of the
equation in each power of `ħ`.  The official transport is the series of the iterated integrals.  For
continuously differentiable paths of distinct points and modules of any dimension they agree.

## Main results

* `Published2.Links.KZTransport.isFormalTransport_iff`: the relation holds exactly for the official
  series.
* `Published2.Links.KZTransport.hasDerivWithinAt_seriesTerm`: the iterated integrals solve the
  equation.
-/

open scoped TensorProduct
open Set _root_.KZ

noncomputable section

namespace Published2.Links.KZTransport

section Iterated

/-- Iterated integrals do not see the values at the end points. -/
theorem iteratedIntegral_congr : ∀ {k : ℕ} {f f' : Fin k → ℝ → ℂ} {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
    (∀ i, EqOn (f i) (f' i) (Ioo 0 1)) → iteratedIntegral k f 0 s = iteratedIntegral k f' 0 s
  | 0, _, _, _, _, _ => rfl
  | k + 1, f, f', s, hs, h => by
    refine intervalIntegral.integral_congr_Ioo_of_le hs.1 fun u hu => ?_
    have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans_le hs.2⟩
    exact congrArg₂ (· * ·) (iteratedIntegral_congr (Ioo_subset_Icc_self hu') fun i => h i.castSucc)
      (h _ hu')

/-- The integral of a continuous function on `[0, 1]` is differentiable. -/
theorem hasDerivWithinAt_integral {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun u => ∫ x in (0 : ℝ)..u, f x) (f s) (Icc 0 1) s := by
  have : Fact (s ∈ Icc (0 : ℝ) 1) := ⟨hs⟩
  refine intervalIntegral.integral_hasDerivWithinAt_right
    ((hf.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)).intervalIntegrable)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (hf s hs)

/-- An iterated integral of continuous functions is continuous. -/
theorem continuousOn_iteratedIntegral : ∀ {k : ℕ} {f : Fin k → ℝ → ℂ},
    (∀ i, ContinuousOn (f i) (Icc 0 1)) →
      ContinuousOn (fun s => iteratedIntegral k f 0 s) (Icc 0 1)
  | 0, _, _ => continuousOn_const
  | k + 1, _, h => fun _ hs => (hasDerivWithinAt_integral
      ((continuousOn_iteratedIntegral fun i => h i.castSucc).mul
        (h (Fin.last k))) hs).continuousWithinAt

/-- The derivative of an iterated integral is the one without the last function, times the last
function. -/
theorem hasDerivWithinAt_iteratedIntegral {k : ℕ} {f : Fin (k + 1) → ℝ → ℂ}
    (h : ∀ i, ContinuousOn (f i) (Icc 0 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun u => iteratedIntegral (k + 1) f 0 u)
      (iteratedIntegral k (Fin.init f) 0 s * f (Fin.last k) s) (Icc 0 1) s :=
  hasDerivWithinAt_integral
    ((continuousOn_iteratedIntegral fun i => h i.castSucc).mul (h (Fin.last k))) hs

variable {P A : Type*} [Fintype P] [Ring A] [Algebra ℂ A] {f : P → ℝ → ℂ} (T : P → A)

/-- The term of degree `k + 1` of the series of iterated integrals is a primitive of the product of
the term of degree `k` and the form, tested by linear functionals. -/
theorem hasDerivWithinAt_seriesTerm (h : ∀ p, ContinuousOn (f p) (Icc 0 1)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (k : ℕ) (φ : A →ₗ[ℂ] ℂ) :
    HasDerivWithinAt (fun u => φ (seriesTerm f T 0 u (k + 1)))
      (φ (∑ p, f p s • (seriesTerm f T 0 s k * T p))) (Icc 0 1) s := by
  simp only [seriesTerm, map_sum, map_smul, smul_eq_mul]
  refine (HasDerivWithinAt.fun_sum fun w _ => (hasDerivWithinAt_iteratedIntegral
    (fun i => h (w i)) hs).mul_const _).congr_deriv ?_
  rw [← (Fin.snocEquiv fun _ : Fin (k + 1) => P).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h1 : ∀ i : Fin k, (Fin.snocEquiv fun _ : Fin (k + 1) => P) (p, w) i.castSucc = w i :=
    fun i => Fin.snoc_castSucc (α := fun _ => P) p w i
  have h2 : (Fin.snocEquiv fun _ : Fin (k + 1) => P) (p, w) (Fin.last k) = p :=
    Fin.snoc_last (α := fun _ => P) p w
  have h3 : (Fin.init fun i => f ((Fin.snocEquiv fun _ : Fin (k + 1) => P) (p, w) i)) =
      fun i => f (w i) := funext fun i => congrArg f (h1 i)
  rw [h3, h2, List.ofFn_succ', List.prod_concat, h2, smul_mul_assoc, map_smul, smul_eq_mul]
  simp only [h1]
  ring

/-- The terms of the series do not see the values of the form at the end points. -/
theorem seriesTerm_congr {f' : P → ℝ → ℂ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : ∀ p, EqOn (f p) (f' p) (Ioo 0 1)) (k : ℕ) :
    seriesTerm f T 0 s k = seriesTerm f' T 0 s k :=
  Finset.sum_congr rfl fun w _ => by rw [iteratedIntegral_congr hs fun i => h (w i)]

/-- The series begins with one. -/
theorem seriesTerm_zero (a s : ℝ) : seriesTerm f T a s 0 = 1 := by
  simp [seriesTerm, iteratedIntegral]

/-- The terms of positive degree vanish at the beginning of the path. -/
theorem seriesTerm_self (a : ℝ) (k : ℕ) : seriesTerm f T a a (k + 1) = 0 :=
  Finset.sum_eq_zero fun w _ => by
    rw [iteratedIntegral, intervalIntegral.integral_same, zero_smul]

end Iterated

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] {n : ℕ}

/-- The coefficient of the operator of a pair of factors along a path, with one-sided derivatives at
the ends. -/
def coeffWithin (z : ℝ → Fin n → ℂ) (p : {p : Fin n × Fin n // p.1 < p.2}) (s : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    (derivWithin (fun u => z u p.1.1 - z u p.1.2) (Icc 0 1) s / (z s p.1.1 - z s p.1.2))

variable {z : ℝ → Fin n → ℂ}

/-- Inside the interval the coefficients are those of the official pull-back of the form. -/
theorem eqOn_pullbackCoeff (hz : ContDiffOn ℝ 1 z (Icc 0 1))
    (p : {p : Fin n × Fin n // p.1 < p.2}) :
    EqOn (pullbackCoeff n z p) (coeffWithin z p) (Ioo 0 1) := fun s hs => by
  have hI : Icc (0 : ℝ) 1 ∈ nhds s := Icc_mem_nhds hs.1 hs.2
  have hd := hasDerivAt_pi.1 ((hz.differentiableOn one_ne_zero s
    (Ioo_subset_Icc_self hs)).differentiableAt hI).hasDerivAt
  rw [pullbackCoeff, coeffWithin, derivWithin_of_mem_nhds hI, ((hd p.1.1).fun_sub (hd p.1.2)).deriv]

/-- The coefficients along a continuously differentiable path of distinct points are continuous. -/
theorem continuousOn_coeffWithin (hz : ContDiffOn ℝ 1 z (Icc 0 1))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, z s ∈ KnizhnikZamolodchikov.configurationSpace n)
    (p : {p : Fin n × Fin n // p.1 < p.2}) : ContinuousOn (coeffWithin z p) (Icc 0 1) := by
  have hp : ∀ i, ContDiffOn ℝ 1 (fun u => z u i) (Icc 0 1) := contDiffOn_pi.1 hz
  have hs := (hp p.1.1).sub (hp p.1.2)
  refine continuousOn_const.mul ((hs.continuousOn_derivWithin
    (uniqueDiffOn_Icc zero_lt_one) le_rfl).div hs.continuousOn fun s hs => ?_)
  exact sub_ne_zero.2 (h s hs _ _ p.2.ne)

/-- **The formal transports agree.**  Along a path `z` of `n` distinct complex numbers that is
continuously differentiable on `[0, 1]`, an operator over `ℂ⟦ħ⟧` on the tensor power of a module is
the formal transport of the proofs exactly if its coefficients form the official formal transport
from `0` to `1` with the operators `t_ab` of the pairs of factors. -/
theorem isFormalTransport_iff (t : g ⊗[ℂ] g) (hz : ContDiffOn ℝ 1 z (Icc 0 1))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, z s ∈ KnizhnikZamolodchikov.configurationSpace n)
    (P : Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ]^n V))) :
    Canon.FiniteType.KZ.IsFormalTransport t z P ↔ Bridge.KZ.coeffSeries V n P =
      Published2.KZ.formalTransport
        (fun p => Published2.KZ.pairOperator V t p.1.1 p.1.2 p.2.ne) z 0 1 := by
  let T : {p : Fin n × Fin n // p.1 < p.2} → (Module.End ℂ (⨂[ℂ]^n V))ᵐᵒᵖ := fun p =>
    MulOpposite.op (Published2.KZ.pairOperator V t p.1.1 p.1.2 p.2.ne)
  let E : ℕ → ℝ → Module.End ℂ (⨂[ℂ]^n V) := fun k s => (seriesTerm (coeffWithin z) T 0 s k).unop
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hE : Bridge.KZ.coeffSeries V n P = Published2.KZ.formalTransport
      (fun p => Published2.KZ.pairOperator V t p.1.1 p.1.2 p.2.ne) z 0 1 ↔
      ∀ m v, Canon.FiniteType.KZ.coeffMap V n m (P (1 ⊗ₜ v)) = E m 1 v := by
    rw [PowerSeries.ext_iff]
    refine forall_congr' fun m => ?_
    have hP : PowerSeries.coeff m (Bridge.KZ.coeffSeries V n P) =
        Canon.FiniteType.KZ.endCoeff P m :=
      PowerSeries.coeff_mk m (Canon.FiniteType.KZ.endCoeff P)
    rw [hP, Published2.KZ.formalTransport, PowerSeries.coeff_mk,
      seriesTerm_congr T h1 (eqOn_pullbackCoeff hz) m]
    exact ⟨fun h v => LinearMap.congr_fun h v, fun h => LinearMap.ext h⟩
  have hD : ∀ m, ∀ s ∈ Icc (0 : ℝ) 1, ∀ (v : ⨂[ℂ]^n V) (φ : Module.Dual ℂ (⨂[ℂ]^n V)),
      HasDerivWithinAt (fun u => φ (E (m + 1) u v))
        (φ (((1 / (2 * Real.pi * Complex.I)) •
          (Canon.FiniteType.KZ.connection V t z s * E m s)) v)) (Icc 0 1) s := fun m s hs v φ => by
    let L : (Module.End ℂ (⨂[ℂ]^n V))ᵐᵒᵖ →ₗ[ℂ] ℂ :=
      { toFun := fun X => φ (X.unop v)
        map_add' := fun X Y => map_add φ _ _
        map_smul' := fun c X => map_smul φ c _ }
    refine (hasDerivWithinAt_seriesTerm T (continuousOn_coeffWithin hz h) hs m L).congr_deriv ?_
    have hc : (1 / (2 * Real.pi * Complex.I)) • (Canon.FiniteType.KZ.connection V t z s * E m s) =
        (∑ p, coeffWithin z p s • (seriesTerm (coeffWithin z) T 0 s m * T p)).unop := by
      rw [Canon.FiniteType.KZ.connection, Finset.sum_mul, Finset.smul_sum, Finset.unop_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [coeffWithin, one_div, ← Bridge.KZ.leg_eq_pairMap t p.2.ne, smul_mul_assoc, smul_smul]
      rfl
    rw [hc]
    rfl
  rw [hE]
  constructor
  · rintro ⟨F, hF0, hFz, hFd, hFP⟩ m v
    rw [hFP]
    have key : ∀ m, ∀ s ∈ Icc (0 : ℝ) 1, F m s = E m s := by
      intro m
      induction m with
      | zero =>
        exact fun s _ => (hF0 s).trans (congrArg MulOpposite.unop (seriesTerm_zero T 0 s)).symm
      | succ m ih =>
        intro s hs
        refine LinearMap.ext fun v => sub_eq_zero.1
          ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_)
        have hd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
            (fun u => φ (F (m + 1) u v) - φ (E (m + 1) u v)) 0 (Icc 0 1) u := fun u hu => by
          have := (hFd m u hu v φ).fun_sub (hD m u hu v φ)
          rwa [ih u hu, sub_self] at this
        have h0 := constant_of_derivWithin_zero (fun u hu => (hd u hu).differentiableWithinAt)
          (fun u hu => (hd u (Ico_subset_Icc_self hu)).derivWithin
            (uniqueDiffOn_Icc zero_lt_one u (Ico_subset_Icc_self hu))) s hs
        rw [map_sub, h0, hFz, show E (m + 1) 0 = 0 from
          congrArg MulOpposite.unop (seriesTerm_self T 0 m)]
        simp
    rw [key m 1 h1]
  · exact fun hP => ⟨E, fun s => congrArg MulOpposite.unop (seriesTerm_zero T 0 s),
      fun m => congrArg MulOpposite.unop (seriesTerm_self T 0 m), hD, hP⟩

end Published2.Links.KZTransport

end
