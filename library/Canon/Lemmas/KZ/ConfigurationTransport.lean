/-
The Knizhnik–Zamolodchikov form on configurations of distinct points is flat.
-/
import Canon.Lemmas.Analysis.FlatTransport.GroupLike
import Canon.Lemmas.StrandChord.Flat
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Trigonometric

/-!
# The flat Knizhnik–Zamolodchikov form on configurations

On the tuples of distinct complex numbers the scalar forms `(4πi)⁻¹ d log (z a - z b)` of the
ordered pairs are closed, and for elements `T a b` that are symmetric, commute on disjoint pairs
and satisfy the four-term relation the values of the form `∑ (4πi)⁻¹ d log (z a - z b) T a b`
at each point commute.  Summed over the ordered pairs this is `(2πi)⁻¹` times the sum over the
pairs `a < b`.

## Main definitions

* `KZ.distinctTuples`, `KZ.pairForm`, `KZ.configTransport`.

## Main results

* `KZ.isAlgFlat_pairForm`: the form is flat, so the transport is invariant under homotopy,
  multiplicative and, for primitive `T a b`, group-like.
-/

open Set

noncomputable section

namespace KZ

variable {n : ℕ}

/-- The tuples of `n` distinct complex numbers. -/
def distinctTuples (n : ℕ) : Set (Fin n → ℂ) :=
  {z | Function.Injective z}

/-- The distinct tuples form an open set. -/
theorem isOpen_distinctTuples (n : ℕ) : IsOpen (distinctTuples n) := by
  have : distinctTuples n = ⋂ a : Fin n, ⋂ b : Fin n, {z | a ≠ b → z a ≠ z b} := by
    ext z
    simp only [distinctTuples, mem_ofPred_eq, mem_iInter]
    exact ⟨fun h a b hab e => hab (h e), fun h a b e => not_not.1 fun hab => h a b hab e⟩
  rw [this]
  refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_
  by_cases hab : a = b
  · simp [hab]
  · simpa [hab] using isOpen_ne_fun (continuous_apply a) (continuous_apply b)

/-- The difference of two of the points, as a linear map. -/
def pointDiff (p : Fin n × Fin n) : (Fin n → ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) p.1 -
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) p.2

/-- The value of the difference. -/
@[simp]
lemma pointDiff_apply (p : Fin n × Fin n) (z : Fin n → ℂ) : pointDiff p z = z p.1 - z p.2 :=
  rfl

/-- The scalar form `(4πi)⁻¹ d log (z a - z b)` of an ordered pair; it is zero for `a = b`. -/
def pairForm (p : Fin n × Fin n) (z : Fin n → ℂ) : (Fin n → ℂ) →L[ℂ] ℂ :=
  ((4 * Real.pi * Complex.I)⁻¹ * (pointDiff p z)⁻¹) • pointDiff p

/-- The value of the scalar form on a velocity. -/
lemma pairForm_apply (p : Fin n × Fin n) (z u : Fin n → ℂ) :
    pairForm p z u = (4 * Real.pi * Complex.I)⁻¹ * ((u p.1 - u p.2) / (z p.1 - z p.2)) := by
  simp [pairForm]
  ring

/-- The scalar forms are differentiable, with a symmetric derivative. -/
lemma hasFDerivAt_pairForm {z : Fin n → ℂ} (hz : z ∈ distinctTuples n) (p : Fin n × Fin n) :
    DifferentiableAt ℝ (pairForm p) z ∧
      ∀ u v, fderiv ℝ (pairForm p) z u v = fderiv ℝ (pairForm p) z v u := by
  rcases eq_or_ne p.1 p.2 with h | h
  · have : pairForm p = fun _ => (0 : (Fin n → ℂ) →L[ℂ] ℂ) := funext fun y =>
      ContinuousLinearMap.ext fun u => by simp [pairForm, h]
    rw [this]
    exact ⟨differentiableAt_const _, fun u v => by simp⟩
  have hne : pointDiff p z ≠ 0 := sub_ne_zero.2 fun e => h (hz e)
  have hd : HasFDerivAt (fun y => (4 * Real.pi * Complex.I : ℂ)⁻¹ * (pointDiff p y)⁻¹)
      (((4 * Real.pi * Complex.I : ℂ)⁻¹ • (-(pointDiff p z ^ 2)⁻¹ • pointDiff p)).restrictScalars
        ℝ) z :=
    (((hasDerivAt_inv hne).comp_hasFDerivAt z
      (pointDiff p).hasFDerivAt).const_mul _).restrictScalars ℝ
  have hd' : HasFDerivAt (pairForm p) _ z := hd.smul_const (pointDiff p)
  refine ⟨hd'.differentiableAt, fun u v => ?_⟩
  rw [hd'.fderiv]
  simp
  ring

variable {A : Type*} [Ring A] [Algebra ℂ A] {T : Fin n → Fin n → A}

/-- **Flatness.** -/
theorem isAlgFlat_pairForm (hsym : ∀ i j, T i j = T j i)
    (hcomm : ∀ i j k l, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      T i j * T k l = T k l * T i j)
    (h4T : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      T i j * (T i k + T j k) = (T i k + T j k) * T i j) :
    FlatTransport.IsAlgFlat pairForm (fun p : Fin n × Fin n => T p.1 p.2) (distinctTuples n) where
  differentiableOn p z hz := (hasFDerivAt_pairForm hz p).1.differentiableWithinAt
  closed p z hz := (hasFDerivAt_pairForm hz p).2
  comm z hz u v := by
    have hsum : ∀ w, ∑ p : Fin n × Fin n, pairForm p z w • T p.1 p.2 =
        ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
          ((4 * Real.pi * Complex.I)⁻¹ * ((w p.1 - w p.2) / (z p.1 - z p.2))) • T p.1 p.2 := by
      intro w
      simp only [pairForm_apply]
      refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_).symm
      have : p.1 = p.2 := by simpa using hp
      simp [this]
    show (∑ p : Fin n × Fin n, pairForm p z u • T p.1 p.2) *
        (∑ p : Fin n × Fin n, pairForm p z v • T p.1 p.2) =
      (∑ p : Fin n × Fin n, pairForm p z v • T p.1 p.2) *
        (∑ p : Fin n × Fin n, pairForm p z u • T p.1 p.2)
    rw [hsum, hsum]
    refine StrandChord.sum_offDiag_mul_comm T hsym hcomm h4T
      (fun i j => (4 * Real.pi * Complex.I)⁻¹ * ((u i - u j) / (z i - z j)))
      (fun i j => (4 * Real.pi * Complex.I)⁻¹ * ((v i - v j) / (z i - z j)))
      (fun i j => by rw [← neg_sub (u j), ← neg_sub (z j), neg_div_neg_eq])
      (fun i j => by rw [← neg_sub (v j), ← neg_sub (z j), neg_div_neg_eq]) _
      fun i _ j _ k _ hij hjk hik => ?_
    linear_combination ((4 * Real.pi * Complex.I)⁻¹ * (4 * Real.pi * Complex.I)⁻¹ : ℂ) *
      StrandChord.arnold_relation z u v (fun e => hij (hz e)) (fun e => hjk (hz e))
        (fun e => hik (hz e))

/-- The transport of `(2πi)⁻¹ ∑_{a < b} d log (z a - z b) T a b` along a path of distinct
points. -/
def configTransport (T : Fin n → Fin n → A) (f : ℝ → Fin n → ℂ) : PowerSeries A :=
  FlatTransport.algTransport pairForm (fun p : Fin n × Fin n => T p.1 p.2) (distinctTuples n) f

end KZ

end
