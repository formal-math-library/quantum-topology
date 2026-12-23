/-
Extended Hessians over three-orbifolds with a contact form of length one.
-/
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.FieldPairing
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.HeadTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Curl
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameDeriv
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ComplexFields

/-!
# Contact forms and extended Hessians

On a round three-sphere the covariant derivative of the contact form of the Hopf fibration is the
vector product with it.  The left multiplication by such a form is a complex structure of the pairs
of a section and a one-form, and with a term of order zero on the sections every extended Hessian is
complex linear.

## Main definition

* `FurtherProofs.Orbifold.IsContactForm`

## Main results

* `FurtherProofs.Orbifold.isContactForm_of_skew`
* `FurtherProofs.Orbifold.IsContactForm.isComplexField`
* `FurtherProofs.Orbifold.IsContactForm.hessian_add_headTerm_sections`
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Module

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (fieldMap fieldMap_fieldMap fieldMap_fst fieldMap_mem fieldMap_snd fieldPairing
  hessianBracket hessianBracket_fst hessianBracket_snd hessianMap hessianMap_fieldMap hessianMap_fst
  hessianMap_snd hessianSymbol imaginary inner_fieldMap pairsIn valuesIn)
open InstantonKnot.QuaternionBundle (hessianSymbol_mem)

section Values

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The symbol of the extended Hessian on the derivative of a contact form. -/
theorem sum_hessianMap_fieldMap {v : PiLp 2 fun _ : Fin 3 => ℝ}
    {w : Fin 3 → PiLp 2 fun _ : Fin 3 => ℝ} {c : ℝ} (h0 : ∀ i, w i i = 0)
    (h1 : ∀ i, w i (i + 1) = c * v (i + 2)) (h2 : ∀ i, w i (i + 2) = -(c * v (i + 1)))
    (p : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)) :
    ∑ i, hessianMap i (fieldMap (w i) p) =
      fieldMap v (scaleHead (2 * c) p) - scaleHead (2 * c) (fieldMap v p) := by
  have a0 := h0 0
  have a1 := h0 1
  have a2 := h0 2
  have b0 : w 0 1 = c * v 2 := h1 0
  have b1 : w 1 2 = c * v 0 := h1 1
  have b2 : w 2 0 = c * v 1 := h1 2
  have c0 : w 0 2 = -(c * v 1) := h2 0
  have c1 : w 1 0 = -(c * v 2) := h2 1
  have c2 : w 2 1 = -(c * v 0) := h2 2
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun j => ?_))
  · refine (map_sum (WithLp.fstL 2 ℝ V (PiLp 2 fun _ : Fin 3 => V))
      (fun i => hessianMap i (fieldMap (w i) p)) .univ).trans ?_
    show ∑ i, (hessianMap i (fieldMap (w i) p)).fst =
      -∑ j, v j • (0 : V) - (2 * c) • (fieldMap v p).fst
    simp only [hessianMap_fst, fieldMap_fst, fieldMap_snd, Fin.sum_univ_three]
    simp [a0, a1, a2, b0, b1, b2, c0, c1, c2]
    module
  · refine (map_sum (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 3 => V) j ∘ₗ
      (WithLp.sndL 2 ℝ V (PiLp 2 fun _ : Fin 3 => V)).toLinearMap)
        (fun i => hessianMap i (fieldMap (w i) p)) .univ).trans ?_
    show ∑ i, (hessianMap i (fieldMap (w i) p)).snd j =
      (fieldMap v (scaleHead (2 * c) p)).snd j - 0
    have e : (fieldMap v (scaleHead (2 * c) p)).snd j = v j • (2 * c) • p.fst := by
      show v j • (2 * c) • p.fst + (v (j + 1) • (0 : V) - v (j + 2) • (0 : V)) = _
      simp
    rw [e]
    simp only [hessianMap_snd, fieldMap_fst, fieldMap_snd, Fin.sum_univ_three]
    fin_cases j <;> simp [a0, a1, a2, b0, b1, b2, c0, c1, c2] <;> module

end Values

/-- The left multiplication commutes with the brackets with a one-form. -/
theorem hessianBracket_fieldMap (a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (v : Fin 3 → ℝ)
    (p : WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])) :
    hessianBracket a (fieldMap v p) = fieldMap v (hessianBracket a p) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun i => ?_))
  · show (hessianBracket a (fieldMap v p)).fst = (fieldMap v (hessianBracket a p)).fst
    simp only [hessianBracket_fst, hessianBracket_snd, fieldMap_fst, fieldMap_snd,
      Fin.sum_univ_three, Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm,
      smul_mul_assoc]
    simp
    module
  · show (hessianBracket a (fieldMap v p)).snd i = (fieldMap v (hessianBracket a p)).snd i
    simp only [hessianBracket_fst, hessianBracket_snd, fieldMap_fst, fieldMap_snd,
      Fin.sum_univ_three, Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm,
      smul_mul_assoc, mul_neg, neg_mul]
    fin_cases i <;> simp <;> module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3} {v : X → PiLp 2 fun _ : Fin 3 => ℝ} {s : X → ℝ}

/-- The one-form `v` has length one, and its covariant derivative is the vector product with it, up
to the factor `s`. -/
structure IsContactForm (T : MetricFrame I X 3) (v : X → PiLp 2 fun _ : Fin 3 => ℝ) (s : X → ℝ) :
    Prop where
  isSmooth : (MetricBundle.trivial T ℝ).forms.IsSmooth v
  isSmooth_factor : IsSmoothFunction I s
  norm_eq_one (x : X) : ‖v x‖ = 1
  deriv_self (i : Fin 3) (x : X) : (MetricBundle.trivial T ℝ).forms.deriv i v x i = 0
  deriv_succ (i : Fin 3) (x : X) :
    (MetricBundle.trivial T ℝ).forms.deriv i v x (i + 1) = s x * v x (i + 2)
  deriv_succ_succ (i : Fin 3) (x : X) :
    (MetricBundle.trivial T ℝ).forms.deriv i v x (i + 2) = -(s x * v x (i + 1))

/-- **A one-form of length one with skew covariant derivative** is a contact form. -/
theorem isContactForm_of_skew [I.Boundaryless] (hv : (MetricBundle.trivial T ℝ).forms.IsSmooth v)
    (h1 : ∀ x, ‖v x‖ = 1) (h2 : ∀ i j x, (MetricBundle.trivial T ℝ).forms.deriv i v x j =
      -(MetricBundle.trivial T ℝ).forms.deriv j v x i) :
    IsContactForm T v fun x => 2⁻¹ * ⟪v x, (MetricBundle.trivial T ℝ).curl v x⟫ := by
  have key (x : X) (i : Fin 3) : (MetricBundle.trivial T ℝ).forms.deriv i v x (i + 1) =
      2⁻¹ * ⟪v x, (MetricBundle.trivial T ℝ).curl v x⟫ * v x (i + 2) := by
    set w := fun i => (MetricBundle.trivial T ℝ).forms.deriv i v x
    have h3 (i : Fin 3) : v x 0 * w i 0 + v x 1 * w i 1 + v x 2 * w i 2 = 0 := by
      have h4 := MetricBundle.frameDeriv_inner (i := i) (hv.isDiffAt x) (hv.isDiffAt x)
      have h5 : (fun y => ⟪v y, v y⟫) = fun _ => (1 : ℝ) := funext fun y => by
        rw [real_inner_self_eq_norm_sq, h1, one_pow]
      rw [h5, MetricFrame.frameDeriv_fun_const, real_inner_comm, PiLp.inner_apply,
        Fin.sum_univ_three] at h4
      simp at h4
      linarith
    have h4 : v x 0 ^ 2 + v x 1 ^ 2 + v x 2 ^ 2 = 1 := by
      have h5 := congrArg (· ^ 2) (h1 x)
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three] at h5
      simpa using h5
    have h5 (i j : Fin 3) : w i j = -w j i := h2 i j x
    have h6 : ⟪v x, (MetricBundle.trivial T ℝ).curl v x⟫ =
        v x 0 * (w 1 2 - w 2 1) + v x 1 * (w 2 0 - w 0 2) + v x 2 * (w 0 1 - w 1 0) := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _)) (mul_comm _ _)
    rw [h6, h5 2 1, h5 0 2, h5 1 0]
    have e0 := h3 0
    have e1 := h3 1
    have e2 := h3 2
    rw [h5 0 0, h5 0 2] at e0
    rw [h5 1 1, h5 1 0] at e1
    rw [h5 2 2, h5 2 1] at e2
    have d (i : Fin 3) : w i i = 0 := by linarith [h5 i i]
    rw [d] at e0 e1 e2
    show w i (i + 1) = _
    fin_cases i
    · show w 0 1 = 2⁻¹ * _ * v x 2
      linear_combination -(w 0 1) * h4 - v x 0 * e1 + v x 1 * e0
    · show w 1 2 = 2⁻¹ * _ * v x 0
      linear_combination -(w 1 2) * h4 - v x 1 * e2 + v x 2 * e1
    · show w 2 0 = 2⁻¹ * _ * v x 1
      linear_combination -(w 2 0) * h4 + v x 0 * e2 - v x 2 * e0
  refine ⟨hv, contMDiff_const.mul (MetricBundle.IsSmooth.contMDiff_inner hv
    (MetricBundle.isSmooth_curl hv)), h1, fun i x => by linarith [h2 i i x], fun i x => key x i,
    fun i x => ?_⟩
  have h3 := key x (i + 2)
  rw [h2, add_assoc, add_assoc, show (2 + 1 : Fin 3) = 0 from rfl,
    show (2 + 2 : Fin 3) = 1 from rfl, add_zero] at h3
  linarith

/-- The left multiplication on pairs with imaginary values. -/
def contactMap (v : PiLp 2 fun _ : Fin 3 => ℝ) : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ]
    pairsIn imaginary (valuesIn 3 imaginary) :=
  ((fieldMap v).restrict (fieldMap_mem v)).toContinuousLinearMap

namespace IsContactForm

variable (h : IsContactForm T v s) (F : QuaternionBundle T)
include h

theorem sum_sq (x : X) : ∑ j, v x j ^ 2 = 1 := by
  have h1 := congrArg (· ^ 2) (h.norm_eq_one x)
  rw [PiLp.norm_sq_eq_of_L2] at h1
  simpa using h1

/-- **The left multiplication by a contact form** is a complex structure of the pairs. -/
theorem isComplexField : IsComplexField F.imaginaryPairs
    (fun i => (hessianSymbol ℍ[ℝ] i).restrict (hessianSymbol_mem i)) fun x => contactMap (v x) where
  isSmooth w hw := by
    have h1 := (InstantonKnot.MetricBundle.isSmooth_restrict _).1 hw
    refine (InstantonKnot.MetricBundle.isSmooth_restrict _).2 ?_
    exact F.cover.isParallelPairing_fieldPairing.isSmooth h.isSmooth h1
  apply_apply x p := Subtype.ext (fieldMap_fieldMap (h.sum_sq x) p.1)
  norm_apply x p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    refine (inner_fieldMap (v x) p.1 (fieldMap (v x) p.1)).trans ?_
    rw [fieldMap_fieldMap (h.sum_sq x), inner_neg_right, neg_neg]
    rfl
  symbol_apply i x p := Subtype.ext (hessianMap_fieldMap (v x) i p.1).symm

omit F in
theorem isSmooth_two_mul : IsSmoothFunction I fun x => 2 * s x :=
  ContMDiff.mul contMDiff_const h.isSmooth_factor

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [CompactSpace X] {F}

/-- **With the term on the sections every extended Hessian is complex linear.** -/
theorem hessian_add_headTerm_sections {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : F.forms.IsSmooth A) (u : SmoothSection F.imaginaryPairs) :
    (F.hessian hA + F.headTerm h.isSmooth_two_mul) ((h.isComplexField F).sections u) =
      (h.isComplexField F).sections ((F.hessian hA + F.headTerm h.isSmooth_two_mul) u) := by
  refine DFunLike.ext _ _ fun x => Subtype.ext ?_
  have hu : (F.prod F.forms).IsSmooth fun y => (u y).1 :=
    (MetricBundle.isSmooth_restrict _).1 u.isSmooth
  have h1 (i : Fin 3) : (F.prod F.forms).deriv i (fun y => fieldMap (v y) (u y).1) x =
      fieldMap ((MetricBundle.trivial T ℝ).forms.deriv i v x) (u x).1 +
        fieldMap (v x) ((F.prod F.forms).deriv i (fun y => (u y).1) x) :=
    IsParallelPairing.deriv (F := (MetricBundle.trivial T ℝ).forms) (F' := F.prod F.forms)
      (F'' := F.prod F.forms) F.cover.isParallelPairing_fieldPairing (h.isSmooth.isDiffAt x)
        (hu.isDiffAt x) i
  have h2 : (F.hessian hA ((h.isComplexField F).sections u) x).1 =
      ∑ i, hessianMap i ((F.prod F.forms).deriv i (fun y => fieldMap (v y) (u y).1) x) +
        hessianBracket (A x) (fieldMap (v x) (u x).1) := F.coe_hessian hA _ x
  show (F.hessian hA ((h.isComplexField F).sections u) x).1 +
      scaleHead (2 * s x) (fieldMap (v x) (u x).1) =
    fieldMap (v x) ((F.hessian hA u x).1 + scaleHead (2 * s x) (u x).1)
  have h3 := sum_hessianMap_fieldMap (fun i => h.deriv_self i x) (fun i => h.deriv_succ i x)
    (fun i => h.deriv_succ_succ i x) (u x).1
  rw [h2, F.coe_hessian hA u x]
  simp only [h1, map_add, hessianMap_fieldMap, Finset.sum_add_distrib, hessianBracket_fieldMap,
    map_sum] at h3 ⊢
  rw [h3]
  abel

end IsContactForm

end FurtherProofs.Orbifold

end
