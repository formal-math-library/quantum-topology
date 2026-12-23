/-
The state of an arc, and of two arcs glued to one.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.Degree
import Canon.Lemmas.FurtherNotions.BVBFV.ArcAction

/-!
# The state of an arc

The product `𝔹 (1) 𝔸 (0)` of odd variables has square zero, so the state of an arc is
`1 + (i/ħ) 𝔹 (1) 𝔸 (0)`, and that of two arcs glued to one is the same.

## Main results

* `FurtherNotions.GluedState.actionExponential_arc`
* `FurtherNotions.GluedState.exp_gluedAction_arcs`
-/

open scoped Manifold ContDiff
open Module Set Manifold
open BVBFV BVBFV.BoundaryGluing IntervalModel IntervalPropagator

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.GluedState

/-- The exponential of an element of square zero. -/
theorem exp_eq_one_add {W : GradedSpace.{0}} {f : List W.Point → ℂ} (h0 : f [] = 0)
    (h : mul f f = 0) : exp f = one + f := by
  have hf : (fun k : List W.Point => if k.length = 0 then 0 else f k) = f := funext fun l => by
    rcases l with _ | ⟨x, l⟩
    · exact (if_pos rfl).trans h0.symm
    · exact if_neg (Nat.succ_ne_zero _)
  have hp : ∀ m, pow f (m + 2) = 0 := fun m => by rw [pow, pow, ← mul_assoc', h, zero_mul']
  funext l
  rw [exp, hf]
  rcases l with _ | ⟨x, l⟩
  · simp [pow, h0]
  · rw [List.length_cons, Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_eq_zero fun k _ => (congrArg _ (congrFun (hp k) _)).trans (smul_zero _)]
    simp [pow, mul_one', one]

section Odd

variable {W : GradedSpace.{0}} {f g : List W.Point → ℂ} {a c : ℤ}

/-- Two odd functions anticommute. -/
theorem mul_anticomm (hf : HasDegree a f) (hg : HasDegree c g) (ha : Odd a) (hc : Odd c) :
    mul f g = -mul g f := by
  rw [mul_comm_of_twist (twist_of_hasDegree hf), twist_of_hasDegree hg, BVBFV.smul_mul',
    show koszulSign ℂ a c = -1 by simp [koszulSign, Int.negOnePow_odd _ (ha.mul hc)], neg_one_smul]

/-- The square of the product of two odd functions is zero. -/
theorem mul_sq_of_odd (hf : HasDegree a f) (hg : HasDegree c g) (ha : Odd a) (hc : Odd c) :
    mul (mul f g) (mul f g) = 0 := by
  have hff : mul f f = 0 := self_eq_neg.1 (mul_anticomm hf hf ha ha)
  rw [mul_assoc', ← mul_assoc' g, mul_anticomm hg hf hc ha, ← neg_one_smul ℂ, BVBFV.smul_mul',
    BVBFV.mul_smul',
    mul_assoc', ← mul_assoc' f, hff, zero_mul', smul_zero]

end Odd

variable {P : PolarisedManifold 0} {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]

/-- A function of one boundary field has its degree. -/
theorem hasDegree_singleField {j : (boundaryFields P).Index}
    (φ : (boundaryFields P).space j →ₗ[ℝ] ℂ) :
    HasDegree ((boundaryFields P).degree j) (singleField V j φ) := fun l hl => by
  rcases l with _ | ⟨⟨i | i, v⟩, _ | ⟨y, l⟩⟩
  · rfl
  · rfl
  · exact singleField_of_length _ (by simp)
  · exact singleField_of_ne _
      (fun h => hl (by simp [GradedSpace.listDegree, GradedSpace.prod, h])) _
  · exact singleField_of_length _ (by simp)

/-- The product `𝔹 (y) 𝔸 (z)` is a formal function of degree zero with square zero. -/
theorem mul_valueB_valueA (y z : P.N) :
    mul (valueB V y) (valueA V z) ∈ formalFunctionals _ ℂ ∧
      HasDegree 0 (mul (valueB V y) (valueA V z)) ∧
      mul (mul (valueB V y) (valueA V z)) (mul (valueB V y) (valueA V z)) = 0 := by
  have hB : HasDegree (-1) (valueB V y) := valueB_eq (V := V) y ▸
    hasDegree_singleField (j := Sum.inr 0) (evalAt (s := P.bPart) y)
  have hA : HasDegree 1 (valueA V z) := valueA_eq (V := V) z ▸
    hasDegree_singleField (j := Sum.inl 0) (evalAt (s := P.aPart) z)
  exact ⟨mul_mem (valueB_mem y) (valueA_mem z), hB.mul hA,
    mul_sq_of_odd hB hA (by decide) (by decide)⟩

/-- A field is zero or a function `𝔸` or `𝔹` on the boundary, when there are no residual fields. -/
theorem point_cases (hV : ∀ g, Subsingleton (V g))
    (x : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point) :
    x.2 = 0 ∨ (∃ α, x = ⟨Sum.inr (Sum.inl 0), α⟩) ∨ ∃ β, x = ⟨Sum.inr (Sum.inr 0), β⟩ := by
  obtain ⟨⟨g⟩ | q | q, v⟩ := x
  · exact Or.inl (@Subsingleton.elim _ (hV g.down) v 0)
  · rcases eq_or_ne q 0 with rfl | hq
    exacts [Or.inr (Or.inl ⟨v, rfl⟩), Or.inl (formsOn_eq_zero hq v)]
  · rcases eq_or_ne q 0 with rfl | hq
    exacts [Or.inr (Or.inr ⟨v, rfl⟩), Or.inl (formsOn_eq_zero hq v)]

/-- Quadratic functions of degree zero agree when they agree on pairs of `𝔹` and `𝔸`. -/
theorem eq_of_apply_pair (hV : ∀ g, Subsingleton (V g))
    {f g : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
    (hf : f ∈ formalFunctionals _ ℂ) (hg : g ∈ formalFunctionals _ ℂ) (hf₀ : HasDegree 0 f)
    (hg₀ : HasDegree 0 g) (hf₂ : ∀ l, l.length ≠ 2 → f l = 0) (hg₂ : ∀ l, l.length ≠ 2 → g l = 0)
    (h : ∀ β α, f [⟨Sum.inr (Sum.inr 0), β⟩, ⟨Sum.inr (Sum.inl 0), α⟩] =
      g [⟨Sum.inr (Sum.inr 0), β⟩, ⟨Sum.inr (Sum.inl 0), α⟩]) : f = g := by
  funext l
  by_cases hl : l.length = 2
  swap
  · rw [hf₂ l hl, hg₂ l hl]
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hl
  rcases point_cases hV x with hx | hx
  · exact (apply_zero_entry hf [] [y] hx).trans (apply_zero_entry hg [] [y] hx).symm
  rcases point_cases hV y with hy | hy
  · exact (apply_zero_entry hf [x] [] hy).trans (apply_zero_entry hg [x] [] hy).symm
  rcases hx with ⟨α, rfl⟩ | ⟨β, rfl⟩ <;> rcases hy with ⟨α', rfl⟩ | ⟨β', rfl⟩
  · have hd : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).listDegree
        [⟨Sum.inr (Sum.inl 0), α⟩, ⟨Sum.inr (Sum.inl 0), α'⟩] ≠ 0 := by
      show (1 : ℤ) + (1 + 0) ≠ 0
      decide
    exact (hf₀ _ hd).trans (hg₀ _ hd).symm
  · exact (hf.2.2 [] [] _ _).trans ((congrArg _ (h β' α)).trans (hg.2.2 [] [] _ _).symm)
  · exact h β α'
  · have hd : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).listDegree
        [⟨Sum.inr (Sum.inr 0), β⟩, ⟨Sum.inr (Sum.inr 0), β'⟩] ≠ 0 := by
      show (-1 : ℤ) + (-1 + 0) ≠ 0
      decide
    exact (hf₀ _ hd).trans (hg₀ _ hd).symm

/-- The product `𝔹 (y) 𝔸 (z)` on a pair of fields. -/
theorem mul_valueB_valueA_apply (y z : P.N) (β : formsOn P P.bPart 0) (α : formsOn P P.aPart 0) :
    mul (valueB V y) (valueA V z) [⟨Sum.inr (Sum.inr 0), β⟩, ⟨Sum.inr (Sum.inl 0), α⟩] =
      (β.1 y ![] * α.1 z ![] : ℝ) := by
  refine (mul_pair (fun _ => valueB_of_length y) (fun _ => valueA_of_length z) _ _).trans ?_
  have h : valueB V y [⟨Sum.inr (Sum.inl 0), α⟩] = 0 := rfl
  rw [valueB_apply, valueA_apply, h, zero_mul, mul_zero, add_zero, Complex.ofReal_mul]

/-- A quadratic function whose value on a pair is `𝔹 (y) 𝔸 (z)` has the exponential
`1 + c 𝔹 (y) 𝔸 (z)`. -/
theorem exp_eq_one_add_of_apply_pair (hV : ∀ g, Subsingleton (V g)) (y z : P.N) (c : ℂ)
    {f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
    (hf : IsQuadratic _ ℂ f) (hf₀ : HasDegree 0 f)
    (h : ∀ β α, f [⟨Sum.inr (Sum.inr 0), β⟩, ⟨Sum.inr (Sum.inl 0), α⟩] =
      c * (β.1 y ![] * α.1 z ![] : ℝ)) :
    exp f = one + c • mul (valueB V y) (valueA V z) := by
  obtain ⟨m, d, sq⟩ := mul_valueB_valueA (V := V) y z
  have h₂ : ∀ l, l.length ≠ 2 → mul (valueB V y) (valueA V z) l = 0 := fun _ =>
    mul_of_length (fun _ => valueB_of_length y) fun _ => valueA_of_length z
  have e : f = c • mul (valueB V y) (valueA V z) := eq_of_apply_pair hV hf.1
    (Submodule.smul_mem _ c m) hf₀ (fun l hl => (congrArg (c * ·) (d l hl)).trans (mul_zero c))
    hf.2.2 (fun l hl => (congrArg (c * ·) (h₂ l hl)).trans (mul_zero c)) fun β α =>
      (h β α).trans (congrArg (c * ·) (mul_valueB_valueA_apply y z β α)).symm
  rw [exp_eq_one_add (hf.2.2 _ (by simp)), e]
  rw [e, BVBFV.smul_mul', BVBFV.mul_smul', sq, smul_zero, smul_zero]

/-- An arc has no residual fields. -/
theorem subsingleton_residualFields_arc (g : ℤ) : Subsingleton (ResidualFields arc g) := by
  have := fun k => (subsingleton_left k).1
  have := fun k => (subsingleton_left k).2
  unfold ResidualFields
  infer_instance

/-- **The state of an arc is `1 + (i/ħ) 𝔹 (1) 𝔸 (0)`.** -/
theorem actionExponential_arc (ħ : ℝ) : actionExponential mixedGauge ħ =
    one + (Complex.I / ħ) • mul (valueB (ResidualFields arc) pointOne) (valueA _ pointZero) := by
  have hq : IsQuadratic (stateFields arc) ℂ
      fun l => Complex.I / ħ * (effectiveAction mixedGauge l : ℂ) := isQuadratic_complexAction _ _
  have hd : HasDegree 0 fun l => Complex.I / ħ * (effectiveAction mixedGauge l : ℂ) :=
    fun l hl => (congrArg (fun s : ℝ => Complex.I / ħ * (s : ℂ))
      (hasDegree_effectiveAction mixedGauge l hl)).trans (by simp)
  have key := exp_eq_one_add_of_apply_pair (P := arc) (V := ResidualFields arc)
    subsingleton_residualFields_arc pointOne pointZero (Complex.I / ħ) hq hd fun β α =>
      congrArg (fun s : ℝ => Complex.I / ħ * (s : ℂ)) (effectiveAction_arc β α)
  exact (exponential_eq_exp _).trans key

/-- **Two arcs glued to one** have the same. -/
theorem exp_gluedAction_arcs {ħ : ℝ} (hħ : ħ ≠ 0) :
    (exp fun l => Complex.I / ħ * (gluedAction arcs mixedGauge mixedGauge l : ℂ)) =
      one + (Complex.I / ħ) • mul (valueB (P := gluedArc) (PairResidual arc arc) pointOne)
        (valueA _ pointZero) := by
  have e := funext (gluedExponent_eq arcs (G₁ := mixedGauge) (G₂ := mixedGauge) hħ)
  have := subsingleton_residualFields_arc
  refine exp_eq_one_add_of_apply_pair (P := gluedArc) (fun g => inferInstance) pointOne pointZero _
    (e ▸ arcs.isQuadratic_gluedExponent mixedGauge mixedGauge hħ)
    (e ▸ arcs.hasDegree_gluedExponent mixedGauge mixedGauge hħ) fun β α => ?_
  exact congrArg (fun s : ℝ => Complex.I / ħ * (s : ℂ)) (gluedAction_arcs β α)

end FurtherNotions.GluedState
