/-
The algebra of the complex structures of operators over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SkewProduct
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Solvable
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ConstantTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LinePairs
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.Gap
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.Symmetric

/-!
# The algebra of complex structures over a cylinder

A one-form of length one on a closed three-orbifold gives a complex structure of the forms over the
cylinder.  An operator over the cylinder is complex linear if its term has the right commutator with
the complex structure of the slice.  Every term has a complex linear part.  As symmetric terms give
isomorphisms after small shifts, there are complex linear isomorphisms.

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum.UnitForm.complexPart`: the complex linear part.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.eventually_isInvertible_line`: isomorphisms.
* `FurtherProofs.Orbifold.SliceDatum.UnitForm.line_comp_jetStructure_iff`: complex linear
  operators.
* The type `FurtherProofs.Orbifold.SliceDatum.ComplexTerm` is not empty.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction RealInnerProductSpace Quaternion
open Set Filter Manifold MeasureTheory UniformSpace

noncomputable section

namespace FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

open InstantonKnot (ImaginaryForm fieldForm hessianMap_hessianMap hessianSymbol imaginary
  imaginaryPair imaginaryProduct imaginaryProduct_imaginaryProduct imaginarySymbol inner_formProduct
  inner_hessianMap pairsIn toForm toForm_imaginaryProduct valuesIn)
open InstantonKnot.QuaternionBundle (hessianSymbol_mem)

private theorem comp_map_add_comp {A P Q B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (l : A →L[ℝ] P) (l' : P →L[ℝ] Q)
    (s : B →L[ℝ] P →L[ℝ] P) (b b' : B) :
    l' ∘L s (b + b') ∘L l = l' ∘L s b ∘L l + l' ∘L s b' ∘L l := by
  rw [map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

private theorem inner_add_smul_id {C : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    {β : C →L[ℝ] C} (hβ : ∀ x y, ⟪β x, y⟫ = ⟪x, β y⟫) (δ : ℝ) (x y : C) :
    ⟪(β + δ • .id ℝ C) x, y⟫ = ⟪x, (β + δ • .id ℝ C) y⟫ := by
  simp [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hβ]

private theorem mul_add_smul_one_sub {R : Type*} [Ring R] [Algebra ℝ R] (p b : R) (δ : ℝ) :
    p * (b + δ • 1) - (b + δ • 1) * p = p * b - b * p := by
  simp [mul_add, add_mul]

/-- The product with a self-dual two-form is skew. -/
private theorem inner_imaginaryProduct {w : PiLp 2 fun _ : Fin 4 => ℝ} (hw : w 0 = 0)
    (a b : ImaginaryForm 4) : ⟪imaginaryProduct w a, b⟫ = -⟪a, imaginaryProduct w b⟫ := by
  rw [← toForm.inner_map_map, ← toForm.inner_map_map, toForm_imaginaryProduct,
    toForm_imaginaryProduct, inner_formProduct hw]

namespace SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : SliceDatum I}

variable (N) in
theorem exists_valueTerm_eq : ∃ e : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume ≃ₗᵢ[ℝ]
    Lp (Completion (SmoothSection N.bundle.imaginaryPairs)) 2 (volume : Measure ℝ),
      ∀ b, N.valueTerm (.const ℝ b) = constTerm e b :=
  exists_eq_constTerm imaginaryPair N.bundle.imaginaryPairs.sliceEquiv
    MetricBundle.coeFn_sliceEquiv_sliceTerm

/-- A term of order zero is determined by its operator over the cylinder. -/
theorem injective_valueTerm_const : Function.Injective fun b : N.ZeroTerm =>
    N.valueTerm (.const ℝ b) := by
  obtain ⟨e, he⟩ := N.exists_valueTerm_eq
  exact (funext he : _ = ⇑(constTerm e)) ▸ injective_constTerm e

theorem valueTerm_add (b b' : ℝ →ᵇ N.ZeroTerm) :
    N.valueTerm (b + b') = N.valueTerm b + N.valueTerm b' := by
  unfold valueTerm
  exact comp_map_add_comp _ _ _ _ _

/-- The operator over the cylinder depends on its term additively. -/
theorem line_add (b b' : ℝ →ᵇ N.ZeroTerm) : N.line (b + b') =
    N.line b + N.valueTerm b' ∘L N.bundle.cylinder.imaginaryForms.jetValue :=
  (congrArg (N.bundle.cylinder.imaginaryForms.diracOperator imaginarySymbol)
    (valueTerm_add b b')).trans (MetricBundle.diracOperator_add _ _)

theorem line_const_apply (β : N.ZeroTerm) (K : N.bundle.cylinder.imaginaryForms.jets) :
    N.line (.const ℝ β) K = N.line 0 K +
      N.valueTerm (.const ℝ β) (N.bundle.cylinder.imaginaryForms.jetValue K) := by
  have h1 := line_add 0 (.const ℝ β)
  rw [zero_add] at h1
  exact DFunLike.congr_fun h1 K

/-- Symmetric terms are those of invertible operators if the operator on the slice is bounded
below. -/
theorem isInvertible_line_of_mul_norm_le {β : N.ZeroTerm} (hβ : ∀ x y, ⟪β x, y⟫ = ⟪x, β y⟫) {c : ℝ}
    (hc : 0 < c) (h₀ : ∀ u : SmoothSection N.bundle.imaginaryPairs, c * ‖u‖ ≤
      ‖(N.bundle.isParallelSymbol_imaginaryPairs.operator u :
        Completion (SmoothSection N.bundle.imaginaryPairs)) + β u‖) :
    (N.line (.const ℝ β)).IsInvertible := by
  rcases isEmpty_or_nonempty N.Slice with h1 | h1
  · have h2 : Subsingleton (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :=
      ⟨fun f g => Lp.ext (.of_forall fun p => isEmptyElim p)⟩
    rw [Subsingleton.elim (N.line _) 0]
    exact ContinuousLinearMap.isInvertible_zero_iff.2
      ⟨N.bundle.cylinder.imaginaryForms.injective_jetValue.subsingleton, h2⟩
  · exact isInvertible_line <|
      N.bundle.isParallelSymbol_imaginaryPairs.isInvertible_evolution_of_symmetric
        (fun i p q => inner_hessianMap i p.1 q.1)
        (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1)) hβ hc h₀

/-- **Symmetric terms** are those of invertible operators after a small shift. -/
theorem eventually_isInvertible_line {β : N.ZeroTerm} (hβ : ∀ x y, ⟪β x, y⟫ = ⟪x, β y⟫) :
    ∀ᶠ δ in 𝓝[≠] (0 : ℝ), (N.line (.const ℝ (β + δ • .id ℝ _))).IsInvertible := by
  have h := N.bundle.isParallelSymbol_imaginaryPairs
  let γ (i : Fin 3) : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ]
    pairsIn imaginary (valuesIn 3 imaginary) :=
      (hessianSymbol ℍ[ℝ] i).restrict (hessianSymbol_mem i)
  have hs i p q : ⟪γ i p, q⟫ = -⟪p, γ i q⟫ := inner_hessianMap i p.1 q.1
  have hcl i j p : γ i (γ j p) + γ j (γ i p) = (if i = j then (-2 : ℝ) else 0) • p :=
    Subtype.ext (hessianMap_hessianMap i j p.1)
  obtain ⟨_, _, h1⟩ := h.exists_isDirac hs hcl (h.isSymmetric_operator hs) (Y := 0)
    (fun k _ => contMDiffOn_const.congr fun u _ =>
      map_zero (N.bundle.imaginaryPairs.cover.turn k u)) fun _ _ => (add_zero _).symm
  obtain ⟨m, hm, h2⟩ := exists_gap_add_term h1.solvableOperator.toRegularOperator hβ
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hm)] with δ hδ hδm
  obtain ⟨c, hc, h3⟩ := h2 δ hδ (by simpa using hδm)
  exact isInvertible_line_of_mul_norm_le (inner_add_smul_id hβ δ) hc
    fun u => (h3 u).trans_eq (congrArg norm (add_assoc _ _ _))

namespace UnitForm

variable (v : N.UnitForm)

theorem valueTerm_valueTerm (f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :
    N.valueTerm (.const ℝ v.product) (N.valueTerm (.const ℝ v.product) f) = -f := by
  refine Lp.ext ?_
  filter_upwards [v.coeFn_valueTerm (N.valueTerm (.const ℝ v.product) f), v.coeFn_valueTerm f,
    Lp.coeFn_neg f] with p h1 h2 h3
  have h4 : ‖fieldForm (v.toFun p.2)‖ = 1 := by
    rw [← v.norm_eq_one p.2]
    simp [fieldForm, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
  rw [h1, h2, h3, map_neg, neg_neg, imaginaryProduct_imaginaryProduct rfl, h4, one_pow,
    one_smul]
  rfl

theorem product_comp_self : v.product ∘L v.product = -.id ℝ _ := by
  obtain ⟨e, he⟩ := N.exists_valueTerm_eq
  refine mul_self_of_constTerm e fun f => ?_
  rw [← he]
  exact v.valueTerm_valueTerm f

theorem jetStructure_comp_self : v.jetStructure ∘L v.jetStructure = -.id ℝ _ := by
  obtain ⟨e, he⟩ := N.exists_valueTerm_eq
  exact comp_self_of_mul_self (c := constTerm e) (p := v.product)
    N.bundle.cylinder.imaginaryForms.injective_jetValue
      (fun K => (v.jetValue_jetStructure K).trans (DFunLike.congr_fun (he _) _)) v.product_comp_self

theorem product_comp_commutator :
    v.product ∘L v.commutator = -(v.commutator ∘L v.product) := by
  obtain ⟨e, he⟩ := N.exists_valueTerm_eq
  exact mul_eq_neg_mul (D := N.line 0) (injective_constTerm e)
    N.bundle.cylinder.imaginaryForms.denseRange_jetValue
      (fun K => (v.jetValue_jetStructure K).trans (DFunLike.congr_fun (he _) _))
        v.jetStructure_comp_self v.product_comp_self fun K => (v.line_jetStructure K).trans
          (congrArg₂ (· + ·) (DFunLike.congr_fun (he _) _) (DFunLike.congr_fun (he _) _))

/-- The operator with the term `β` is complex linear. -/
theorem line_comp_jetStructure_iff {β : N.ZeroTerm} :
    N.line (.const ℝ β) ∘L v.jetStructure = v.lpStructure ∘L N.line (.const ℝ β) ↔
      v.product ∘L β - β ∘L v.product = v.commutator := by
  obtain ⟨e, he⟩ := N.exists_valueTerm_eq
  exact comp_eq_comp_iff (D := N.line 0) (injective_constTerm e)
    N.bundle.cylinder.imaginaryForms.denseRange_jetValue
      (fun K => (v.jetValue_jetStructure K).trans (DFunLike.congr_fun (he _) _))
        (fun K => (v.line_jetStructure K).trans
          (congrArg₂ (· + ·) (DFunLike.congr_fun (he _) _) (DFunLike.congr_fun (he _) _)))
            (fun K => (line_const_apply β K).trans (congrArg _ (DFunLike.congr_fun (he _) _)))
              (he _)

/-- **The complex linear part** of an operator with the term `β`. -/
def complexPart (β : N.ZeroTerm) : N.ZeroTerm :=
  (1 / 2 : ℝ) • (β - v.product ∘L β ∘L v.product - v.product ∘L v.commutator)

theorem product_comp_complexPart (β : N.ZeroTerm) :
    v.product ∘L v.complexPart β - v.complexPart β ∘L v.product = v.commutator :=
  mul_complexPart v.product_comp_self v.product_comp_commutator β

theorem inner_product (x y : Completion (SmoothSection N.bundle.imaginaryPairs)) :
    ⟪v.product x, y⟫ = -⟪x, v.product y⟫ := by
  obtain ⟨e, he⟩ := N.exists_valueTerm_eq
  refine inner_of_constTerm e (fun f g => ?_) x y
  rw [← he, L2.inner_def, L2.inner_def, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [v.coeFn_valueTerm f, v.coeFn_valueTerm g] with p h1 h2
  rw [h1, h2, inner_neg_left, inner_neg_right, inner_imaginaryProduct rfl]

theorem inner_complexPart {β : N.ZeroTerm} (hβ : ∀ x y, ⟪β x, y⟫ = ⟪x, β y⟫)
    (x y : Completion (SmoothSection N.bundle.imaginaryPairs)) :
    ⟪v.complexPart β x, y⟫ = ⟪x, v.complexPart β y⟫ :=
  Orbifold.inner_complexPart v.inner_product v.inner_commutator v.product_comp_commutator hβ x y

/-- **There are terms** of invertible complex linear operators. -/
instance : Nonempty (ComplexTerm v) := by
  obtain ⟨δ, hδ⟩ := (eventually_isInvertible_line
    (v.inner_complexPart (β := 0) fun x y => by simp)).exists
  exact ⟨⟨_, hδ, v.line_comp_jetStructure_iff.2 ((mul_add_smul_one_sub _ _ _).trans
    (v.product_comp_complexPart 0))⟩⟩

end UnitForm

end SliceDatum

end FurtherProofs.Orbifold
