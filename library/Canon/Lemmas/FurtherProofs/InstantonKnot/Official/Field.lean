/-
The complex structure of a unit vector field on official pairs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.FieldMap
import Canon.Lemmas.GaugeAnalysis.AdmissiblePerturbedLinear
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Hessian

/-!
# The complex structure of a unit vector field

A unit vector field on a three-manifold acts on the pairs of a section and a one-form by left
multiplication.  In the frame of the metric this is a linear map in the components of the field.

## Main definitions

* `fieldValue`: the components of the field in the frame.

## Main results

* `fieldMap_fieldMap`, `inner_fieldMap`, `hessianMap_fieldMap`: the left multiplication is a complex
  structure that commutes with the symbol of the extended Hessian.
* `sum_fieldValue_sq`: the components form a unit vector.
* `pairEquiv_pairI`: the official complex structure.
* `isSmooth_fieldMap`: it preserves smooth pairs.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace Matrix
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open FarTopology.Excision FarTopology.Excision.ParallelFrame InstantonWeb.FlatModel
open InstantonFloer.Admissible (UnitField)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Values

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem fieldMap_fst (v : Fin 3 → ℝ) (p : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)) :
    (fieldMap v p).fst = -∑ j, v j • p.snd j := rfl

theorem fieldMap_snd (v : Fin 3 → ℝ) (p : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)) (i : Fin 3) :
    (fieldMap v p).snd i =
      v i • p.fst + (v (i + 1) • p.snd (i + 2) - v (i + 2) • p.snd (i + 1)) := rfl

/-- The left multiplication by a unit is a complex structure. -/
theorem fieldMap_fieldMap {v : Fin 3 → ℝ} (hv : ∑ j, v j ^ 2 = 1)
    (p : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)) : fieldMap v (fieldMap v p) = -p := by
  rw [Fin.sum_univ_three] at hv
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun i => ?_))
  · show (fieldMap v (fieldMap v p)).fst = -p.fst
    rw [← neg_one_smul ℝ p.fst, ← hv]
    simp only [fieldMap_fst, fieldMap_snd, Fin.sum_univ_three]
    simp
    module
  · show (fieldMap v (fieldMap v p)).snd i = -p.snd i
    rw [← neg_one_smul ℝ (p.snd i), ← hv]
    simp only [fieldMap_fst, fieldMap_snd, Fin.sum_univ_three]
    fin_cases i <;> simp <;> module

/-- The left multiplication is skew. -/
theorem inner_fieldMap (v : Fin 3 → ℝ) (p q : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)) :
    ⟪fieldMap v p, q⟫ = -⟪p, fieldMap v q⟫ := by
  show ⟪(fieldMap v p).fst, q.fst⟫ + ⟪(fieldMap v p).snd, q.snd⟫ =
    -(⟪p.fst, (fieldMap v q).fst⟫ + ⟪p.snd, (fieldMap v q).snd⟫)
  simp only [PiLp.inner_apply, fieldMap_fst, fieldMap_snd, Fin.sum_univ_three, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right,
    real_inner_smul_left, real_inner_smul_right]
  simp
  ring

/-- The left multiplication commutes with the symbol of the extended Hessian. -/
theorem hessianMap_fieldMap (v : Fin 3 → ℝ) (i : Fin 3)
    (p : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)) :
    hessianMap i (fieldMap v p) = fieldMap v (hessianMap i p) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun j => ?_))
  · show (hessianMap i (fieldMap v p)).fst = (fieldMap v (hessianMap i p)).fst
    simp only [hessianMap_fst, hessianMap_snd, fieldMap_fst, fieldMap_snd, Fin.sum_univ_three]
    fin_cases i <;> simp <;> module
  · show (hessianMap i (fieldMap v p)).snd j = (fieldMap v (hessianMap i p)).snd j
    simp only [hessianMap_fst, hessianMap_snd, fieldMap_fst, fieldMap_snd, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp <;> module

end Values

/-- The left multiplication preserves the pairs with imaginary values. -/
theorem fieldMap_mem (v : Fin 3 → ℝ) : ∀ p ∈ pairsIn imaginary (valuesIn 3 imaginary),
    fieldMap v p ∈ pairsIn imaginary (valuesIn 3 imaginary) := fun _ hp =>
  ⟨neg_mem (sum_mem fun j _ => imaginary.smul_mem _ (hp.2 j)), fun _ =>
    add_mem (imaginary.smul_mem _ hp.1)
      (sub_mem (imaginary.smul_mem _ (hp.2 _)) (imaginary.smul_mem _ (hp.2 _)))⟩

namespace Official

private theorem sum_sum_smul_sub {V : Type*} [AddCommGroup V] [Module ℝ V] (a b f : Fin 3 → ℝ)
    (s : Fin 3 → V) : ∑ μ, ∑ ν, (a μ * b ν) • (f μ • s ν - f ν • s μ) =
      (∑ μ, a μ * f μ) • ∑ ν, b ν • s ν - (∑ ν, b ν * f ν) • ∑ μ, a μ • s μ := by
  simp only [Fin.sum_univ_three]
  module

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} {g : BifoldMetric A} (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) (ξ : UnitField g)

/-- The components of a unit vector field in the frame. -/
def fieldValue (p : M) (j : Fin 3) : ℝ :=
  ∑ μ, column g (baseChart (I := I) g ho hA p) j (inv A (baseChart (I := I) g ho hA p) p) μ *
    ξ.flat (baseChart (I := I) g ho hA p) (inv A (baseChart (I := I) g ho hA p) p) μ

/-- The field in terms of its components. -/
theorem sum_fieldValue_mul_column (p : M) (μ : Fin 3) :
    ∑ j, fieldValue ho hA ξ p j *
      column g (baseChart (I := I) g ho hA p) j (inv A (baseChart (I := I) g ho hA p) p) μ =
        ξ.toFun (baseChart (I := I) g ho hA p) (inv A (baseChart (I := I) g ho hA p) p) μ := by
  have hx := (inv_spec (mem_baseChart (I := I) g ho hA p)).1
  unfold fieldValue
  set k := baseChart (I := I) g ho hA p
  set x := inv A k p
  have h1 : ∑ j, (∑ ν, column g k j x ν * ξ.flat k x ν) * column g k j x μ =
      ((g.gram k x)⁻¹ *ᵥ (g.gram k x *ᵥ ξ.toFun k x)) μ := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    show _ = ∑ ν, (g.gram k x)⁻¹ μ ν * ξ.flat k x ν
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [inv_gram_apply g hx, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_right_comm, mul_comm (column g k j x ν)]
    rfl
  rw [h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    (g.posDef_gram k x hx).det_pos.ne'.isUnit, Matrix.one_mulVec]

/-- **The components form a unit vector.** -/
theorem sum_fieldValue_sq (p : M) : ∑ j, fieldValue (I := I) ho hA ξ p j ^ 2 = 1 := by
  have hx := (inv_spec (mem_baseChart (I := I) g ho hA p)).1
  have h1 := sum_fieldValue_mul_column ho hA ξ p
  set k := baseChart (I := I) g ho hA p
  set x := inv A k p
  have h2 : ∑ j, fieldValue (I := I) ho hA ξ p j ^ 2 = ∑ μ, ξ.toFun k x μ * ξ.flat k x μ := by
    simp only [← h1, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sq]
    nth_rw 2 [fieldValue]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => (mul_assoc _ _ _).symm
  rw [h2, ← ξ.unit k x hx]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [UnitField.flat, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ν _ => by ring

/-- The components of a one-form. -/
theorem toForm_apply (b : FrameOneForm A) (p : M) (j : Fin 3) : toForm (I := I) g ho hA b p j =
    ∑ μ, column g (baseChart (I := I) g ho hA p) j (inv A (baseChart (I := I) g ho hA p) p) μ •
      spinValue (b (baseChart (I := I) g ho hA p) (inv A (baseChart (I := I) g ho hA p) p) μ) := by
  have h : (frameCover (I := I) g ho hA).toMetricFrame.frame j p =
      chartFrame g (baseChart (I := I) g ho hA p) j p := rfl
  show spinValue (formValue _ _ _ _) = _
  rw [formValue_apply, h, coordinates_chartFrame g (hA _) (mem_baseChart g ho hA p)]
  exact (map_sum spinCLM _ _).trans (Finset.sum_congr rfl fun μ _ => map_smul spinCLM _ _)

/-- **The complex structure of a unit vector field.** -/
theorem toPair_pairI (u : FramePair A) (p : M) :
    (toPair (I := I) g ho hA (ξ.pairI u) p).1 =
      fieldMap (fieldValue (I := I) ho hA ξ p) (toPair (I := I) g ho hA u p).1 := by
  show _ = WithLp.toLp 2 (-∑ j, fieldValue (I := I) ho hA ξ p j • toForm (I := I) g ho hA u.2 p j,
    WithLp.toLp 2 fun i => fieldValue (I := I) ho hA ξ p i • toSection (I := I) g ho hA u.1 p +
      (fieldValue (I := I) ho hA ξ p (i + 1) • toForm (I := I) g ho hA u.2 p (i + 2) -
        fieldValue (I := I) ho hA ξ p (i + 2) • toForm (I := I) g ho hA u.2 p (i + 1)))
  have h1 := sum_fieldValue_mul_column ho hA ξ p
  have hf := toForm_apply (I := I) (g := g) ho hA u.2 p
  set k := baseChart (I := I) g ho hA p
  set x := inv A k p
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun i => ?_))
  · have h2 : toSection (I := I) g ho hA (ξ.pairI u).1 p =
        -∑ μ, ξ.toFun k x μ • spinValue (u.2 k x μ) := by
      refine (map_neg spinCLM _).trans (congrArg Neg.neg ((map_sum spinCLM _ _).trans ?_))
      exact Finset.sum_congr rfl fun μ _ => map_smul spinCLM _ _
    refine h2.trans (congrArg Neg.neg ?_)
    simp only [hf, ← h1, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  · set β : FrameTwoForm A := fun j y α κ => ξ.flat j y α • u.2 j y κ - ξ.flat j y κ • u.2 j y α
    have hβ : ∀ i x μ ν, β i x ν μ = -β i x μ ν := fun i x μ ν => (neg_sub _ _).symm
    have h2 : toForm (I := I) g ho hA (ξ.pairI u).2 p i =
        toForm (I := I) g ho hA (fun i x μ => ξ.flat i x μ • u.1 i x) p i +
          toForm (I := I) g ho hA (starTwo g β) p i :=
      congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i) (congrFun (toForm_add g ho hA _ _) p)
    refine h2.trans (congrArg₂ (· + ·) ?_ ?_)
    · rw [toForm_apply, fieldValue, Finset.sum_smul]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← smul_smul]
      exact congrArg _ (map_smul spinCLM _ _)
    · have h3 (μ ν : Fin 3) : spinValue (β k x μ ν) =
          ξ.flat k x μ • spinValue (u.2 k x ν) - ξ.flat k x ν • spinValue (u.2 k x μ) :=
        (map_sub spinCLM _ _).trans
          (congrArg₂ (· - ·) (map_smul spinCLM _ _) (map_smul spinCLM _ _))
      refine (toForm_starTwo g ho hA hβ i p).trans ?_
      show ∑ μ, ∑ ν, (column g k (i + 1) x μ * column g k (i + 2) x ν) • spinValue (β k x μ ν) = _
      simp only [h3, hf]
      exact sum_sum_smul_sub (fun μ => column g k (i + 1) x μ) (fun μ => column g k (i + 2) x μ)
        (ξ.flat k x) fun μ => spinValue (u.2 k x μ)

variable [T2Space M] [I.Boundaryless] {P : BifoldBundle A} {B : FrameOneForm A}

/-- The complex structure on smooth pairs. -/
theorem pairEquiv_pairI (hB : P.IsConnection B) (u : pairForms P) (p : M) :
    pairEquiv (I := I) g ho hA hB ⟨ξ.pairI u.1, pairI_mem_pairForms ho ξ u.2⟩ p =
      (fieldMap (fieldValue (I := I) ho hA ξ p)).restrict (fieldMap_mem _)
        (pairEquiv (I := I) g ho hA hB u p) :=
  Subtype.ext (toPair_pairI ho hA ξ u.1 p)

/-- **The complex structure preserves smooth pairs.** -/
theorem isSmooth_fieldMap (hB : P.IsConnection B)
    {u : M → pairsIn imaginary (valuesIn 3 imaginary)}
    (hu : (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.IsSmooth u) :
    (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.IsSmooth fun p =>
      (fieldMap (fieldValue (I := I) ho hA ξ p)).restrict (fieldMap_mem _) (u p) := by
  obtain ⟨w, hw⟩ := (pairEquiv (I := I) g ho hA hB).surjective (.mk _ u hu)
  have h : u = pairEquiv (I := I) g ho hA hB w := (congrArg DFunLike.coe hw).symm
  rw [h, ← funext (pairEquiv_pairI ho hA ξ hB w)]
  exact SmoothSection.isSmooth _

end Official

end FurtherProofs.InstantonKnot
