import Canon.Lemmas.FurtherTheorems.HyperkahlerWeights.Coordinates
import Canon.Lemmas.FurtherTheorems.HyperkahlerWeights.SemiFlat
import Canon.Lemmas.RozanskyWitten.Existence
import Canon.Lemmas.RozanskyWitten.Ihx

/-!
# The weights of hyper-Kähler metrics that are not flat

Every hyper-Kähler metric has a symmetric connection of type `(1, 0)`, so the classes of the forms
of diagrams define a weight system, on a compact manifold or not.  The form of the theta graph is
computed at a point of a half-space whose metric is not flat.

## Main definitions

* `FurtherTheorems.HyperkahlerWeights.thetaChoices`: a list of the half-edges of the theta graph.

## Main results

* `FurtherTheorems.HyperkahlerWeights.IsHyperkahler.exists_isWeightSystem`: the weight system.
* `FurtherTheorems.HyperkahlerWeights.weightForm_theta_basePoint`: the form of the theta graph.
-/

open Bundle Manifold RozanskyWitten
open scoped Manifold ContDiff DirectSum ComplexConjugate

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.HyperkahlerWeights

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord m) X]
  [IsManifold 𝓘(ℂ, Coord m) ω X]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, Coord m) ∞ (Coord m) fun x : X =>
    TangentSpace 𝓘(ℝ, Coord m) x}
  {J : X → Coord m →L[ℝ] Coord m}
  {σ : (x : X) → TangentSpace 𝓘(ℂ, Coord m) x [⋀^Fin 2]→L[ℂ] ℂ}

/-- **The holomorphic symplectic form of a hyper-Kähler metric has a weight system**; the manifold
need not be compact. -/
theorem IsHyperkahler.exists_isWeightSystem (h : IsHyperkahler g J σ) :
    ∃ W, IsWeightSystem σ W := by
  have hΓ := isChartMetric_metricInChart.isConnectionOneZero
    (isComplexParallel_metricInChart h.isParallel_I)
  have hsym : IsSymmetricSlot (slotOfForm (thetaForm σ (symbols (metricInChart g)))) :=
    fun x u p v => h.thetaForm_comp_perm x (fun _ => u) v p
  exact exists_isWeightSystem_of_symmetric h.isHolomorphicSymplecticForm.1 hΓ hsym
    fun D _ _ => orderedField_ihx h.isHolomorphicSymplecticForm.1 hΓ hsym D

/-- The edges of the theta graph, from the slot `j` of the first vertex to the slot `-j` of the
second. -/
def thetaEdge : Fin (3 * 1) × Fin 2 ≃ Fin (2 * 1) × Fin 3 where
  toFun p := if p.2 = 0 then (0, p.1) else (1, -(p.1 : Fin 3))
  invFun p := if p.1 = 0 then (p.2, 0) else (-p.2, 1)
  left_inv := by decide
  right_inv := by decide

/-- The theta graph with its edges leaving the first vertex. -/
def thetaChoices : Choices (k := 1) Jacobi.Diagram.theta where
  vertex := 1
  start _ := 0
  edge := thetaEdge
  pair_edge := by decide

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord 2) Y]
  {σ : (x : Y) → TangentSpace 𝓘(ℂ, Coord 2) x [⋀^Fin 2]→L[ℂ] ℂ}
  {R : (x : Y) → TangentSpace 𝓘(ℝ, Coord 2) x [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord 2) 3}

/-- The form of the theta graph on two vectors, as a sum. -/
theorem weightForm_thetaChoices (x : Y) (u v : Coord 2) :
    weightForm σ R (k := 1) Jacobi.Diagram.theta thetaChoices x (![u, v] : Fin (2 * 1) → Coord 2) =
      ∑ a : Fin (2 * 1) × Fin 3 → Fin 2,
        (∏ j : Fin (3 * 1), poissonBivector σ x (a (0, j)) (a (1, -(j : Fin 3)))) *
          (R x (fun _ => u) (fun s => EuclideanSpace.single (a (0, s)) (1 : ℂ)) *
              R x (fun _ => v) (fun s => EuclideanSpace.single (a (1, s)) (1 : ℂ)) -
            R x (fun _ => v) (fun s => EuclideanSpace.single (a (0, s)) (1 : ℂ)) *
              R x (fun _ => u) (fun s => EuclideanSpace.single (a (1, s)) (1 : ℂ))) := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin (2 * 1)))) = {1, Equiv.swap 0 1} := by decide
  have hs : Equiv.Perm.sign thetaChoices.shuffle = 1 := by decide
  show ((Equiv.Perm.sign thetaChoices.shuffle : ℤ) : ℂ) •
    (ContinuousMultilinearMap.alternatization (M := Coord 2) (R := ℝ) (N := ℂ)
      (ι := Fin (2 * 1)) _) _ = _
  rw [smul_eq_mul, ContinuousMultilinearMap.alternatization_apply_apply, hu,
    Finset.sum_pair (by decide), hs, Equiv.Perm.sign_one, Equiv.Perm.sign_swap (by decide),
    one_smul, Units.neg_smul, one_smul, ← sub_eq_add_neg]
  have key : ∀ (τ : Equiv.Perm (Fin (2 * 1))) (a : Fin (2 * 1) × Fin 3 → Fin 2),
      (∏ i : Fin (2 * 1), R x (fun _ => (![u, v] : Fin (2 * 1) → Coord 2) (τ i))
        (fun s => EuclideanSpace.single (a (thetaChoices.vertexSlot (i, s))) (1 : ℂ))) =
      R x (fun _ => (![u, v] : Fin (2 * 1) → Coord 2) (τ 0))
          (fun s => EuclideanSpace.single (a (0, s)) (1 : ℂ)) *
        R x (fun _ => (![u, v] : Fin (2 * 1) → Coord 2) (τ 1))
          (fun s => EuclideanSpace.single (a (1, s)) (1 : ℂ)) := fun τ a => by
    have hv : ∀ q, thetaChoices.vertexSlot q = q := by decide
    simp only [hv]
    exact Fin.prod_univ_two _
  rw [sum_apply, sum_apply, ← Finset.sum_sub_distrib, Units.val_one, Int.cast_one, one_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_sub]
  exact congrArg₂ (· - ·) (congrArg (_ * ·) (key 1 a)) (congrArg (_ * ·) (key (Equiv.swap 0 1) a))

/-- The values on basis vectors of the cubic form in `weightForm_theta_basePoint`. -/
def cubicValue (b : Fin 2) (w : Fin 3 → Fin 2) : ℤ :=
  let n := ∑ s, (w s : ℕ)
  if b = 0 then (if n = 1 then 1 else if n = 3 then -3 else 0)
  else if n = 0 then 3 else if n = 2 then -1 else 0

/-- The contraction of the cubic form in `weightForm_theta_basePoint`. -/
theorem sum_cubicValue : ∑ a : Fin (2 * 1) × Fin 3 → Fin 2,
    (∏ j : Fin (3 * 1), !![(0 : ℤ), -1; 1, 0] (a (0, j)) (a (1, -(j : Fin 3)))) *
      (cubicValue 0 (fun s => a (0, s)) * cubicValue 1 (fun s => a (1, s)) -
        cubicValue 1 (fun s => a (0, s)) * cubicValue 0 (fun s => a (1, s))) = -24 := by
  decide +kernel

/-- **The form of the theta graph for the curvature of the half-space at the point `(0, 1)`** is
`-3/2 dz̄₁ ∧ dz̄₂`. -/
theorem weightForm_theta_basePoint [IsManifold 𝓘(ℂ, Coord 2) ω Y] {x : Y}
    (hσ : σ x = SemiFlat.areaForm) (hsym : IsSymmetricSlot (slotOfForm R))
    (hR : ∀ u a b c : Coord 2, R x (fun _ => u) ![a, b, c] =
      (conj (u 0) * (a 0 * b 0 * c 1 + a 0 * b 1 * c 0 + a 1 * b 0 * c 0 - 3 * (a 1 * b 1 * c 1)) +
        conj (u 1) * (3 * (a 0 * b 0 * c 0) -
          (a 0 * b 1 * c 1 + a 1 * b 0 * c 1 + a 1 * b 1 * c 0))) / 4)
    (c : Choices (k := 1) Jacobi.Diagram.theta) :
    weightForm σ R (k := 1) Jacobi.Diagram.theta c x
        (![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] : Fin (2 * 1) → Coord 2) =
      -(3 / 2) := by
  have hc : weightForm σ R (k := 1) Jacobi.Diagram.theta c =
      weightForm σ R (k := 1) Jacobi.Diagram.theta thetaChoices := by
    rw [weightForm_eq_orderedField, weightForm_eq_orderedField,
      orderedField_eq_of_iso _ hsym (isIsomorphicTo_refl _) thetaChoices c]
  have hP : poissonBivector σ x = !![0, -1; 1, 0] := by
    refine Matrix.inv_eq_right_inv ?_
    ext a b
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, hσ, SemiFlat.areaForm_apply]
    fin_cases a <;> fin_cases b <;> simp
  have hN : ∀ (b : Fin 2) (w : Fin 3 → Fin 2), R x (fun _ => EuclideanSpace.single b (1 : ℂ))
      (fun s => EuclideanSpace.single (w s) (1 : ℂ)) = (cubicValue b w : ℂ) / 4 := fun b w => by
    have hw : (fun s => EuclideanSpace.single (w s) (1 : ℂ)) =
        ![EuclideanSpace.single (w 0) (1 : ℂ), EuclideanSpace.single (w 1) (1 : ℂ),
          EuclideanSpace.single (w 2) (1 : ℂ)] := by
      funext s
      fin_cases s <;> rfl
    rw [hw, hR, cubicValue, Fin.sum_univ_three]
    generalize w 0 = w₀
    generalize w 1 = w₁
    generalize w 2 = w₂
    fin_cases b <;> fin_cases w₀ <;> fin_cases w₁ <;> fin_cases w₂ <;> simp
  have hQ : ∀ i j, poissonBivector σ x i j = (!![(0 : ℤ), -1; 1, 0] i j : ℂ) := fun i j => by
    rw [hP]
    fin_cases i <;> fin_cases j <;> simp
  have h := congrArg (fun n : ℤ => (n : ℂ) / 16) sum_cubicValue
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_sub, Finset.sum_div] at h
  rw [hc, weightForm_thetaChoices]
  refine (Finset.sum_congr rfl fun a _ => ?_).trans (h.trans (by norm_num))
  simp only [hN, hQ]
  ring

end FurtherTheorems.HyperkahlerWeights

end
