import Canon.Lemmas.FurtherTheorems.HyperkahlerWeights.SemiFlat
import Canon.Lemmas.RozanskyWitten.Orderings

/-!
# The theta graph in complex dimension two

For the form `dz₁ ∧ dz₂` the theta graph contracts two symmetric tensors of degree three with the
third power of the inverse bivector.

* `FurtherTheorems.HyperkahlerWeights.SemiFlat.weightForm_theta`: the form of the theta graph.
* `FurtherTheorems.HyperkahlerWeights.SemiFlat.weightForm_theta_basePoint`: for the metric of the
  half-space that is not flat it is not zero.
-/

open Manifold RozanskyWitten
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.HyperkahlerWeights.SemiFlat

/-- The edges of the theta graph, from its first vertex to the second. -/
def thetaChoices : Choices (k := 1) Jacobi.Diagram.theta where
  vertex := 1
  start _ := 0
  edge :=
    { toFun p := if p.2 = 0 then (0, p.1) else (1, -(p.1 : Fin 3))
      invFun p := if p.1 = 0 then (p.2, 0) else (-p.2, 1)
      left_inv := by decide
      right_inv := by decide }
  pair_edge := by decide

/-- The labels of the half-edges at two vertices, one vertex after the other. -/
def labelEquiv : (Fin 2 × Fin 2 × Fin 2) × Fin 2 × Fin 2 × Fin 2 ≃
    (Fin (2 * 1) × Fin 3 → Fin 2) where
  toFun p q := if q.1 = 0 then ![p.1.1, p.1.2.1, p.1.2.2] q.2 else ![p.2.1, p.2.2.1, p.2.2.2] q.2
  invFun l := ((l (0, 0), l (0, 1), l (0, 2)), l (1, 0), l (1, 1), l (1, 2))
  left_inv _ := rfl
  right_inv l := funext fun ⟨i, j⟩ => by fin_cases i <;> fin_cases j <;> rfl

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord 2) X]

/-- The bivector of `dz₁ ∧ dz₂`. -/
theorem poissonBivector_areaForm (x : X) :
    poissonBivector (fun _ : X => areaForm) x = !![0, -1; 1, 0] := by
  refine Matrix.inv_eq_right_inv ?_
  ext a b
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
  have h : ∀ u v : Coord 2, areaForm ![u, v] = u 0 * v 1 - v 0 * u 1 := areaForm_apply
  simp only [h]
  fin_cases a <;> fin_cases b <;> simp

variable [IsManifold 𝓘(ℂ, Coord 2) ω X]
  {σ : (x : X) → TangentSpace 𝓘(ℂ, Coord 2) x [⋀^Fin 2]→L[ℂ] ℂ} {x : X}

/-- The contraction along the theta graph of two symmetric tensors of degree three. -/
theorem orderedField_theta {t : ℂ} (hσ : poissonBivector σ x = !![0, -t; t, 0])
    {φ : X → Coord 2 →L[ℝ] CovariantTensor (Coord 2) 3} (hφ : IsSymmetricSlot φ) (u v : Coord 2) :
    let e : Fin 2 → Coord 2 := fun i => EuclideanSpace.single i 1
    formValue (orderedField σ φ thetaChoices.edge thetaChoices.vertexSlot) x ![u, v] =
      -2 * t ^ 3 * (φ x u ![e 0, e 0, e 0] * φ x v ![e 1, e 1, e 1] -
        3 * (φ x u ![e 0, e 0, e 1] * φ x v ![e 0, e 1, e 1]) +
        3 * (φ x u ![e 0, e 1, e 1] * φ x v ![e 0, e 0, e 1]) -
        φ x u ![e 1, e 1, e 1] * φ x v ![e 0, e 0, e 0]) := by
  intro e
  have hs : orderSign thetaChoices.edge thetaChoices.vertexSlot = 1 := by decide
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin (2 * 1)))) = {1, Equiv.swap 0 1} := by decide
  have hq : ∀ q, thetaChoices.vertexSlot q = q := by decide
  have hT : ∀ (w : Coord 2) (a b c : Fin 2),
      (φ x w fun i => EuclideanSpace.single (![a, b, c] i) (1 : ℂ)) = φ x w ![e a, e b, e c] :=
    fun w a b c => congrArg (φ x w) (funext fun i => by fin_cases i <;> rfl)
  have hp : ∀ (w : Coord 2) (a b c a' b' c' : Fin 2) (p : Equiv.Perm (Fin 3)),
      ![a, b, c] ∘ p = ![a', b', c'] → φ x w ![e a', e b', e c'] = φ x w ![e a, e b, e c] := by
    intro w a b c a' b' c' p h
    rw [← hT, ← hT, ← h]
    exact hφ x w p fun i => EuclideanSpace.single (![a, b, c] i) 1
  have h1 := fun w => hp w 0 0 1 0 1 0 (Equiv.swap 1 2) (by decide)
  have h2 := fun w => hp w 0 0 1 1 0 0 (Equiv.swap 0 2) (by decide)
  have h3 := fun w => hp w 0 1 1 1 0 1 (Equiv.swap 0 1) (by decide)
  have h4 := fun w => hp w 0 1 1 1 1 0 (Equiv.swap 0 2) (by decide)
  rw [orderedField_apply, bivectorInChart_center, hσ, hs, hu, Finset.sum_pair (by decide)]
  simp only [hq, ← labelEquiv.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [thetaChoices, Fin.prod_univ_three, labelEquiv]
  simp only [hT, h1, h2, h3, h4]
  ring

/-- The form of the theta graph for symmetric tensors, with any orderings. -/
theorem weightForm_theta {t : ℂ} (hσ : poissonBivector σ x = !![0, -t; t, 0])
    {Φ : (x : X) → TangentSpace 𝓘(ℝ, Coord 2) x [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord 2) 3}
    (hΦ : ∀ x u a, ∀ p : Equiv.Perm (Fin 3), Φ x u (a ∘ p) = Φ x u a)
    (c : Choices (k := 1) Jacobi.Diagram.theta) (u v : Coord 2) :
    let e : Fin 2 → Coord 2 := fun i => EuclideanSpace.single i 1
    let P : Coord 2 → Fin 2 → Fin 2 → Fin 2 → ℂ := fun w i j k =>
      slotOfForm Φ x w ![e i, e j, e k]
    formValue (weightForm σ Φ (k := 1) Jacobi.Diagram.theta c) x ![u, v] =
      -2 * t ^ 3 * (P u 0 0 0 * P v 1 1 1 - 3 * (P u 0 0 1 * P v 0 1 1) +
        3 * (P u 0 1 1 * P v 0 0 1) - P u 1 1 1 * P v 0 0 0) := by
  have hs : IsSymmetricSlot (slotOfForm Φ) := fun y w p a => hΦ y _ a p
  have h1 := orderedField_theta hσ hs u v
  rw [← orderedField_eq_of_iso (k := 1) _ hs (isIsomorphicTo_refl Jacobi.Diagram.theta) thetaChoices
    c, ← weightForm_eq_orderedField] at h1
  exact h1

omit [IsManifold 𝓘(ℂ, Coord 2) ω X] in
/-- The form of a diagram at a point depends only on the tensors at this point. -/
theorem formValue_weightForm_congr {k : ℕ}
    {Φ Φ' : (x : X) → TangentSpace 𝓘(ℝ, Coord 2) x [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord 2) 3}
    (h : Φ x = Φ' x) {D : Jacobi.Diagram (Fin (2 * k)) Empty} (c : Choices D) :
    formValue (weightForm σ Φ D c) x = formValue (weightForm σ Φ' D c) x := by
  simp only [formValue, weightForm, h]

/-- The form of the theta graph for the curvature of the half-space, at the point `(0, 1)`. -/
theorem weightForm_theta_basePoint
    {σ : (x : halfSpace) → TangentSpace 𝓘(ℂ, Coord 2) x [⋀^Fin 2]→L[ℂ] ℂ} {t : ℂ}
    (hσ : poissonBivector σ basePoint = !![0, -t; t, 0])
    {Φ : (x : halfSpace) → TangentSpace 𝓘(ℝ, Coord 2) x [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord 2) 3}
    (hΦ : Φ basePoint = curvatureTensor (halfSpaceP basePoint) (halfSpaceQ basePoint)
      (halfSpaceR basePoint) (third basePoint) (fourth basePoint))
    (c : Choices (k := 1) Jacobi.Diagram.theta) :
    let e : Fin 2 → Coord 2 := fun i => EuclideanSpace.single i 1
    weightForm σ Φ (k := 1) Jacobi.Diagram.theta c basePoint ![e 0, e 1] = -3 / 2 * t ^ 3 := by
  let T : Coord 2 [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord 2) 3 := Φ basePoint
  have h1 : ∀ u a b c : Coord 2, T (fun _ => u) ![a, b, c] = _ := fun u a b c =>
    (congrArg (fun T : Coord 2 [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord 2) 3 =>
      T (fun _ => u) ![a, b, c]) hΦ).trans (curvatureTensor_basePoint u a b c)
  have hs : ∀ (u : Fin 1 → Coord 2) (a : Fin 3 → Coord 2) (p : Equiv.Perm (Fin 3)),
      T u (a ∘ p) = T u a := fun u a p => by
    have h2 : ∀ a : Fin 3 → Coord 2, T u a = T (fun _ => u 0) ![a 0, a 1, a 2] := fun a => by
      congr 1
      · exact congrArg T (funext fun i => congrArg u (Subsingleton.elim i 0))
      · exact funext fun i => by fin_cases i <;> rfl
    rw [h2, h2 a, h1, h1]
    have h3 : ∀ p : Equiv.Perm (Fin 3), (p 0 = 0 ∧ p 1 = 1 ∧ p 2 = 2) ∨
      (p 0 = 0 ∧ p 1 = 2 ∧ p 2 = 1) ∨ (p 0 = 1 ∧ p 1 = 0 ∧ p 2 = 2) ∨
      (p 0 = 1 ∧ p 1 = 2 ∧ p 2 = 0) ∨ (p 0 = 2 ∧ p 1 = 0 ∧ p 2 = 1) ∨
      (p 0 = 2 ∧ p 1 = 1 ∧ p 2 = 0) := by decide
    rcases h3 p with h | h | h | h | h | h <;>
      simp only [Function.comp_apply, h.1, h.2.1, h.2.2] <;> ring
  let Ψ : (x : halfSpace) →
    TangentSpace 𝓘(ℝ, Coord 2) x [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord 2) 3 := fun _ => T
  have h2 := weightForm_theta (Φ := Ψ) hσ (fun _ => hs) c (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 1 1)
  have h3 : ∀ u a b c : Coord 2, slotOfForm Ψ basePoint u ![a, b, c] = _ := h1
  have h4 : Φ basePoint = Ψ basePoint := rfl
  simp only [h3, ← formValue_weightForm_congr h4] at h2
  intro e
  generalize weightForm σ Φ (k := 1) Jacobi.Diagram.theta c = η at h2 ⊢
  refine Eq.trans h2 ?_
  simp
  ring

end FurtherTheorems.HyperkahlerWeights.SemiFlat
