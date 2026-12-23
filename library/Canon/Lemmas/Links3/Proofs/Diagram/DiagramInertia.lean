/-
The inertia indices of a diagram are those of its linking matrix.
-/
import Canon.Bridge.Proofs.LMO.Geometry
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Links3.Proofs.Diagram.DiagramLinkingNumber
import Canon.Lemmas.Links3.Proofs.Knot.FramingNumber

/-!
# Positive and negative eigenvalues of the linking matrix of a diagram

`Canon.LinkDiagram.positiveIndex` is the positive index of inertia of a quadratic form, that of
twice the linking matrix of a diagram with its blackboard framing.  The official
`Matrix.posInertia` counts the positive eigenvalues of a real matrix.  By Sylvester's law the index
is the number of positive eigenvalues of the linking matrix itself, whether this is read from the
diagram or from the framed link that it represents.

## Main results

* `Published3.Links.positiveIndex_eq_posInertia`, `Published3.Links.negativeIndex_eq_negInertia`:
  for the linking matrix read from the diagram.
* `Published3.Links.RepresentsFramed.positiveIndex_eq_posInertia`: for the framed link.
-/

noncomputable section

open scoped Manifold
open Matrix

namespace Published3.Links

variable {D : Canon.LinkDiagram}

/-- The linking matrix read from a diagram with its blackboard framing: the self-writhes of the
components on the diagonal, their linking numbers off it. -/
def diagramLinkingMatrix (D : Canon.LinkDiagram) : Matrix D.Component D.Component ℝ :=
  Matrix.of fun x y => if h : x = y then (D.selfWrithe x : ℝ) else D.linkingNumber h

/-- The doubled linking matrix of a diagram is symmetric. -/
theorem isSymm_doubledLinkingMatrix (D : Canon.LinkDiagram) : D.doubledLinkingMatrix.IsSymm :=
  Matrix.IsSymm.ext fun _ _ => Finset.sum_congr rfl fun _ _ => congrArg _ (add_comm _ _)

/-- The doubled linking matrix of a diagram is twice its linking matrix. -/
theorem map_doubledLinkingMatrix (D : Canon.LinkDiagram) :
    D.doubledLinkingMatrix.map (Int.cast : ℤ → ℝ) = (2 : ℝ) • diagramLinkingMatrix D := by
  ext x y
  rw [Matrix.map_apply, Matrix.smul_apply, diagramLinkingMatrix, Matrix.of_apply, smul_eq_mul]
  split_ifs with h
  · subst h
    rw [D.doubledLinkingMatrix_self]
    push_cast
    rfl
  · exact_mod_cast (two_mul_linkingNumber_eq h).symm

/-- The linking matrix of a diagram is symmetric. -/
theorem isHermitian_diagramLinkingMatrix (D : Canon.LinkDiagram) :
    (diagramLinkingMatrix D).IsHermitian := by
  have h := (isSymm_doubledLinkingMatrix D).map (Int.cast : ℤ → ℝ)
  rw [map_doubledLinkingMatrix] at h
  refine Matrix.IsHermitian.ext fun x y => mul_left_cancel₀ (two_ne_zero (α := ℝ)) ?_
  exact h.apply x y

/-- Twice a real matrix is congruent to it. -/
theorem exists_two_smul_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) :
    ∃ P : Matrix ι ι ℝ, IsUnit P.det ∧ (2 : ℝ) • B = Pᵀ * B * P := by
  refine ⟨√2 • 1, ?_, ?_⟩
  · rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact (pow_ne_zero _ (by positivity)).isUnit
  · rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, Real.mul_self_sqrt zero_le_two]

/-- **The positive index of a diagram** is the number of positive eigenvalues of its linking
matrix. -/
theorem positiveIndex_eq_posInertia (D : Canon.LinkDiagram) :
    D.positiveIndex = (diagramLinkingMatrix D).posInertia := by
  obtain ⟨P, hP, h⟩ := exists_two_smul_eq (diagramLinkingMatrix D)
  rw [← (isHermitian_diagramLinkingMatrix D).posInertia_congr P hP, ← h,
    ← map_doubledLinkingMatrix]
  exact (Canon.IntegralForm.posInertia_map_intCast (isSymm_doubledLinkingMatrix D)).symm

/-- **The negative index of a diagram** is the number of negative eigenvalues of its linking
matrix. -/
theorem negativeIndex_eq_negInertia (D : Canon.LinkDiagram) :
    D.negativeIndex = (diagramLinkingMatrix D).negInertia := by
  obtain ⟨P, hP, h⟩ := exists_two_smul_eq (diagramLinkingMatrix D)
  rw [← (isHermitian_diagramLinkingMatrix D).negInertia_congr P hP, ← h,
    ← map_doubledLinkingMatrix]
  exact (Canon.IntegralForm.negInertia_map_intCast (isSymm_doubledLinkingMatrix D)).symm

/-- **The positive index of a diagram of a framed link** `K` of `ℝ³` is the number of positive
eigenvalues of the linking matrix of `K`, with the self-linking numbers of the components on the
diagonal. -/
theorem RepresentsFramed.positiveIndex_eq_posInertia {n : ℕ}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : D.RepresentsFramed K.toPeriodOneFramed)
    {f : Fin n → ℤ} (hf : ∀ i, (Knot.FramedLink.component K i).IsSelfLinkingNumber (f i)) :
    D.positiveIndex = ((K.toLink.toSphere.linkingMatrix f).map (Int.cast : ℤ → ℝ)).posInertia := by
  have hK := K.ofPeriodOneFramed_toPeriodOneFramed
  have e : K.toLink.toSphere.linkingMatrix f = K.toPeriodOneFramed.linkingMatrix := by
    have h1 := Knot.Link.linkingMatrix_toSphere_ofPeriodOne K.toPeriodOneFramed (Equiv.refl _)
    have h2 : (fun i : Fin n => K.toPeriodOneFramed.framingNumber i) = f := funext fun i =>
      framingNumber_eq_iff_isSelfLinkingNumber.2 (hK.symm ▸ hf i)
    have h3 : Knot.Link.ofPeriodOne K.toPeriodOneFramed.toLink (Equiv.refl _) = K.toLink :=
      congrArg Knot.FramedLink.toLink hK
    rw [h3] at h1
    exact (congrArg _ h2.symm).trans h1
  rw [h.indices_eq_inertia.1, e]
  exact (Canon.IntegralForm.posInertia_map_intCast
    K.toPeriodOneFramed.isSymm_linkingMatrix).symm

end Published3.Links

end
