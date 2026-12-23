/-
The variation of the complex structures of the moduli space in coordinates of Teichmüller space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Quantum
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Reduction

/-!
# The variation of the complex structures

The derivatives of the complex structures in the coordinate directions of Teichmüller space are
linear, symmetric for the symplectic form, and depend smoothly on the coordinates and the point.

## Main results

* `FurtherTheory.Faithful.contMDiff_lineDeriv_family`: derivatives of smooth families in a direction
  of the parameter.
* `FurtherTheory.Faithful.form_coordVariation_comm`,
  `FurtherTheory.Faithful.form_coordVariation_complexStructure_comm`: symmetry.
-/

open FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

/-- The derivative of a smooth family of functions in a direction of the parameter is a smooth
family. -/
theorem contMDiff_lineDeriv_family {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : T × M → G}
    (hf : ContMDiff (𝓘(ℝ, T).prod I) 𝓘(ℝ, G) ∞ f) (e : T) :
    ContMDiff (𝓘(ℝ, T).prod I) 𝓘(ℝ, G) ∞
      fun q : T × M => deriv (fun τ : ℝ => f (q.1 + τ • e, q.2)) 0 := by
  intro q
  have h := ContMDiffAt.mfderiv (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, G))
    (fun (r : T × M) (x : ℝ) => f (r.1 + x • e, r.2)) (fun _ => (0 : ℝ)) (x₀ := q) (m := ∞)
    (ContMDiffAt.comp (g := f) (f := fun r : (T × M) × ℝ => (r.1.1 + r.2 • e, r.1.2)) (q, 0) (hf _)
      (((contMDiff_fst.comp contMDiff_fst).add (contMDiff_snd.smul contMDiff_const)).prodMk
        (contMDiff_snd.comp contMDiff_fst)).contMDiffAt)
    contMDiffAt_const (by simp)
  erw [inTangentCoordinates_model_space] at h
  simp only [mfderiv_eq_fderiv] at h
  exact h.clm_apply (contMDiffAt_const (c := (1 : ℝ)))

variable {g n N : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}

/-- The form of a prequantised moduli space is symplectic. -/
theorem exists_symplecticForm_eq (Q : QuantumModuli g n d) :
    letI := Q.charted
    letI := Q.isManifold
    ∃ σ : SymplecticForm (𝓡 (moduliDim g n)) (irreducibleModuli g n d),
      ∀ m v w, σ.toFun m ![v, w] = Q.form m v w := by
  let := Q.charted
  let := Q.isManifold
  exact IsAtiyahBottForm.exists_symplecticForm Q.symplecticForm_eq Q.smooth_iff
    (two_pos.trans_le Q.two_le_genus) (ampleMultiple_pos Q).ne'

/-- The symplectic form is antisymmetric. -/
theorem form_swap (m : irreducibleModuli g n d) (v w : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    Q.form m v w = -Q.form m w v := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨σ, hσ⟩ := exists_symplecticForm_eq Q
  have h := (σ.toFun m).toAlternatingMap.map_swap ![w, v] (show (0 : Fin 2) ≠ 1 by decide)
  have e : ![v, w] = ![w, v] ∘ Equiv.swap 0 1 := funext fun i => by fin_cases i <;> rfl
  exact (hσ m v w).symm.trans ((congrArg (fun u => σ.toFun m u) e).trans
    (h.trans (congrArg Neg.neg (hσ m w v))))

/-- The complex structure is linear. -/
theorem isLinearMap_complexStructure {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (m : irreducibleModuli g n d) :
    IsLinearMap ℝ (Q.complexStructure h hh m) := by
  obtain ⟨J, hJ⟩ := exists_linearMap_complexStructure (Q := Q) hh m
  rw [← funext hJ]
  exact J.isLinear

/-- The complex structure is symmetric for the symplectic form. -/
theorem form_complexStructure_comm {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (m : irreducibleModuli g n d)
    (v w : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    Q.form m (Q.complexStructure h hh m v) w = Q.form m (Q.complexStructure h hh m w) v := by
  have h1 : Q.complexStructure h hh m (Q.complexStructure h hh m v) = -v :=
    (Q.complexStructureData h hh m).2.1 v
  rw [← form_complexStructure Q h hh, h1, form_swap]
  let := Q.charted
  exact (congrArg Neg.neg (map_neg (Q.symplecticForm m (Q.complexStructure h hh m w)) v)).trans
    (neg_neg _)

section Variation

variable {C : TeichmullerCoordinates g N}
  (hD : ∀ (m : irreducibleModuli g n d) (X : EuclideanSpace ℝ (Fin (moduliDim g n))),
    Differentiable ℝ fun y => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m X)

include hD

/-- The variation is the derivative of the complex structure. -/
theorem hasDerivAt_coordVariation (y : EuclideanSpace ℝ (Fin N)) (i : Fin N)
    (m : irreducibleModuli g n d) (X : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    HasDerivAt (fun τ : ℝ => Q.complexStructure (C.lift (y + τ • EuclideanSpace.single i 1))
      (C.isTeichmullerPoint_lift _) m X) (coordVariation Q C y i m X) 0 := by
  have h1 : DifferentiableAt ℝ (fun τ : ℝ => y + τ • EuclideanSpace.single i (1 : ℝ)) 0 := by
    fun_prop
  exact (((hD m X) _).comp (0 : ℝ) h1).hasDerivAt

/-- The variation of the complex structure is linear. -/
theorem isLinearMap_coordVariation (y : EuclideanSpace ℝ (Fin N)) (i : Fin N)
    (m : irreducibleModuli g n d) : IsLinearMap ℝ (coordVariation Q C y i m) where
  map_add v w := by
    refine (hasDerivAt_coordVariation hD y i m (v + w)).unique ?_
    simp only [(isLinearMap_complexStructure (Q := Q) (C.isTeichmullerPoint_lift _) m).map_add]
    exact (hasDerivAt_coordVariation hD y i m v).add (hasDerivAt_coordVariation hD y i m w)
  map_smul a v := by
    refine (hasDerivAt_coordVariation hD y i m (a • v)).unique ?_
    simp only [(isLinearMap_complexStructure (Q := Q) (C.isTeichmullerPoint_lift _) m).map_smul]
    exact (hasDerivAt_coordVariation hD y i m v).const_smul a

/-- The variation of the complex structure is symmetric for the symplectic form. -/
theorem form_coordVariation_comm (y : EuclideanSpace ℝ (Fin N)) (i : Fin N)
    (m : irreducibleModuli g n d) (v w : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    Q.form m (coordVariation Q C y i m v) w = Q.form m (coordVariation Q C y i m w) v := by
  let := Q.charted
  have h1 : ∀ v w : EuclideanSpace ℝ (Fin (moduliDim g n)), HasDerivAt
      (fun τ : ℝ => Q.form m (Q.complexStructure (C.lift (y + τ • EuclideanSpace.single i 1))
        (C.isTeichmullerPoint_lift _) m v) w) (Q.form m (coordVariation Q C y i m v) w) 0 :=
    fun v w => by
      let B : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ]
        EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ := Q.symplecticForm m
      exact (B.flip w).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_coordVariation hD y i m v)
  have h2 := h1 w v
  simp only [form_complexStructure_comm _ m w v] at h2
  exact (h1 v w).unique h2

/-- The variation of the complex structure composed with the complex structure is symmetric for the
symplectic form. -/
theorem form_coordVariation_complexStructure_comm (y : EuclideanSpace ℝ (Fin N)) (i : Fin N)
    (m : irreducibleModuli g n d) (v w : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    Q.form m (coordVariation Q C y i m v)
        (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m w) =
      Q.form m (coordVariation Q C y i m w)
        (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m v) := by
  let := Q.charted
  let B : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ]
    EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ := Q.symplecticForm m
  have h1 := (B.hasFDerivAt_of_bilinear (hasDerivAt_coordVariation hD y i m v).hasFDerivAt
    (hasDerivAt_coordVariation hD y i m w).hasFDerivAt).hasDerivAt
  have h2 : ∀ τ : ℝ, B (Q.complexStructure (C.lift (y + τ • EuclideanSpace.single i 1))
      (C.isTeichmullerPoint_lift _) m v) (Q.complexStructure
        (C.lift (y + τ • EuclideanSpace.single i 1)) (C.isTeichmullerPoint_lift _) m w) = B v w :=
    fun τ => form_complexStructure Q _ _ m v w
  have h3 := (h1.congr_of_eventuallyEq (.of_forall fun τ => (h2 τ).symm)).unique
    (hasDerivAt_const (0 : ℝ) (B v w))
  simp only [zero_smul, add_zero] at h3
  have h4 : B (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m v)
      ((1 : ℝ) • coordVariation Q C y i m w) + B ((1 : ℝ) • coordVariation Q C y i m v)
        (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m w) = 0 := h3
  rw [one_smul, one_smul] at h4
  exact (eq_neg_of_add_eq_zero_right h4).trans (form_swap m _ _).symm

end Variation

end FurtherTheory.Faithful

end
