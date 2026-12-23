/-
Hitchin's tensor as a sum of squares of vector fields.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFamilies
import Canon.Lemmas.FurtherNotions.ExplicitFormula.HitchinForm
import Canon.Lemmas.FurtherNotions.HitchinFormula.Tensor

/-!
# Hitchin's tensor as a sum of squares

The derivative of the complex structure of the moduli space along a path in Teichmüller space is the
contraction of a symmetric tensor with the symplectic form.  In a Hamiltonian frame this tensor is a
combination of products of vector fields, and polarisation makes it a sum of squares.

## Main results

* `FurtherNotions.ExplicitFormula.exists_isContractionOfSquares_of_frame`
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn Disproofs
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherNotions.ExplicitFormula

section LinearAlgebra

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]

/-- The contraction of a sum of squares in real terms. -/
theorem isContractionOfSquares_iff {η : E → E → ℝ} {J J' : E → E} {X : ι → E} :
    IsContractionOfSquares η J J' X ↔
      ∀ Z, J' Z = ∑ r, (η (X r) Z • X r - η (J (X r)) Z • J (X r)) := by
  simp [IsContractionOfSquares, complexLinearForm, sub_eq_add_neg]

/-- The vectors whose squares add up to `∑ A_ij V_i ⊗ V_j / 2`, by polarisation. -/
def polarVector (J : E → E) (A : ι → ι → ℝ) (V : ι → E) (r : ι × ι × Bool) : E :=
  (√8)⁻¹ • if r.2.2 then A r.1 r.2.1 • V r.1 + V r.2.1 else J (A r.1 r.2.1 • V r.1 - V r.2.1)

/-- **Polarisation.**  An endomorphism that anticommutes with the complex structure and is given by
a symmetric combination of products of vectors is given by squares. -/
theorem isContractionOfSquares_polarVector {B : LinearMap.BilinForm ℝ E} {J : E →ₗ[ℝ] E}
    {J' : E → E} (hJ : ∀ v, J (J v) = -v) (hB : ∀ v w, B (J v) (J w) = B v w)
    (hJ' : ∀ v, J' (J v) = -J (J' v)) {A : ι → ι → ℝ} (hA : ∀ i j, A i j = A j i) {V : ι → E}
    (h : ∀ Z, J' Z = ∑ i, ∑ j, (A i j * B (V i) Z) • V j) :
    IsContractionOfSquares (fun v w => B v w) J J' (polarVector J A V) := by
  refine isContractionOfSquares_iff.2 fun Z => ?_
  -- the sum of the two squares for a pair of indices
  have h1 : ∀ i j, ∑ b : Bool, (B (polarVector J A V (i, j, b)) Z • polarVector J A V (i, j, b) -
      B (J (polarVector J A V (i, j, b))) Z • J (polarVector J A V (i, j, b))) =
        (4 : ℝ)⁻¹ • (((A i j * B (V i) Z) • V j - (A i j * B (J (V i)) Z) • J (V j)) +
          ((A j i * B (V j) Z) • V i - (A j i * B (J (V j)) Z) • J (V i))) := fun i j => by
    have h2 : ∀ u, B ((√8)⁻¹ • u) Z • (√8)⁻¹ • u - B (J ((√8)⁻¹ • u)) Z • J ((√8)⁻¹ • u) =
        (8 : ℝ)⁻¹ • (B u Z • u - B (J u) Z • J u) := fun u => by
      have h8 : (√8)⁻¹ * (√8)⁻¹ = (8 : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      simp only [← h8, map_smul, LinearMap.smul_apply, smul_eq_mul]
      module
    refine (Fintype.sum_bool _).trans ((congrArg₂ (· + ·) (h2 _) (h2 _)).trans ?_)
    simp only [if_true, Bool.false_eq_true, if_false, map_smul, smul_eq_mul, LinearMap.smul_apply,
      map_add, map_sub, hJ, map_neg, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      hA j i]
    module
  have h3 : ∑ i, ∑ j, ((A i j * B (V i) Z) • V j - (A i j * B (J (V i)) Z) • J (V j)) =
      (2 : ℝ) • J' Z := by
    have h4 : ∀ v, B (J v) Z = -B v (J Z) := fun v => by rw [← hB v, hJ, map_neg, neg_neg]
    have h5 : J' Z = J (J' (J Z)) := by rw [hJ', map_neg, hJ, neg_neg]
    rw [two_smul]
    refine Eq.trans ?_ (congrArg₂ (· + ·) (h Z) (h5.trans (congrArg J (h (J Z))))).symm
    simp only [h4, map_sum, map_smul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by module
  simp only [Fintype.sum_prod_type, h1, ← Finset.smul_sum, Finset.sum_add_distrib, h3]
  rw [Finset.sum_comm, h3]
  module

end LinearAlgebra

section Variation

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
  {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) (t : ℝ)
  (m : irreducibleModuli g n d) (v w : EuclideanSpace ℝ (Fin (moduliDim g n)))

/-- The variation of the complex structure and its composite with the complex structure are
symmetric for the symplectic form. -/
theorem form_complexStructureVariation_comm :
    Q.form m (Q.complexStructureVariation c hc t m v) w =
        Q.form m (Q.complexStructureVariation c hc t m w) v ∧
      Q.form m (Q.complexStructure (c t) (hc.1 t) m (Q.complexStructureVariation c hc t m v)) w =
        Q.form m (Q.complexStructure (c t) (hc.1 t) m (Q.complexStructureVariation c hc t m w))
          v := by
  obtain ⟨G, hG⟩ := HitchinFormula.exists_isHitchinTensor Q hc t
  have h1 : ∀ v w, G m (Q.formCovector m w) (Q.formCovector m v) = (1 / 2 : ℂ) *
      ((Q.form m (Q.complexStructureVariation c hc t m v) w : ℂ) - Complex.I *
        (Q.form m (Q.complexStructure (c t) (hc.1 t) m (Q.complexStructureVariation c hc t m v)) w :
          ℂ)) := fun v w => (hG m).contract _ _
  have h2 := mul_left_cancel₀ (by norm_num)
    ((h1 v w).symm.trans (((hG m).symm _ _).trans (h1 w v)))
  constructor
  · simpa using congrArg Complex.re h2
  · simpa using congrArg Complex.im h2

/-- The variation of the complex structure anticommutes with the complex structure. -/
theorem complexStructureVariation_complexStructure :
    Q.complexStructureVariation c hc t m (Q.complexStructure (c t) (hc.1 t) m v) =
      -Q.complexStructure (c t) (hc.1 t) m (Q.complexStructureVariation c hc t m v) := by
  refine eq_neg_of_add_eq_zero_left (eq_zero_of_curvatureMap Q m _ fun w => ?_)
  have h1 : ∀ v w, curvatureMap Q m v w = 2 * Real.pi * Q.form m v w := fun _ _ => rfl
  rw [map_add, add_apply, h1, h1, (form_complexStructureVariation_comm hc t m _ w).1, form_swap,
    form_complexStructure_comm, (form_complexStructureVariation_comm hc t m w v).2]
  ring

end Variation

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {ι : Type*} [Fintype ι]
  {H : ι → irreducibleModuli g n d → ℝ}
  {V Y : ι → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {W : ι → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
  (hF : letI := Q.charted; letI := Q.isManifold;
    IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H V Y W)
  {Z : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  (hZ : letI := Q.charted; letI := Q.isManifold;
    ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
      fun m => (⟨m, Z m⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d)))

include hF

/-- A vector field is smooth when the differentials of the functions of a frame are smooth on it. -/
theorem contMDiff_field_of_frame
    (h : ∀ i, Q.IsSmoothFunction fun m => Q.dFunction (H i) m (Z m)) :
    letI := Q.charted
    letI := Q.isManifold
    ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
      fun m => (⟨m, Z m⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d)) := by
  let := Q.charted
  let := Q.isManifold
  refine (ContMDiff.sum_section fun i (_ : i ∈ Finset.univ) =>
    ContMDiff.smul_section (h i) (hF.contMDiff_dual i)).congr fun m => ?_
  exact congrArg (Bundle.TotalSpace.mk m) (hF.sum_smul_dual m (Z m)).symm

include hZ

/-- The complex structure maps smooth vector fields to smooth vector fields. -/
theorem contMDiff_complexStructure {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) :
    letI := Q.charted
    letI := Q.isManifold
    ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
      fun m => (⟨m, Q.complexStructure h hh m (Z m)⟩ :
        TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d)) := by
  let := Q.charted
  have := Q.isManifold
  refine contMDiff_field_of_frame hF fun i => ?_
  exact (contMDiff_dFunction_complexStructure (T := ℝ) (c := fun _ => h)
    (hasHolomorphicFamilies_charted Q.toPrequantumModuli) (fun _ => hh)
    (fun _ _ _ => contDiff_const) (hF.contMDiff_function i) hZ).comp
      (contMDiff_const (c := 0).prodMk contMDiff_id)

/-- The variation of the complex structure maps smooth vector fields to smooth vector fields. -/
theorem contMDiff_complexStructureVariation {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) (t : ℝ) :
    letI := Q.charted
    letI := Q.isManifold
    ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
      fun m => (⟨m, Q.complexStructureVariation c hc t m (Z m)⟩ :
        TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d)) := by
  let := Q.charted
  have := Q.isManifold
  refine contMDiff_field_of_frame hF fun i => ?_
  have h1 := (contMDiff_lineDeriv_family (contMDiff_dFunction_complexStructure
    (hasHolomorphicFamilies_charted Q.toPrequantumModuli) hc.1 hc.2 (hF.contMDiff_function i) hZ)
    1).comp (contMDiff_const (c := t).prodMk contMDiff_id)
  refine h1.congr fun m => ?_
  have h2 := ((FurtherTheory.Faithful.contDiff_complexStructure (hasHolomorphicFamilies_charted
    Q.toPrequantumModuli) hc.1 hc.2 m (Z m)).differentiable (by simp) (t + 0)).hasDerivAt
  have h3 := ((rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ) (H i) m).hasFDerivAt.comp_hasDerivAt _
    h2).comp_const_add t 0
  rw [add_zero] at h3
  simp only [Function.comp_apply, smul_eq_mul, mul_one]
  exact h3.deriv.symm

omit hZ in
/-- **Hitchin's tensor is a sum of squares** of smooth vector fields. -/
theorem exists_isContractionOfSquares_of_frame {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) (t : ℝ) :
    letI := Q.charted
    letI := Q.isManifold
    ∃ (R : ℕ) (X : Fin R → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))),
      (∀ r, ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
        fun m => (⟨m, X r m⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d))) ∧
      ∀ m, IsContractionOfSquares (Q.hitchinForm m) (Q.complexStructure (c t) (hc.1 t) m)
        (Q.complexStructureVariation c hc t m) fun r => X r m := by
  let := Q.charted
  let := Q.isManifold
  have ha : (ampleMultiple n d : ℝ) ≠ 0 := by
    exact_mod_cast (pos_of_mul_pos_right (ampleMultiple_pos Q) zero_le_two).ne'
  let A : ι → ι → irreducibleModuli g n d → ℝ := fun i j m =>
    -ampleMultiple n d * curvatureMap Q m (Q.complexStructureVariation c hc t m (Y i m)) (Y j m)
  let X : ι × ι × Bool → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) :=
    fun r m => polarVector (Q.complexStructure (c t) (hc.1 t) m) (fun i j => A i j m)
      (fun i => V i m) r
  have hA : ∀ i j, Q.IsSmoothFunction (A i j) := fun i j => contMDiff_const.mul
    (contMDiff_curvatureMap Q (contMDiff_complexStructureVariation hF (hF.contMDiff_dual i) hc t)
      (hF.contMDiff_dual j))
  have hX : ∀ r, ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
      fun m => (⟨m, X r m⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d)) := by
    rintro ⟨i, j, b⟩
    have h1 := ContMDiff.smul_section (hA i j) (hF.contMDiff_hamiltonian i)
    cases b with
    | true => exact (h1.add_section (hF.contMDiff_hamiltonian j)).const_smul_section (a := (√8)⁻¹)
    | false =>
      exact (contMDiff_complexStructure hF (h1.sub_section (hF.contMDiff_hamiltonian j))
        (hc.1 t)).const_smul_section (a := (√8)⁻¹)
  refine ⟨_, fun r => X ((Fintype.equivFin _).symm r), fun r => hX _, fun m =>
    isContractionOfSquares_iff.2 fun Z => ?_⟩
  obtain ⟨J, hJ⟩ := exists_linearMap_complexStructure (Q := Q) (hc.1 t) m
  let B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin (moduliDim g n))) :=
    -(ampleMultiple n d : ℝ)⁻¹ • (curvatureMap Q m).toLinearMap₁₂
  have h0 : ∀ v w, curvatureMap Q m v w = 2 * Real.pi * Q.form m v w := fun _ _ => rfl
  have hB : ∀ v w, B v w = Q.hitchinForm m v w := fun v w => by
    have h1 : B v w = -(ampleMultiple n d : ℝ)⁻¹ * curvatureMap Q m v w := rfl
    rw [h1, h0, hitchinForm_eq, neg_mul]
  have hs : ∀ v w, curvatureMap Q m (Q.complexStructureVariation c hc t m v) w =
      curvatureMap Q m (Q.complexStructureVariation c hc t m w) v := fun v w =>
    congrArg (2 * Real.pi * ·) (form_complexStructureVariation_comm hc t m v w).1
  have h1 := isContractionOfSquares_iff.1 (isContractionOfSquares_polarVector (B := B) (J := J)
    (J' := Q.complexStructureVariation c hc t m) (A := fun i j => A i j m) (V := fun i => V i m)
    (fun v => by rw [hJ, hJ]; exact (Q.complexStructureData (c t) (hc.1 t) m).2.1 v)
    (fun v w => by
      simp only [hB, hJ, hitchinForm_eq]
      exact congrArg (fun x => -(_ * (2 * Real.pi * x)))
        (form_complexStructure Q (c t) (hc.1 t) m v w))
    (fun v => by rw [hJ, hJ]; exact complexStructureVariation_complexStructure hc t m v)
    (fun i j => congrArg (-(ampleMultiple n d : ℝ) * ·) (hs _ _))
    (fun Z => by
      rw [Finset.sum_comm]
      refine (hF.sum_form_smul (eq_zero_of_curvatureMap Q m) _).symm.trans
        (Finset.sum_congr rfl fun j _ => ?_)
      rw [← Finset.sum_smul, hs]
      conv_lhs => rw [← hF.sum_form_smul (eq_zero_of_curvatureMap Q m)
        (Q.complexStructureVariation c hc t m (Y j m))]
      rw [map_sum, sum_apply]
      refine congrArg (· • V j m) (Finset.sum_congr rfl fun i _ => ?_)
      have h1 : B (V i m) Z = -(ampleMultiple n d : ℝ)⁻¹ * curvatureMap Q m (V i m) Z := rfl
      rw [h1, map_smul, smul_apply, smul_eq_mul, hs]
      simp only [A]
      field_simp)) Z
  rw [funext hJ] at h1
  simp only [hB] at h1
  exact h1.trans (Equiv.sum_comp (Fintype.equivFin (ι × ι × Bool)).symm _).symm

end FurtherNotions.ExplicitFormula

end
