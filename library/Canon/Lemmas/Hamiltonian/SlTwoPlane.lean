/-
The group `SL₂` on the symplectic plane.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SlTwoLie
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearAdjoint
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.AdjugateTangent
import Canon.Lemmas.Hamiltonian.MultiplicativeGroup
import Canon.Lemmas.InvariantTheory.Comodule.Points
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# The group `SL₂` on the symplectic plane

The group `SL₂` preserves the area form of `ℂ²`.  Its moment maps are all quadratic forms.

## Main definitions

* `FurtherTheorems.MooreTachikawa.slPlaneAction`: the Hamiltonian action.
-/

noncomputable section

open TensorProduct HopfAlgebra MvPolynomial Coalgebra HamiltonianWitness
open GarsideBaxter.MooreTachikawa PoissonPlane

namespace FurtherTheorems.MooreTachikawa

/-- The chain rule on the plane. -/
theorem pderiv_map (f : Plane ℂ →ₐ[ℂ] Plane ℂ) (i : Fin 2) (p : Plane ℂ) : pderiv i (f p) =
    f (pderiv 0 p) * pderiv i (f (X 0)) + f (pderiv 1 p) * pderiv i (f (X 1)) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [← MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p k hp =>
    rw [map_mul, Derivation.leibniz, hp]
    fin_cases k <;> simp <;> ring

/-- A map of the plane that preserves `{x, y} = 1` respects the bracket. -/
theorem map_planeBracket (f : Plane ℂ →ₐ[ℂ] Plane ℂ)
    (hf : planePoisson.bracket (f (X 0)) (f (X 1)) = 1) (a b : Plane ℂ) :
    f (planePoisson.bracket a b) = planePoisson.bracket (f a) (f b) := by
  rw [planeBracket_apply, one_mul] at hf ⊢
  rw [planeBracket_apply, one_mul, pderiv_map f 0 a, pderiv_map f 1 a, pderiv_map f 0 b,
    pderiv_map f 1 b, map_sub, map_mul, map_mul]
  linear_combination (f (pderiv 1 a) * f (pderiv 0 b) - f (pderiv 0 a) * f (pderiv 1 b)) * hf

/-- The coaction of the inverse on the coordinates. -/
def slPlaneCoact : Plane ℂ →ₐ[ℂ] Plane ℂ ⊗[ℂ] SpecialLinearFunctions ℂ 2 :=
  aeval fun i ↦ ∑ k, X k ⊗ₜ (SpecialLinearFunctions.generic ℂ 2).adjugate i k

theorem slPlaneCoact_X (i : Fin 2) : slPlaneCoact (X i) =
    ∑ k, X k ⊗ₜ (SpecialLinearFunctions.generic ℂ 2).adjugate i k :=
  aeval_X _ i

/-- The comodule of the functions on the plane. -/
def slPlaneComodule : RightComodule ℂ (SpecialLinearFunctions ℂ 2) (Plane ℂ) :=
  RightComodule.ofAlgHom slPlaneCoact
    (by
      have h : ((Algebra.TensorProduct.assoc ℂ ℂ ℂ _ _ _).toAlgHom.comp
          (Algebra.TensorProduct.map slPlaneCoact (AlgHom.id ℂ _))).comp slPlaneCoact =
          (Algebra.TensorProduct.map (AlgHom.id ℂ _)
            (Bialgebra.comulAlgHom ℂ _)).comp slPlaneCoact := by
        have hc : ∀ a b, comul (R := ℂ) (SpecialLinearFunctions.entry ℂ 2 a b) =
            ∑ c, SpecialLinearFunctions.entry ℂ 2 a c ⊗ₜ[ℂ] SpecialLinearFunctions.entry ℂ 2 c b :=
          SpecialLinearFunctions.comulAlg_entry ℂ 2
        have ha : ∀ i k, comul (R := ℂ) ((SpecialLinearFunctions.generic ℂ 2).adjugate i k) =
            ∑ l, (SpecialLinearFunctions.generic ℂ 2).adjugate l k ⊗ₜ[ℂ]
              (SpecialLinearFunctions.generic ℂ 2).adjugate i l := fun i k ↦ by
          fin_cases i <;> fin_cases k <;> simp [Matrix.adjugate_fin_two, Fin.sum_univ_two, hc,
            SpecialLinearFunctions.generic, neg_tmul, tmul_neg] <;> abel
        refine MvPolynomial.algHom_ext fun i ↦ ?_
        simp only [AlgHom.comp_apply, slPlaneCoact_X, map_sum, Algebra.TensorProduct.map_tmul,
          AlgHom.id_apply, Bialgebra.comulAlgHom_apply, sum_tmul, tmul_sum,
          AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.assoc_tmul, ha]
        exact Finset.sum_comm
      exact LinearMap.ext fun a ↦ DFunLike.congr_fun h a)
    (by
      have h : ((Algebra.TensorProduct.rid ℂ ℂ _).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id ℂ _) (Bialgebra.counitAlgHom ℂ _))).comp
            slPlaneCoact = AlgHom.id ℂ _ :=
        MvPolynomial.algHom_ext fun i ↦ by
          fin_cases i <;> simp [slPlaneCoact_X, counit_adjugate_generic]
      exact LinearMap.ext fun a ↦ DFunLike.congr_fun h a)

theorem isAlgebraCoaction_slPlaneComodule : slPlaneComodule.IsAlgebraCoaction :=
  RightComodule.isAlgebraCoaction_ofAlgHom _ _

/-- A point as an algebra endomorphism. -/
def slPlaneAct (g : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ) : Plane ℂ →ₐ[ℂ] Plane ℂ :=
  aeval fun i ↦ ∑ k, (g.mapMatrix (SpecialLinearFunctions.generic ℂ 2)).adjugate i k • X k

theorem slPlaneAct_X (g : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ) (i : Fin 2) : slPlaneAct g (X i) =
    ∑ k, (g.mapMatrix (SpecialLinearFunctions.generic ℂ 2)).adjugate i k • X k :=
  aeval_X _ i

theorem formAction_slPlaneComodule_X (φ : SpecialLinearFunctions ℂ 2 →ₗ[ℂ] ℂ) (i : Fin 2) :
    slPlaneComodule.formAction φ (X i) =
      ∑ k, φ ((SpecialLinearFunctions.generic ℂ 2).adjugate i k) • X k := by
  rw [RightComodule.formAction_apply,
    show slPlaneComodule.coact (X i) = _ from slPlaneCoact_X i]
  simp

/-- The contraction of the coaction with a point. -/
theorem formAction_slPlaneComodule (g : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ) (a : Plane ℂ) :
    slPlaneComodule.formAction g.toLinearMap a = slPlaneAct g a := by
  have h : isAlgebraCoaction_slPlaneComodule.point g = slPlaneAct g :=
    MvPolynomial.algHom_ext fun i ↦ by
      rw [RightComodule.IsAlgebraCoaction.point_apply, slPlaneAct_X, ← AlgHom.map_adjugate]
      exact formAction_slPlaneComodule_X _ i
  rw [← h, RightComodule.IsAlgebraCoaction.point_apply]
  rfl

/-- The quadratic form `ω(M x, x)` of a matrix. -/
def quadraticForm : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Plane ℂ where
  toFun M := M 0 1 • X 1 ^ 2 - M 1 0 • X 0 ^ 2 + (M 0 0 - M 1 1) • (X 0 * X 1)
  map_add' M N := by
    simp only [Matrix.add_apply]
    module
  map_smul' c M := by
    simp only [Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]
    module

theorem quadraticForm_apply (M : Matrix (Fin 2) (Fin 2) ℂ) : quadraticForm M =
    M 0 1 • X 1 ^ 2 - M 1 0 • X 0 ^ 2 + (M 0 0 - M 1 1) • (X 0 * X 1) :=
  rfl

theorem slPlaneAct_quadraticForm (g : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : slPlaneAct g (quadraticForm M) =
      quadraticForm (g.mapMatrix (SpecialLinearFunctions.generic ℂ 2) * M *
        (g.mapMatrix (SpecialLinearFunctions.generic ℂ 2)).adjugate) := by
  generalize hA : g.mapMatrix (SpecialLinearFunctions.generic ℂ 2) = A
  simp only [quadraticForm_apply, map_add, map_sub, map_smul, map_mul, map_pow, slPlaneAct_X, hA]
  simp only [Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.smul_eq_C_mul, map_add, map_sub,
    map_mul, map_neg]
  ring

theorem bracket_quadraticForm (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    planePoisson.bracket (quadraticForm M) (quadraticForm N) =
      (2 : ℂ) • quadraticForm (M * N - N * M) := by
  rw [two_smul]
  simp [quadraticForm_apply, planeBracket_apply, Fin.sum_univ_two, Matrix.mul_apply,
    MvPolynomial.smul_eq_C_mul]
  ring

/-- The points respect the bracket. -/
theorem slPlaneAct_bracket (g : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ) (a b : Plane ℂ) :
    slPlaneAct g (planePoisson.bracket a b) =
      planePoisson.bracket (slPlaneAct g a) (slPlaneAct g b) := by
  refine map_planeBracket _ ?_ a b
  have hd : (g.mapMatrix (SpecialLinearFunctions.generic ℂ 2)).det = 1 :=
    (g.map_det _).symm.trans ((congrArg g (SpecialLinearFunctions.det_generic ℂ 2)).trans g.map_one)
  rw [slPlaneAct_X, slPlaneAct_X]
  generalize g.mapMatrix (SpecialLinearFunctions.generic ℂ 2) = A at hd
  have hC := congrArg (C (σ := Fin 2)) ((Matrix.det_fin_two A).symm.trans hd)
  simp only [map_sub, map_mul, map_one] at hC
  simp [planeBracket_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, MvPolynomial.smul_eq_C_mul]
  linear_combination hC

/-- The moment map `ω(ξ x, x) / 2`. -/
def slPlaneComoment : PointDerivation ℂ (SpecialLinearFunctions ℂ 2) →ₗ[ℂ] Plane ℂ :=
  (2 : ℂ)⁻¹ • quadraticForm ∘ₗ SpecialLinearFunctions.tangentMatrix

theorem slPlaneComoment_apply (ξ : PointDerivation ℂ (SpecialLinearFunctions ℂ 2)) :
    slPlaneComoment ξ = (2 : ℂ)⁻¹ • quadraticForm (SpecialLinearFunctions.tangentMatrix ξ) :=
  rfl

/-- The moment map respects brackets. -/
theorem slPlaneComoment_lie (ξ η : PointDerivation ℂ (SpecialLinearFunctions ℂ 2)) :
    slPlaneComoment ⁅ξ, η⁆ = planePoisson.bracket (slPlaneComoment ξ) (slPlaneComoment η) := by
  simp only [slPlaneComoment_apply, map_smul, LinearMap.smul_apply, bracket_quadraticForm,
    SpecialLinearFunctions.tangentMatrix_lie, smul_smul]
  norm_num

/-- The points move the moment map by the adjoint action. -/
theorem slPlaneAct_slPlaneComoment (g : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ)
    (ξ : PointDerivation ℂ (SpecialLinearFunctions ℂ 2)) :
    slPlaneAct g (slPlaneComoment ξ) = slPlaneComoment (PointDerivation.adjoint g ξ) := by
  rw [slPlaneComoment_apply, slPlaneComoment_apply, map_smul, slPlaneAct_quadraticForm,
    SpecialLinearFunctions.tangentMatrix_adjoint_point]

/-- The moment map generates the infinitesimal action. -/
theorem bracket_slPlaneComoment (ξ : PointDerivation ℂ (SpecialLinearFunctions ℂ 2))
    (a : Plane ℂ) : planePoisson.bracket (slPlaneComoment ξ) a =
      slPlaneComodule.infinitesimal (PointDerivation.toForm ℂ _ ξ) a := by
  have hξ : RightComodule.IsPointDerivation (PointDerivation.toForm ℂ _ ξ) :=
    PointDerivation.toForm_mul ξ
  have h := SpecialLinearFunctions.trace_tangentMatrix ξ
  rw [Matrix.trace_fin_two, add_comm, ← eq_neg_iff_add_eq_zero] at h
  induction a using MvPolynomial.induction_on with
  | C c =>
    rw [show (C c : Plane ℂ) = c • 1 by rw [MvPolynomial.smul_eq_C_mul, mul_one], map_smul,
      map_smul, show planePoisson.bracket (slPlaneComoment ξ) 1 = 0 by
        simpa using planePoisson.leibniz (slPlaneComoment ξ) 1 1,
      RightComodule.infinitesimal_of_mem_invariants _ hξ]
    exact RightComodule.mem_invariants.mpr isAlgebraCoaction_slPlaneComodule.coact_one
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [planePoisson.leibniz, isAlgebraCoaction_slPlaneComodule.infinitesimal_mul hξ, hp]
    refine congrArg (_ + p * ·) (Eq.trans ?_ (formAction_slPlaneComodule_X _ i).symm)
    simp only [toForm_adjugate_generic]
    fin_cases i <;> simp [slPlaneComoment_apply, quadraticForm_apply, planeBracket_apply, h,
      two_mul, Fin.sum_univ_two] <;> module

/-- The Hamiltonian action of `SL₂` on the symplectic plane. -/
def slPlaneAction : HamiltonianAction planePoisson (ComplexAlgebraicGroup.specialLinear 2) where
  coaction := slPlaneComodule
  coact_one := isAlgebraCoaction_slPlaneComodule.coact_one
  coact_mul := isAlgebraCoaction_slPlaneComodule.coact_mul
  act_bracket g a b :=
    (formAction_slPlaneComodule g _).trans ((slPlaneAct_bracket g a b).trans
      (congrArg₂ (fun x y ↦ planePoisson.bracket x y) (formAction_slPlaneComodule g a).symm
        (formAction_slPlaneComodule g b).symm))
  comoment := slPlaneComoment
  comoment_lie := slPlaneComoment_lie
  comoment_adjoint g ξ :=
    (formAction_slPlaneComodule g _).trans (slPlaneAct_slPlaneComoment g ξ)
  bracket_comoment := bracket_slPlaneComoment

theorem slPlaneAction_act (g : (ComplexAlgebraicGroup.specialLinear 2).Point) :
    slPlaneAction.act g = slPlaneAct g :=
  AlgHom.ext fun a ↦ (slPlaneAction.act_apply g a).trans (formAction_slPlaneComodule g a)

/-- The group fixes the origin. -/
theorem constantCoeff_slPlaneAct (g : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ) (p : Plane ℂ) :
    constantCoeff (slPlaneAct g p) = constantCoeff p :=
  DFunLike.congr_fun (f := constantCoeff.comp (slPlaneAct g).toRingHom)
    (MvPolynomial.ringHom_ext (fun c ↦ by simp [slPlaneAct]) fun i ↦ by
      change constantCoeff (slPlaneAct g (X i)) = _
      rw [slPlaneAct_X]
      simp [MvPolynomial.smul_eq_C_mul]) p

open scoped Pointwise in
/-- The moment map vanishes at the origin, to second order. -/
theorem span_slPlaneComoment :
    Ideal.span (Set.range slPlaneComoment) = idealOfVars (Fin 2) ℂ ^ 2 := by
  rw [pow_two, Ideal.span_mul_span']
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · have hX : ∀ i j, (X i * X j : Plane ℂ) ∈ Ideal.span (Set.range X * Set.range X) := fun i j ↦
      Ideal.subset_span (Set.mul_mem_mul ⟨i, rfl⟩ ⟨j, rfl⟩)
    rintro _ ⟨ξ, rfl⟩
    rw [slPlaneComoment_apply, quadraticForm_apply, pow_two, pow_two]
    exact Submodule.smul_of_tower_mem _ _ (add_mem (sub_mem
      (Submodule.smul_of_tower_mem _ _ (hX 1 1)) (Submodule.smul_of_tower_mem _ _ (hX 0 0)))
        (Submodule.smul_of_tower_mem _ _ (hX 0 1)))
  · have key : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ), M.trace = 0 → (2 : ℂ)⁻¹ • quadraticForm M ∈
        Ideal.span (Set.range slPlaneComoment) := fun M hM ↦ by
      obtain ⟨ξ, rfl⟩ := SpecialLinearFunctions.exists_tangent hM
      exact Ideal.subset_span ⟨ξ, rfl⟩
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    have h₀ := key !![0, 0; -2, 0] (by simp [Matrix.trace_fin_two])
    have h₁ := key !![0, 2; 0, 0] (by simp [Matrix.trace_fin_two])
    have h₂ := key !![1, 0; 0, -1] (by simp [Matrix.trace_fin_two])
    fin_cases i <;> fin_cases j
    · simpa [quadraticForm_apply, pow_two] using h₀
    · simpa [quadraticForm_apply, ← two_smul ℂ, one_add_one_eq_two] using h₂
    · simpa [quadraticForm_apply, ← two_smul ℂ, one_add_one_eq_two, mul_comm] using h₂
    · simpa [quadraticForm_apply, pow_two] using h₁

/-- The moment map vanishes at the origin alone. -/
theorem mem_radical_span_slPlaneComoment (p : Plane ℂ) :
    p ∈ (Ideal.span (Set.range slPlaneComoment)).radical ↔ constantCoeff p = 0 := by
  rw [span_slPlaneComoment, Ideal.radical_pow _ two_ne_zero]
  refine ⟨fun ⟨n, hn⟩ ↦ eq_zero_of_pow_eq_zero (n := n) ((map_pow _ p n).symm.trans ?_),
    fun h ↦ Ideal.le_radical ?_⟩
  · exact (Ideal.span_le (I := RingHom.ker constantCoeff)).2 (by rintro _ ⟨j, rfl⟩; simp) hn
  · rw [← pow_one (idealOfVars (Fin 2) ℂ), mem_pow_idealOfVars_iff']
    intro x hx
    rwa [(Finsupp.degree_eq_zero_iff x).1 (Nat.lt_one_iff.1 hx)]

/-- Functions that the group fixes where the moment map vanishes have no linear part. -/
theorem constantCoeff_pderiv_of_invariant {p : Plane ℂ}
    (hp : ∀ g, slPlaneAct g p - p ∈ Ideal.span (Set.range slPlaneComoment)) (i : Fin 2) :
    constantCoeff (pderiv i p) = 0 := by
  have hsq : ∀ r ∈ idealOfVars (Fin 2) ℂ ^ 2, constantCoeff (pderiv i r) = 0 := fun r hr ↦ by
    rw [pow_two] at hr
    refine Submodule.mul_induction_on hr (fun a ha b hb ↦ ?_) fun a b ha hb ↦ by
      rw [map_add, map_add, ha, hb, add_zero]
    have h0 : ∀ c ∈ idealOfVars (Fin 2) ℂ, constantCoeff c = 0 := fun c hc ↦
      (Ideal.span_le (I := RingHom.ker constantCoeff)).2 (by rintro _ ⟨j, rfl⟩; simp) hc
    simp [Derivation.leibniz, h0 a ha, h0 b hb]
  let N : Matrix (Fin 2) (Fin 2) ℂ := !![-1, 0; 0, -1]
  have hN : N.det = 1 := by simp [N]
  let g : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ := SpecialLinearFunctions.lift N hN
  have hg : ∀ i, slPlaneAct g (X i) = -X i := fun i ↦ by
    rw [slPlaneAct_X, show g.mapMatrix (SpecialLinearFunctions.generic ℂ 2) = N from
      Matrix.ext (SpecialLinearFunctions.lift_entry N hN)]
    fin_cases i <;> simp [N, Matrix.adjugate_fin_two]
  have h := hsq _ (span_slPlaneComoment ▸ hp g)
  rw [map_sub, pderiv_map, hg, hg] at h
  fin_cases i <;> simpa [constantCoeff_slPlaneAct, ← neg_add', self_eq_neg, ← two_mul] using h

end FurtherTheorems.MooreTachikawa
