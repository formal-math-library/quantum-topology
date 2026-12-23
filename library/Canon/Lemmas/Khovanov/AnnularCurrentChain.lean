/-
The sl2 current operators of an annular diagram satisfy the current relations.
-/
import Canon.Khovanov.CurrentAlgebraAction
import Canon.Lemmas.Khovanov.PlanarWeightedCube
import Canon.Lemmas.Khovanov.CurrentHomologyAction

/-!
# The current relations on the chains of an annular diagram

Let weights on the arcs of an annular diagram give an essential circle its sign and a trivial
circle `0` (`KhovanovB.IsAnnularWeight`).  Then the operators of `KhovanovB.currentOperator` are
those of the weighted cube, so they satisfy `KhovanovB.CurrentRelations` with the sutured
differential, over any commutative ring (`KhovanovB.annular_currentRelations`), and
`KhovanovB.currentOperator` is the pair operator of these relations.
-/

namespace KhovanovB

open Diagram CircleWeight HomogeneousPart Matrix

universe u

/-- Weights on the arcs give the essential circles their signs and the trivial circles zero. -/
def IsAnnularWeight (A : AnnularPD) (w : A.toPD.Edge → ℤ) : Prop :=
  ∀ s C, circleWeight (A.toPD.circleOf s) w C =
    if A.IsEssential s C then A.circleSign s C else 0

variable {A : AnnularPD} {w : A.toPD.Edge → ℤ}

/-- Annular weights of circles are `-1`, `0` or `1`. -/
theorem IsAnnularWeight.abs_le (hw : IsAnnularWeight A w) (s : A.toPD.State)
    (C : A.toPD.Circle s) : |circleWeight (A.toPD.circleOf s) w C| ≤ 1 := by
  rw [hw]
  split_ifs
  · rcases neg_one_pow_eq_or ℤ (A.innerEssentialCircles s C).card with h | h <;>
      simp [AnnularPD.circleSign, h]
  · simp

/-- With annular weights the annular grading is the annular degree of the weighted cube. -/
theorem IsAnnularWeight.kDegree_eq (hw : IsAnnularWeight A w) (x : EnhancedState A.toPD) :
    annularDeg A.toPD.circleOf w (EnhancedState.equivSigma A.toPD x) = kDegree A x := by
  unfold annularDeg kDegree
  show ∑ C : A.toPD.Circle x.state, _ = _
  simp only [Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun C _ => ?_
  show |circleWeight (A.toPD.circleOf x.state) w C| * labelSign (x.label C) = _
  rw [hw]
  by_cases hC : A.IsEssential x.state C
  · rcases neg_one_pow_eq_or ℤ (A.innerEssentialCircles x.state C).card with h | h <;>
      cases hb : x.label C <;> simp [hC, AnnularPD.circleSign, h, labelSign]
  · simp [hC]

/-- The component of Khovanov's differential of annular degree `r` is a part of Lee's matrix. -/
theorem kComponent_mul_eq (R : Type u) [CommRing R] (hw : IsAnnularWeight A w) (r : ℤ) :
    kComponent R mulCoeff comulCoeff A r =
      chainHom R A.toPD (part (biDeg A.toPD.circleOf w) (0, r) (planarLeeCube A.toPD))ᵀ := by
  rw [chainHom_transpose]
  refine congrArg Matrix.vecMulLinear (Matrix.ext fun x y => ?_)
  simp only [Matrix.of_apply, part_apply, biDeg, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    add_zero, hw.kDegree_eq, ← qDegree_eq_cube, cubeIncidence_mul_eq]
  by_cases hk : kDegree A y = kDegree A x + r <;> by_cases hq : y.qDegree = x.qDegree <;>
    simp [hk, hq]

/-- The component of Lee's map `Φ` that raises the annular degree by two is a part of Lee's
matrix. -/
theorem kComponent_phi_eq (R : Type u) [CommRing R] (hw : IsAnnularWeight A w) :
    kComponent R phiMulCoeff phiComulCoeff A 2 =
      chainHom R A.toPD (part (biDeg A.toPD.circleOf w) (4, 2) (planarLeeCube A.toPD))ᵀ := by
  rw [chainHom_transpose]
  refine congrArg Matrix.vecMulLinear (Matrix.ext fun x y => ?_)
  simp only [Matrix.of_apply, part_apply, biDeg, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    hw.kDegree_eq, ← qDegree_eq_cube, cubeIncidence_phi_eq]
  by_cases hk : kDegree A y = kDegree A x + 2
  · rw [if_pos hk]
    by_cases h0 : planarLeeCube A.toPD (EnhancedState.equivSigma A.toPD x)
        (EnhancedState.equivSigma A.toPD y) = 0
    · simp [h0]
    · have h := (isLeeCube_planar A.toPD w hw.abs_le).degree_mem _ _ h0
      simp only [biDeg, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.fst_sub,
        Prod.snd_sub, hw.kDegree_eq, ← qDegree_eq_cube] at h
      rw [if_neg (by omega), if_pos ⟨by omega, hk⟩]
  · simp [hk]

/-- The entry by which a traceless matrix acts on an essential circle. -/
theorem circleEntry_eq (R : Type u) [CommRing R] {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (b a : Bool)
    (M : Matrix (Fin 2) (Fin 2) R) (hM : M 1 1 = -M 0 0) :
    circleEntry R ε b a M =
      if b = a then (labelSign a : R) * M 0 0 else (ε : R) * if a then M 0 1 else M 1 0 := by
  rcases hε with rfl | rfl <;> cases a <;> cases b <;>
    simp [circleEntry, labelIndex, labelSign, hM]

/-- **A traceless matrix acts by the weighted operators** `M₀₀ h + M₀₁ e + M₁₀ f`. -/
theorem evenOperator_eq (R : Type u) [CommRing R] (hw : IsAnnularWeight A w)
    (M : Matrix (Fin 2) (Fin 2) R) (hM : M 1 1 = -M 0 0) :
    evenOperator R A M = CurrentRelations.combination
      (chainHom R A.toPD (diagonal (annularDeg A.toPD.circleOf w))ᵀ)
      (chainHom R A.toPD (weightRaise A.toPD.circleOf w)ᵀ)
      (chainHom R A.toPD (weightLower A.toPD.circleOf w)ᵀ) M := by
  simp only [CurrentRelations.combination_apply, chainHom_transpose]
  show Matrix.vecMulLinear (evenMatrix R A M) = _
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Matrix.vecMulLinear_apply,
    ← Matrix.vecMul_smul, ← Matrix.vecMul_add]
  refine congrArg (Matrix.vecMul v) (Matrix.ext fun x y => ?_)
  have he : ∀ C b, (EnhancedState.equivSigma A.toPD y =
      setLabel (EnhancedState.equivSigma A.toPD x) C b) =
      (y = ⟨x.state, Function.update x.label C b⟩) := fun C b => propext
    (EmbeddingLike.apply_eq_iff_eq (EnhancedState.equivSigma A.toPD)
      (x := y) (y := ⟨x.state, Function.update x.label C b⟩))
  simp only [evenMatrix, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, weightRaise, weightLower, Matrix.diagonal_apply,
    EmbeddingLike.apply_eq_iff_eq, he]
  show _ = M 0 0 * (((if x = y then ∑ C : A.toPD.Circle x.state,
      |circleWeight (A.toPD.circleOf x.state) w C| * labelSign (x.label C) else 0 : ℤ)) : R) +
    M 0 1 * ((∑ C : A.toPD.Circle x.state,
      if x.label C = true ∧ y = ⟨x.state, Function.update x.label C false⟩ then
        circleWeight (A.toPD.circleOf x.state) w C else 0 : ℤ) : R) +
    M 1 0 * ((∑ C : A.toPD.Circle x.state,
      if x.label C = false ∧ y = ⟨x.state, Function.update x.label C true⟩ then
        circleWeight (A.toPD.circleOf x.state) w C else 0 : ℤ) : R)
  rw [Finset.ite_sum_zero, Int.cast_sum, Int.cast_sum, Int.cast_sum, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [hw x.state C]
  simp only [Fintype.sum_bool]
  by_cases hC : A.IsEssential x.state C
  · have hε : A.circleSign x.state C = 1 ∨ A.circleSign x.state C = -1 := neg_one_pow_eq_or ℤ _
    simp only [hC, true_and, if_true, circleEntry_eq R hε _ _ M hM]
    have habs : |A.circleSign x.state C| = 1 := by rcases hε with h | h <;> simp [h]
    have hself : (⟨x.state, Function.update x.label C (x.label C)⟩ : EnhancedState A.toPD) = x := by
      rw [Function.update_eq_self]
    cases hb : x.label C <;> rw [hb] at hself <;>
      simp [hself, habs, mul_ite, mul_comm, labelSign, eq_comm (a := x)]
    all_goals abel
  · simp [hC]

/-- **The current relations of an annular diagram**, over any commutative ring. -/
theorem annular_currentRelations (R : Type u) [CommRing R] (hw : IsAnnularWeight A w) :
    CurrentRelations (evenOperator R A !![0, 1; 0, 0]) (evenOperator R A !![0, 0; 1, 0])
      (evenOperator R A !![1, 0; 0, -1]) (annularDifferential R A)
      (kComponent R mulCoeff comulCoeff A (-2))
      (chainHom R A.toPD (part (biDeg A.toPD.circleOf w) (4, 0) (planarLeeCube A.toPD))ᵀ)
      (kComponent R phiMulCoeff phiComulCoeff A 2) := by
  have r := CurrentRelations.map (chainHom R A.toPD)
    (isLeeCube_planar A.toPD w hw.abs_le).currentRelations
  rw [evenOperator_eq R hw _ (by simp), evenOperator_eq R hw _ (by simp),
    evenOperator_eq R hw _ (by simp), annularDifferential, kComponent_mul_eq R hw,
    kComponent_mul_eq R hw, kComponent_phi_eq R hw]
  simpa [CurrentRelations.combination_apply] using r

/-- An even operator of a traceless matrix is the combination of those of `h`, `e`, `f`. -/
theorem evenOperator_eq_combination (R : Type u) [CommRing R] (A : AnnularPD)
    (M : Matrix (Fin 2) (Fin 2) R) (hM : M 1 1 = -M 0 0) :
    evenOperator R A M = CurrentRelations.combination (evenOperator R A !![1, 0; 0, -1])
      (evenOperator R A !![0, 1; 0, 0]) (evenOperator R A !![0, 0; 1, 0]) M := by
  rw [CurrentRelations.combination_apply]
  simp only [← LinearMap.map_smul, ← LinearMap.map_add]
  refine congrArg (evenOperator R A) (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp [hM]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The chain operators of `sl₂(∧)` are the pair operators of the current relations. -/
theorem currentOperator_eq_pairOperator (A : AnnularPD) :
    currentOperator A = CurrentRelations.pairOperator (evenOperator ℂ A !![0, 1; 0, 0])
      (evenOperator ℂ A !![0, 0; 1, 0]) (evenOperator ℂ A !![1, 0; 0, -1]) (lowerOperator A)
      (raiseOperator A) := by
  refine LinearMap.ext fun x => ?_
  rw [CurrentRelations.pairOperator_apply,
    ← evenOperator_eq_combination ℂ A _ (CurrentRelations.sl_diag x.1),
    CurrentRelations.combination_apply]
  simp only [currentOperator, LinearMap.coprod_apply, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.smulRight_apply]
  show evenOperator ℂ A x.1.1 + (x.2.1 0 1 • raiseOperator A + x.2.1 1 0 • lowerOperator A +
    x.2.1 0 0 • middleOperator A) = _
  simp only [middleOperator, CurrentRelations.vZero]
  abel

end KhovanovB
