/-
The fundamental chain of the cube in the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.SingularHomology.Prism
import Canon.Lemmas.Links2.Proofs.SingularHomology.StraightSimplex
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CubeChain
import Canon.Published3.Topology.KuhnChain

/-!
# The fundamental chain of the cube: the one of the proofs and the official one

The proofs build the fundamental chain of the cube by iterated prisms, as a chain of `ℝ^N`.  The
official chain is the signed sum of the simplices of the Kuhn triangulation, one for each order of
the coordinates.  The two agree.

## Main results

* `Published2.Links.SingularHomology.cubeChain_eq_sum`: the chain of the proofs as a signed sum.
* `Published2.Links.SingularHomology.intEquiv_cubeChain`: it is the official chain of the inclusion.
-/

noncomputable section

open CategoryTheory Opposite Simplicial Equiv Published3

namespace Published2.Links.SingularHomology

variable {N : ℕ}

/-- The order `σ` of the coordinates `1, …, N`, with the coordinate `0` inserted at the place `i`.
-/
def insertZero (p : Fin (N + 1) × Perm (Fin N)) : Perm (Fin (N + 1)) :=
  Perm.decomposeFin.symm (0, p.2) * p.1.cycleRange

/-- The coordinate `0` comes at the place `i`. -/
theorem insertZero_self (p : Fin (N + 1) × Perm (Fin N)) : insertZero p p.1 = 0 := by
  rw [insertZero, Perm.mul_apply, Fin.cycleRange_self, Perm.decomposeFin_symm_apply_zero]

/-- The other coordinates keep their order. -/
theorem insertZero_succAbove (p : Fin (N + 1) × Perm (Fin N)) (t : Fin N) :
    insertZero p (p.1.succAbove t) = (p.2 t).succ := by
  rw [insertZero, Perm.mul_apply, Fin.cycleRange_succAbove, Perm.decomposeFin_symm_apply_succ,
    swap_self, refl_apply]

/-- The sign changes with the place of the coordinate `0`. -/
theorem sign_insertZero (p : Fin (N + 1) × Perm (Fin N)) :
    Perm.sign (insertZero p) = (-1) ^ (p.1 : ℕ) * Perm.sign p.2 := by
  rw [insertZero, Perm.sign_mul, Fin.sign_cycleRange, Perm.decomposeFin.symm_sign, if_pos rfl,
    one_mul, mul_comm]

/-- Every order of `N + 1` coordinates arises in exactly one way. -/
theorem insertZero_bijective : Function.Bijective (insertZero (N := N)) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by
    simp [Fintype.card_perm, Nat.factorial_succ]⟩
  rintro ⟨i, σ⟩ ⟨j, τ⟩ h
  obtain rfl : i = j := (insertZero (i, σ)).injective <|
    (insertZero_self (i, σ)).trans ((insertZero_self (j, τ)).symm.trans (congrArg (· j) h.symm))
  refine Prod.ext rfl (Equiv.ext fun t => Fin.succ_injective _ ?_)
  rw [← insertZero_succAbove (i, σ), ← insertZero_succAbove (i, τ), h]

/-- The vertex `k` of the simplex of an order, at the coordinate that comes at the place `t`. -/
theorem kuhnVertex_apply (σ : Perm (Fin N)) (k : Fin (N + 1)) (t : Fin N) :
    kuhnVertex σ k (σ t) = if t.castSucc < k then 1 else 0 := by
  rw [kuhnVertex, symm_apply_apply]

/-- The vertices of the simplex of an order with the coordinate `0` inserted. -/
theorem kuhnVertex_insertZero (p : Fin (N + 1) × Perm (Fin N)) (k : Fin (N + 2)) :
    kuhnVertex (insertZero p) k = Fin.cons (if k ≤ p.1.castSucc then 0 else 1)
      (kuhnVertex p.2 (p.1.predAbove k)) := by
  refine funext fun l => ?_
  obtain ⟨t, rfl⟩ := (insertZero p).surjective l
  rw [kuhnVertex_apply]
  obtain rfl | ⟨t, rfl⟩ := Fin.eq_self_or_eq_succAbove p.1 t
  · rw [insertZero_self, Fin.cons_zero]
    simp only [← not_lt, ite_not]
  · rw [insertZero_succAbove, Fin.cons_succ, kuhnVertex_apply]
    refine if_congr ?_ rfl rfl
    simp only [Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_pred, Fin.coe_castPred]
      <;> omega

/-- A straight simplex sends the vertices of the standard simplex to its own. -/
theorem straightSimplex_simplexVertex {n : ℕ} (v : Fin (n + 1) → Fin N → ℝ) (j : Fin (n + 1)) :
    Canon.straightSimplex v (Canon.simplexVertex j) = v j := by
  rw [Canon.straightSimplex_apply]
  simp [Canon.simplexVertex, Pi.single_apply]

/-- The prism over a straight simplex of `ℝ^N`, with the new coordinate in front, is straight. -/
theorem consMap_comp_prismSimplex {n k : ℕ} (v : Fin (n + 1) → Fin N → ℝ)
    (w : Fin (k + 1) → Canon.ClosedSimplex n × ℝ) :
    (Canon.consMap N).comp (Canon.prismSimplex (Canon.straightSimplex v) w) =
      Canon.straightSimplex fun j => Fin.cons (w j).2 (Canon.straightSimplex v (w j).1) := by
  have h (t : Canon.ClosedSimplex k) (j : Fin (n + 1)) :
      Canon.affineSimplex (Prod.fst ∘ w) t j = ∑ i, t i * (w i).1 j := by
    rw [Canon.coe_affineSimplex, Finset.sum_apply]
    rfl
  refine ContinuousMap.ext fun t => funext fun l => ?_
  rw [Canon.straightSimplex_apply, Finset.sum_apply]
  cases l using Fin.cases with
  | zero => rfl
  | succ l =>
    change Canon.straightSimplex v (Canon.affineSimplex (Prod.fst ∘ w) t) l = _
    simp only [Canon.straightSimplex_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Fin.cons_succ, h, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

/-- **The fundamental chain of the cube** in the proofs is the signed sum of the simplices of the
orders of the coordinates. -/
theorem cubeChain_eq_sum (N : ℕ) : Canon.cubeChain N = ∑ σ : Perm (Fin N), (Perm.sign σ : ℤ) •
    (Canon.straightSimplex fun k i => (kuhnVertex σ k i : ℝ)).toChain := by
  induction N with
  | zero =>
    rw [Fintype.sum_unique, Subsingleton.elim default 1, Perm.sign_one, Units.val_one, one_smul]
    exact congrArg Canon.SingularSimplex.toChain
      (ContinuousMap.ext fun _ => Subsingleton.elim _ _)
  | succ N ih =>
    rw [Canon.cubeChain, ih, ← insertZero_bijective.sum_comp, Fintype.sum_prod_type_right]
    simp only [map_sum, map_zsmul, Canon.prismChain_toChain, Canon.FiniteGauge.prismSum,
      Canon.pushChain_toChain]
    refine Finset.sum_congr rfl fun σ _ => (Finset.sum_zsmul _ _ _).symm.trans
      (Finset.sum_congr rfl fun i _ => ?_)
    rw [sign_insertZero, smul_smul, mul_comm]
    refine congrArg₂ (· • ·) (by push_cast; rfl) (congrArg Canon.SingularSimplex.toChain ?_)
    rw [consMap_comp_prismSimplex]
    refine congrArg Canon.straightSimplex (funext fun k => ?_)
    have h : Canon.FiniteGauge.prismVertices (Canon.levelVertices 0 N) (Canon.levelVertices 1 N)
        i k = (Canon.simplexVertex (i.predAbove k), if k ≤ i.castSucc then 0 else 1) := by
      rw [prismVertices_eq, Published2.Prism.vertices]
      split_ifs <;> rfl
    rw [h, straightSimplex_simplexVertex, kuhnVertex_insertZero]
    refine funext fun l => ?_
    cases l using Fin.cases with
    | zero => simp
    | succ l => simp

/-- **The fundamental chains of the cube agree**: for every `N`, the chain of `ℝ^N` of the proofs is
the official chain of the inclusion of the cube `[0, 1]^N`, with integral coefficients. -/
theorem intEquiv_cubeChain (N : ℕ) : intEquiv (Fin N → ℝ) N (Canon.cubeChain N) =
    kuhnChain ℤ (⟨fun x i => x i, by fun_prop⟩ : C(Fin N → unitInterval, Fin N → ℝ)) := by
  rw [cubeChain_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_zsmul, intEquiv_toChain]
  have h : Canon.straightSimplex (fun k i => (kuhnVertex σ k i : ℝ)) =
      (⟨fun x i => x i, by fun_prop⟩ : C(Fin N → unitInterval, Fin N → ℝ)).comp (kuhnMap σ) := by
    refine ContinuousMap.ext fun t => funext fun i => ?_
    rw [Canon.straightSimplex_apply, Finset.sum_apply]
    rfl
  rw [h]
  exact (int_smul_eq_zsmul _ _ _).symm.trans (Finsupp.smul_single_one _ _)

end Published2.Links.SingularHomology
