/-
The diagonal of two commuting Hamiltonian actions of one group on one algebra.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Evaluation

/-!
# The diagonal of two commuting actions

Two commuting Hamiltonian actions of a smooth group on one Poisson algebra, each fixing the
comoment map of the other, give a Hamiltonian action whose points act by the composite of the
two, with the sum of the comoment maps.

## Main results

* `GarsideBaxter.MooreTachikawa.exists_diagonal`: the diagonal action.
-/

noncomputable section

open TensorProduct HopfAlgebra RightComodule WithConv ComplexAlgebraicGroup

namespace GarsideBaxter.MooreTachikawa

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}
  {G : ComplexAlgebraicGroup}

/-- The coaction of the diagonal of two actions. -/
def diagonalCoact (a b : HamiltonianAction P G) : A →ₐ[ℂ] A ⊗[ℂ] G.functions :=
  ((Algebra.TensorProduct.map (AlgHom.id ℂ A) (Algebra.TensorProduct.lmul' ℂ)).comp
    (Algebra.TensorProduct.assoc ℂ ℂ ℂ A G.functions G.functions).toAlgHom).comp
      ((Algebra.TensorProduct.map a.coactAlgHom (AlgHom.id ℂ G.functions)).comp b.coactAlgHom)

/-- The coaction of the diagonal, from that of the second action. -/
theorem diagonalCoact_apply (a b : HamiltonianAction P G) (x : A) :
    diagonalCoact a b x = Algebra.TensorProduct.map (AlgHom.id ℂ A) (Algebra.TensorProduct.lmul' ℂ)
      (Algebra.TensorProduct.assoc ℂ ℂ ℂ A G.functions G.functions
        (Algebra.TensorProduct.map a.coactAlgHom (AlgHom.id ℂ G.functions)
          (b.coaction.coact x))) :=
  rfl

/-- The value of the diagonal coaction at a point. -/
theorem evalPoint_diagonalCoact (a b : HamiltonianAction P G) (g : G.Point) (x : A) :
    evalPoint A g (diagonalCoact a b x) = a.act g (b.act g x) := by
  rw [← b.evalPoint_coact g x, diagonalCoact_apply]
  induction b.coaction.coact x using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u f =>
    rw [Algebra.TensorProduct.map_tmul, evalPoint_tmul, map_smul, ← a.evalPoint_coact g u,
      AlgHom.id_apply, show a.coactAlgHom u = a.coaction.coact u from rfl]
    induction a.coaction.coact u using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [add_tmul, map_add, smul_add, hp, hq]
    | tmul p h =>
      simp only [Algebra.TensorProduct.assoc_tmul, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, Algebra.TensorProduct.lmul'_apply_tmul, evalPoint_tmul, map_mul,
        smul_smul, mul_comm (g f)]

/-- A point derivation on the diagonal coaction is the sum of the two infinitesimal actions. -/
theorem infinitesimal_diagonalCoact (a b : HamiltonianAction P G) {ξ : G.functions →ₗ[ℂ] ℂ}
    (hξ : IsPointDerivation ξ) (x : A) :
    TensorProduct.rid ℂ A (ξ.lTensor A (diagonalCoact a b x)) =
      a.coaction.infinitesimal ξ x + b.coaction.infinitesimal ξ x := by
  conv_rhs => arg 1; arg 2; rw [← b.coaction.rid_lTensor_counit_coact x]
  rw [infinitesimal_apply b.coaction, diagonalCoact_apply]
  induction b.coaction.coact x using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]; abel
  | tmul u f =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, LinearMap.lTensor_tmul,
      TensorProduct.rid_tmul, map_smul]
    conv_rhs => arg 2; arg 2; rw [← a.coaction.rid_lTensor_counit_coact u]
    rw [infinitesimal_apply a.coaction, show a.coactAlgHom u = a.coaction.coact u from rfl]
    induction a.coaction.coact u using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [add_tmul, map_add, smul_add, hp, hq]; abel
    | tmul p h =>
      simp only [Algebra.TensorProduct.assoc_tmul, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, Algebra.TensorProduct.lmul'_apply_tmul, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul, hξ h f, smul_smul, add_smul]
      rw [add_comm, mul_comm (ξ h), mul_comm (ξ f)]

/-- Two commuting actions that fix one another's comoment maps give the diagonal action. -/
theorem exists_diagonal [Algebra.Smooth ℂ G.functions] (a b : HamiltonianAction P G)
    (hcomm : ∀ g h x, a.act g (b.act h x) = b.act h (a.act g x))
    (hab : ∀ g ξ, a.act g (b.comoment ξ) = b.comoment ξ)
    (hba : ∀ g ξ, b.act g (a.comoment ξ) = a.comoment ξ) :
    ∃ d : HamiltonianAction P G, (∀ g, d.act g = (a.act g).comp (b.act g)) ∧
      ∀ ξ, d.comoment ξ = a.comoment ξ + b.comoment ξ := by
  let ρ := diagonalCoact a b
  have hassoc : ∀ x, TensorProduct.assoc ℂ A G.functions G.functions
      (ρ.toLinearMap.rTensor G.functions (ρ x)) =
        (Coalgebra.comul (R := ℂ) (A := G.functions)).lTensor A (ρ x) := fun x ↦ by
    refine (TensorProduct.assoc ℂ A G.functions G.functions).symm.injective ?_
    rw [LinearEquiv.symm_apply_apply]
    refine evalPoint_ext (A := A ⊗[ℂ] G.functions) fun h ↦ evalPoint_ext fun g ↦ ?_
    have hl : ∀ u : A ⊗[ℂ] G.functions, evalPoint (A ⊗[ℂ] G.functions) h
        (ρ.toLinearMap.rTensor G.functions u) = ρ (evalPoint A h u) := fun u ↦ by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul u f => simp
    have hr : ∀ u : A ⊗[ℂ] G.functions, evalPoint A g (evalPoint (A ⊗[ℂ] G.functions) h
        ((TensorProduct.assoc ℂ A G.functions G.functions).symm
          ((Coalgebra.comul (R := ℂ) (A := G.functions)).lTensor A u))) =
            evalPoint A (toConv g * toConv h).ofConv u := fun u ↦ by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul u f =>
        rw [LinearMap.lTensor_tmul, evalPoint_tmul, AlgHom.convMul_apply]
        induction Coalgebra.comul (R := ℂ) f using TensorProduct.induction_on with
        | zero => simp
        | add p q hp hq => simp only [tmul_add, map_add, add_smul, hp, hq]
        | tmul p q => simp [smul_smul, mul_comm]
    rw [hl, hr, evalPoint_diagonalCoact, evalPoint_diagonalCoact, evalPoint_diagonalCoact,
      ← hcomm h g, a.act_act, b.act_act]
  have hcounit : ∀ x, TensorProduct.rid ℂ A
      ((Coalgebra.counit (R := ℂ) (A := G.functions)).lTensor A (ρ x)) = x := fun x ↦ by
    refine (evalPoint_apply (unitPoint (G := G)) (ρ x)).symm.trans ?_
    rw [evalPoint_diagonalCoact, b.act_unitPoint, a.act_unitPoint]
  let T := RightComodule.ofAlgHom ρ (LinearMap.ext hassoc) (LinearMap.ext hcounit)
  have hT : ∀ g x, T.formAction g.toLinearMap x = a.act g (b.act g x) := fun g x ↦
    (evalPoint_apply g (ρ x)).symm.trans (evalPoint_diagonalCoact a b g x)
  have hcross : ∀ {c c' : HamiltonianAction P G},
      (∀ g ξ, c.act g (c'.comoment ξ) = c'.comoment ξ) → ∀ ξ η,
        P.bracket (c.comoment ξ) (c'.comoment η) = 0 := fun {c c'} hc ξ η ↦ by
    rw [c.bracket_comoment_eq_infinitesimal, infinitesimal_of_mem_invariants c.coaction
      (HamiltonianAction.isPointDerivation_toForm ξ) (c.mem_invariants fun g ↦ hc g η)]
  refine ⟨⟨T, map_one ρ, map_mul ρ, fun g x y ↦ ?_, a.comoment + b.comoment, fun ξ η ↦ ?_,
    fun g ξ ↦ ?_, fun ξ x ↦ ?_⟩, fun g ↦ AlgHom.ext fun x ↦ ?_, fun ξ ↦ rfl⟩
  · simp only [hT, b.act_bracket_apply, a.act_bracket_apply]
  · simp only [LinearMap.add_apply, map_add, a.comoment_lie, b.comoment_lie, hcross hab,
      hcross hba, add_zero, zero_add]
  · rw [hT]
    simp only [LinearMap.add_apply, map_add, b.act_comoment_adjoint, a.act_comoment_adjoint,
      hab, hba]
  · rw [LinearMap.add_apply, map_add, LinearMap.add_apply, a.bracket_comoment_eq_infinitesimal,
      b.bracket_comoment_eq_infinitesimal]
    exact (infinitesimal_diagonalCoact a b (HamiltonianAction.isPointDerivation_toForm ξ) x).symm
  · rw [HamiltonianAction.act_apply, hT, AlgHom.comp_apply]

end GarsideBaxter.MooreTachikawa
