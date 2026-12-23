/-
The trinion of SL₃ as a Hamiltonian algebra.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Power
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SlThreeLie
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearAdjoint
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.AdjugateTangent
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.PantsPoints
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Stability
import Canon.Lemmas.InvariantTheory.Comodule.Infinitesimal

/-!
# The trinion of `SL₃`

The functions on the trinion with the bracket of `E₆` are a Hamiltonian algebra of `SL₃³`: each
copy acts on its leg and its comoment map is `ξ ↦ tr (μ ξ)` for the moment `μ` of that leg.

## Main definitions

* `GarsideBaxter.MooreTachikawa.SlThree.pants`: the trinion.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.pants_comoment`,
  `GarsideBaxter.MooreTachikawa.SlThree.pants_act_coord`: the comoment maps and the actions.
* `GarsideBaxter.MooreTachikawa.SlThree.pants_symm`: it is symmetric in its legs.
-/

noncomputable section

open MvPolynomial Function Matrix TensorProduct Coalgebra HopfAlgebra ComplexAlgebraicGroup
open SlThree (mat)
open HamiltonianAlgebra (isomorphic_iff)

namespace GarsideBaxter.MooreTachikawa.SlThree

/-- The comoment of a leg on the polynomials. -/
def varComoment (r : Fin 3) :
    PointDerivation ℂ (SpecialLinearFunctions ℂ 3) →ₗ[ℂ] VarPolynomial where
  toFun ξ := ∑ i, ∑ j, SpecialLinearFunctions.tangentMatrix ξ j i • X (.moment r i j)
  map_add' ξ η := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c ξ := by simp [Finset.smul_sum, smul_smul]

/-- The comoment of a leg at a tangent vector. -/
theorem varComoment_apply (r : Fin 3) (ξ : PointDerivation ℂ (SpecialLinearFunctions ℂ 3)) :
    varComoment r ξ = ∑ i, ∑ j, SpecialLinearFunctions.tangentMatrix ξ j i • X (.moment r i j) :=
  rfl

/-- The trace of a traceless matrix kills the identity. -/
theorem sum_tangentMatrix_ite (ξ : PointDerivation ℂ (SpecialLinearFunctions ℂ 3))
    (p : VarPolynomial) :
    ∑ i, ∑ j, SpecialLinearFunctions.tangentMatrix ξ j i •
      (if i = j then (3⁻¹ : ℂ) • p else 0) = 0 := by
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.sum_smul]
  exact (congrArg (· • _) (SpecialLinearFunctions.trace_tangentMatrix ξ)).trans (zero_smul _ _)

/-- The comoment generates the infinitesimal action on a coordinate. -/
theorem bracket_varComoment_X (r : Fin 3) (ξ : PointDerivation ℂ (SpecialLinearFunctions ℂ 3))
    (x : Var) : varPoisson.bracket (varComoment r ξ) (X x) =
      (varComodule r).formAction (PointDerivation.toForm ℂ _ ξ) (X x) := by
  have hφ : ∀ a b, PointDerivation.toForm ℂ _ ξ (SpecialLinearFunctions.generic ℂ 3 a b) =
      SpecialLinearFunctions.tangentMatrix ξ a b := fun a b ↦ rfl
  have hc : ∀ a b, counit (R := ℂ) (SpecialLinearFunctions.generic ℂ 3 a b) =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) a b := SpecialLinearFunctions.counitAlg_entry ℂ 3
  have hadj : ((SpecialLinearFunctions.generic ℂ 3).map
      (Algebra.TensorProduct.includeRight (R := ℂ) (A := VarPolynomial))).adjugate =
        (SpecialLinearFunctions.generic ℂ 3).adjugate.map Algebra.TensorProduct.includeRight :=
    ((Algebra.TensorProduct.includeRight (R := ℂ) (A := VarPolynomial)
      (B := SpecialLinearFunctions ℂ 3)).toRingHom.map_adjugate _).symm
  rw [RightComodule.formAction_apply,
    show (varComodule r).coact (X x) = legCoact r (X x) from rfl, legCoact, aeval_X]
  simp only [varComoment_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    varPoisson_X]
  rcases x with ⟨l, u, v⟩ | u | u
  · rcases eq_or_ne r l with rfl | hl
    · simp [bracketTable, legVar, momentMatrix, hadj, Matrix.mul_apply, Finset.sum_mul,
        PointDerivation.toForm_mul, counit_adjugate_generic,
        toForm_adjugate_generic, hφ, hc,
        one_apply, add_smul, ite_smul, Finset.sum_add_distrib,
        sub_eq_add_neg]
    · simp [bracketTable, legVar, hl, hl.symm, PointDerivation.toForm_one]
  · simp only [bracketTable, smul_sub, Finset.sum_sub_distrib, sum_tangentMatrix_ite]
    simp [legVar, hadj, toForm_adjugate_generic, smul_ite]
  · simp only [bracketTable, smul_sub, Finset.sum_sub_distrib, sum_tangentMatrix_ite]
    simp [legVar, hφ, smul_ite]

/-- The comoment generates the infinitesimal action. -/
theorem bracket_varComoment (r : Fin 3) (ξ : PointDerivation ℂ (SpecialLinearFunctions ℂ 3))
    (p : VarPolynomial) : varPoisson.bracket (varComoment r ξ) p =
      (varComodule r).formAction (PointDerivation.toForm ℂ _ ξ) p := by
  have hξ : RightComodule.IsPointDerivation (PointDerivation.toForm ℂ _ ξ) :=
    PointDerivation.toForm_mul ξ
  refine LinearMap.eq_of_leibniz_of_generators MvPolynomial.adjoin_range_X (varPoisson.leibniz _)
    (fun a c ↦ (isAlgebraCoaction_varComodule r).infinitesimal_mul hξ a c) ?_ p
  rintro _ ⟨x, rfl⟩
  exact bracket_varComoment_X r ξ x

/-- The comoment of a leg respects brackets. -/
theorem varComoment_lie (r : Fin 3) (ξ η : PointDerivation ℂ (SpecialLinearFunctions ℂ 3)) :
    varComoment r ⁅ξ, η⁆ = varPoisson.bracket (varComoment r ξ) (varComoment r η) := by
  have h : ∀ i j, varPoisson.bracket (varComoment r ξ) (X (.moment r i j)) =
      ∑ k, SpecialLinearFunctions.tangentMatrix ξ k j • X (.moment r i k) -
        ∑ k, SpecialLinearFunctions.tangentMatrix ξ i k • X (.moment r k j) := fun i j ↦ by
    simp only [varComoment_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      varPoisson_X]
    simp [bracketTable, smul_sub, Finset.sum_sub_distrib]
  rw [varComoment_apply r η]
  simp only [map_sum, map_smul, h]
  simp only [varComoment_apply, SpecialLinearFunctions.tangentMatrix_lie,
    Fin.sum_univ_three, Matrix.sub_apply, Matrix.mul_apply]
  module

/-- The points of a leg move its comoment by the adjoint action. -/
theorem legAct_varComoment (r : Fin 3) (g : SpecialLinearFunctions ℂ 3 →ₐ[ℂ] ℂ)
    (ξ : PointDerivation ℂ (SpecialLinearFunctions ℂ 3)) :
    legAct r (pointMatrix g) (varComoment r ξ) = varComoment r (PointDerivation.adjoint g ξ) := by
  have hadj : ((pointMatrix g).1.map (algebraMap ℂ VarPolynomial)).adjugate =
      (pointMatrix g).1.adjugate.map (algebraMap ℂ VarPolynomial) :=
    ((algebraMap ℂ VarPolynomial).map_adjugate _).symm
  simp only [varComoment_apply, map_sum, map_smul, legAct_X, legVar, if_true]
  rw [hadj]
  simp only [SpecialLinearFunctions.tangentMatrix_adjoint_point, Matrix.mul_apply,
    Fin.sum_univ_three, Matrix.map_apply, momentMatrix, of_apply, MvPolynomial.smul_eq_C_mul,
    map_add, map_mul, MvPolynomial.algebraMap_eq]
  simp only [show g.mapMatrix (SpecialLinearFunctions.generic ℂ 3) = (pointMatrix g).1 from rfl]
  ring

/-- The points of a leg fix the comoments of the other legs. -/
theorem legAct_varComoment_of_ne {r l : Fin 3} (hrl : r ≠ l) (h : SpecialLinearGroup (Fin 3) ℂ)
    (ξ : PointDerivation ℂ (SpecialLinearFunctions ℂ 3)) :
    legAct r h (varComoment l ξ) = varComoment l ξ := by
  simp [varComoment_apply, legAct_X, legVar, hrl.symm]

/-- The ideal of the trinion is stable under the coactions. -/
theorem isStable_pantsIdeal (r : Fin 3) :
    (varComodule r).IsStable (pantsIdeal.restrictScalars ℂ) :=
  haveI := SpecialLinearFunctions.smooth (k := ℂ) (n := 3)
  RightComodule.isStable_of_forall_point fun g p hp ↦ by
    rw [reynolds_varComodule]
    exact legAct_mem_pantsIdeal r _ hp

/-- The comodule of the functions on the trinion on the leg `r`. -/
def pantsComodule (r : Fin 3) : RightComodule ℂ (SpecialLinearFunctions ℂ 3) PantsFunctions :=
  (isAlgebraCoaction_varComodule r).quotient pantsIdeal (isStable_pantsIdeal r)

/-- The comodule of a leg is a comodule algebra. -/
theorem isAlgebraCoaction_pantsComodule (r : Fin 3) : (pantsComodule r).IsAlgebraCoaction :=
  (isAlgebraCoaction_varComodule r).isAlgebraCoaction_quotient _ _

/-- The forms act through the polynomials. -/
theorem pantsComodule_formAction_mk (r : Fin 3) (φ : SpecialLinearFunctions ℂ 3 →ₗ[ℂ] ℂ)
    (p : VarPolynomial) :
    (pantsComodule r).formAction φ (Ideal.Quotient.mk pantsIdeal p) =
      Ideal.Quotient.mk pantsIdeal ((varComodule r).formAction φ p) :=
  (((isAlgebraCoaction_varComodule r).isEquivariant_mk pantsIdeal
    (isStable_pantsIdeal r)).reynolds_apply φ p).symm

/-- The points act through the polynomials. -/
theorem pantsComodule_point_mk (r : Fin 3) (g : SpecialLinearFunctions ℂ 3 →ₐ[ℂ] ℂ)
    (p : VarPolynomial) :
    (pantsComodule r).formAction g.toLinearMap (Ideal.Quotient.mk pantsIdeal p) =
      Ideal.Quotient.mk pantsIdeal (legAct r (pointMatrix g) p) :=
  (pantsComodule_formAction_mk r _ p).trans (congrArg _ (reynolds_varComodule r g p))

/-- The Hamiltonian action of one leg. -/
def pantsAction (r : Fin 3) : HamiltonianAction pantsPoisson (specialLinear 3) where
  coaction := pantsComodule r
  coact_one := (isAlgebraCoaction_pantsComodule r).coact_one
  coact_mul := (isAlgebraCoaction_pantsComodule r).coact_mul
  act_bracket g a b := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    simp only [pantsPoisson_mk]
    erw [pantsComodule_point_mk, pantsComodule_point_mk, pantsComodule_point_mk]
    rw [pantsPoisson_mk, legAct_bracket]
  comoment := (Ideal.Quotient.mkₐ ℂ pantsIdeal).toLinearMap ∘ₗ varComoment r
  comoment_lie ξ η :=
    (congrArg (Ideal.Quotient.mk pantsIdeal) (varComoment_lie r ξ η)).trans
      (pantsPoisson_mk _ _).symm
  comoment_adjoint g ξ :=
    (pantsComodule_point_mk r g _).trans (congrArg _ (legAct_varComoment r g ξ))
  bracket_comoment ξ a := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact (pantsPoisson_mk _ p).trans ((congrArg _ (bracket_varComoment r ξ p)).trans
      (pantsComodule_formAction_mk r _ p).symm)

/-- The points of a leg act by their matrices. -/
theorem pantsAction_act_mk (r : Fin 3) (g : (specialLinear 3).Point) (p : VarPolynomial) :
    (pantsAction r).act g (Ideal.Quotient.mk pantsIdeal p) =
      Ideal.Quotient.mk pantsIdeal (legAct r (pointMatrix g) p) :=
  ((pantsAction r).act_apply g _).trans (pantsComodule_point_mk r g p)

/-- **The trinion of `SL₃`.** -/
def pants : HamiltonianAlgebra fun _ : Fin 3 ↦ specialLinear 3 where
  carrier := PantsFunctions
  poisson := pantsPoisson
  action := pantsAction
  act_comm r l hrl g h x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [pantsAction_act_mk, legAct_comm hrl]
  act_comoment r l hrl g ξ :=
    (pantsAction_act_mk r g _).trans (congrArg _ (legAct_varComoment_of_ne hrl _ ξ))

/-- The comoment maps of the trinion. -/
theorem pants_comoment (r : Fin 3) (ξ : SlThree.Lie) :
    (pants.action r).comoment ξ = ∑ i, ∑ j, mat ξ j i • coord (.moment r i j) := by
  refine ((congrArg (Ideal.Quotient.mkₐ ℂ pantsIdeal) (varComoment_apply r ξ)).trans
    ?_ : Ideal.Quotient.mkₐ ℂ pantsIdeal (varComoment r ξ) = _)
  simp only [map_sum, map_smul]
  rfl

/-- A point of a leg at a coordinate. -/
theorem pants_act_coord (r : Fin 3) (g : (specialLinear 3).Point) (x : Var) :
    (pants.action r).act g (coord x) =
      legVar r ((pointMatrix g).1.map (algebraMap ℂ PantsFunctions)) coord x :=
  (pantsAction_act_mk r g (X x)).trans (algHom_legAct_X (Ideal.Quotient.mkₐ ℂ pantsIdeal) r _ x)

/-- The functions on the trinion are of finite type. -/
theorem finiteType_pants : Algebra.FiniteType ℂ pants.carrier :=
  finiteType_pantsFunctions

/-- The functions on the trinion are reduced. -/
theorem isReduced_pants : IsReduced pants.carrier :=
  isReduced_pantsFunctions

/-- A move of relabelled values. -/
theorem legVar_comp_legPerm {T : Type*} [CommRing T] (σ : Equiv.Perm (Fin 3)) (r : Fin 3)
    (M : Matrix (Fin 3) (Fin 3) T) (f : Var → T) (x : Var) :
    legVar r M (f ∘ legPerm σ) x = legVar (σ r) M f (legPerm σ x) := by
  rcases x with ⟨l, i, j⟩ | u | u
  · simp [legVar, legPerm, momentMatrix, Matrix.mul_apply]
  all_goals simp [legVar, legPerm, Function.update_comp_equiv]

/-- The relabelling of the legs of the functions on the trinion. -/
def pantsPerm (σ : Equiv.Perm (Fin 3)) : PantsFunctions →ₐ[ℂ] PantsFunctions :=
  Ideal.Quotient.liftₐ pantsIdeal ((Ideal.Quotient.mkₐ ℂ pantsIdeal).comp (rename (legPerm σ)))
    fun _ hp ↦ Ideal.Quotient.eq_zero_iff_mem.2 (rename_legPerm_mem σ hp)

/-- The relabelling at the class of a polynomial. -/
theorem pantsPerm_mk (σ : Equiv.Perm (Fin 3)) (p : VarPolynomial) :
    pantsPerm σ (Ideal.Quotient.mk pantsIdeal p) =
      Ideal.Quotient.mk pantsIdeal (rename (legPerm σ) p) :=
  rfl

/-- The relabelling by a composite. -/
theorem pantsPerm_pantsPerm_symm (σ : Equiv.Perm (Fin 3)) (a : PantsFunctions) :
    pantsPerm σ (pantsPerm σ.symm a) = a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [pantsPerm_mk, pantsPerm_mk, rename_rename, show legPerm σ ∘ legPerm σ.symm = id from
    funext fun x ↦ by rcases x with ⟨l, i, j⟩ | u | u <;> simp [legPerm, Function.comp_def],
    rename_id_apply]

/-- Relabelling the legs carries a comoment to that of the relabelled leg. -/
theorem rename_varComoment (σ : Equiv.Perm (Fin 3)) (r : Fin 3)
    (ξ : PointDerivation ℂ (SpecialLinearFunctions ℂ 3)) :
    rename (legPerm σ) (varComoment r ξ) = varComoment (σ r) ξ := by
  simp [varComoment_apply, legPerm]

/-- **The trinion is symmetric in its legs.** -/
theorem pants_symm (σ : Equiv.Perm (Fin 3)) : pants.Isomorphic (pants.reindex σ) := by
  let e : PantsFunctions ≃ₐ[ℂ] PantsFunctions :=
    AlgEquiv.ofAlgHom (pantsPerm σ) (pantsPerm σ.symm)
      (AlgHom.ext (pantsPerm_pantsPerm_symm σ))
      (AlgHom.ext fun a ↦ pantsPerm_pantsPerm_symm σ.symm a)
  refine isomorphic_iff.2 ⟨e, fun a b ↦ ?_, fun r g a ↦ ?_, fun r ξ ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ((congrArg (pantsPerm σ) (pantsPoisson_mk p q)).trans
      (congrArg (Ideal.Quotient.mk pantsIdeal) (rename_legPerm_bracket σ p q))).trans
        (pantsPoisson_mk _ _).symm
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ((congrArg (pantsPerm σ) (pantsAction_act_mk r g p)).trans
      (congrArg (Ideal.Quotient.mk pantsIdeal) ?_)).trans
      (pantsAction_act_mk (σ r) g (rename (legPerm σ) p)).symm
    refine DFunLike.congr_fun (f := (rename (legPerm σ)).comp (legAct r (pointMatrix g)))
      (g := (legAct (σ r) (pointMatrix g)).comp (rename (legPerm σ)))
      (MvPolynomial.algHom_ext fun x ↦ ?_) p
    rw [AlgHom.comp_apply, AlgHom.comp_apply, algHom_legAct_X, rename_X, legAct_X,
      show ⇑(rename (legPerm σ)) ∘ (X : Var → VarPolynomial) = X ∘ legPerm σ from
        funext fun y ↦ rename_X _ y, legVar_comp_legPerm]
  · exact congrArg (Ideal.Quotient.mk pantsIdeal) (rename_varComoment σ r ξ)

end GarsideBaxter.MooreTachikawa.SlThree
