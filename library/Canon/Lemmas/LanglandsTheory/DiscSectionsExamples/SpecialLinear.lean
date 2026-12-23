import Canon.Lemmas.LanglandsTheory.DiscSectionsExamples.Frame
import Canon.Lemmas.LanglandsStatement.UnpuncturedDisc
import Canon.RingTheory.HopfAlgebra.SpecialLinearGroup
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Adjoint sections for `SL₂` on a disc

The adjoint representation of `SL₂` moves the tangent vector `1 + ε e₁₂`: the diagonal point
`diag (2, 1/2)` multiplies it by four.  So on the trivial `SL₂`-torsor on a disc some tangent vector
is the value of no constant section: the adjoint twist is visible.

## Main results

* `LanglandsTheory.SpecialLinearTwist.upperForm_rid_coact`: the value four.
* `LanglandsTheory.DiscSections.exists_forall_val_ne_one_tmul`.
-/

noncomputable section

universe u

open TensorProduct WithConv HopfAlgebra
open HopfAlgebra.SpecialLinearFunctions (entry lift lift_entry algHom_ext)
open scoped DualNumber

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.SpecialLinearTwist

/-- The functions of `SL₂` over `ℚ`. -/
abbrev functions : Type := SpecialLinearFunctions ℚ 2

/-- The point `1 + ε e₁₂` with values in the dual numbers. -/
def tangentPoint : functions →ₐ[ℚ] ℚ[ε] :=
  lift !![1, DualNumber.eps; 0, 1] (by simp [Matrix.det_fin_two])

/-- The diagonal point with entries `a` and `b`, of product one. -/
def diagonalPoint {R : Type} [CommRing R] [Algebra ℚ R] (a b : R) (h : a * b = 1) :
    functions →ₐ[ℚ] R :=
  lift !![a, 0; 0, b] (by simp [Matrix.det_fin_two, h])

theorem fst_tangentPoint (x : functions) :
    TrivSqZeroExt.fst (tangentPoint x) = Coalgebra.counit (R := ℚ) x := by
  have h : (TrivSqZeroExt.fstHom ℚ ℚ ℚ).comp tangentPoint = Bialgebra.counitAlgHom ℚ functions :=
    algHom_ext fun i j => by
      change TrivSqZeroExt.fst (tangentPoint _) = SpecialLinearFunctions.counitAlg ℚ 2 _
      rw [SpecialLinearFunctions.counitAlg_entry, tangentPoint, lift_entry]
      fin_cases i <;> fin_cases j <;> simp
  exact AlgHom.congr_fun h x

/-- The tangent vector `e₁₂`. -/
def upperVector : PointDerivation ℚ functions :=
  PointDerivation.mk (TrivSqZeroExt.sndHom ℚ ℚ ∘ₗ tangentPoint.toLinearMap) fun a b => by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, TrivSqZeroExt.sndHom_apply,
      TrivSqZeroExt.snd_mul, fst_tangentPoint, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]

theorem toForm_upperVector (x : functions) :
    PointDerivation.toForm ℚ functions upperVector x = TrivSqZeroExt.snd (tangentPoint x) :=
  rfl

/-- The upper entry of `e₁₂` is one. -/
theorem toForm_upperVector_entry :
    PointDerivation.toForm ℚ functions upperVector (entry ℚ 2 0 1) = 1 := by
  rw [toForm_upperVector, tangentPoint, lift_entry]
  simp

/-- Convolution of points is multiplication of matrices. -/
theorem convMul_entry {R : Type} [CommRing R] [Algebra ℚ R]
    (a b : WithConv (functions →ₐ[ℚ] R)) (i j : Fin 2) :
    (a * b).ofConv (entry ℚ 2 i j) =
      ∑ l, a.ofConv (entry ℚ 2 i l) * b.ofConv (entry ℚ 2 l j) := by
  have hc : Coalgebra.comul (R := ℚ) (entry ℚ 2 i j) =
      ∑ l, entry ℚ 2 i l ⊗ₜ[ℚ] entry ℚ 2 l j :=
    SpecialLinearFunctions.comulAlg_entry ℚ 2 i j
  rw [AlgHom.convMul_apply, hc]
  simp

/-- The diagonal point `diag (2, 1/2)` over `ℚ`. -/
def groupPoint : functions →ₐ[ℚ] ℚ :=
  diagonalPoint 2 (1 / 2) (by norm_num)

/-- Evaluation at the tangent point and at the diagonal point. -/
def pairPoint : functions ⊗[ℚ] functions →ₐ[ℚ] ℚ[ε] :=
  Algebra.TensorProduct.lift tangentPoint ((Algebra.ofId ℚ ℚ[ε]).comp groupPoint)
    fun _ _ => Commute.all _ _

theorem pairPoint_conjugationAlgHom :
    pairPoint (conjugationAlgHom ℚ functions (entry ℚ 2 0 1)) = TrivSqZeroExt.inr 4 := by
  let g := toConv ((Algebra.ofId ℚ ℚ[ε]).comp groupPoint)
  let g' : WithConv (functions →ₐ[ℚ] ℚ[ε]) := toConv ((Algebra.ofId ℚ ℚ[ε]).comp
    (diagonalPoint (1 / 2) 2 (by norm_num)))
  have hg : g * g' = 1 := by
    refine ofConv_injective (algHom_ext fun i j => ?_)
    rw [convMul_entry]
    change _ = algebraMap ℚ ℚ[ε] (SpecialLinearFunctions.counitAlg ℚ 2 (entry ℚ 2 i j))
    rw [SpecialLinearFunctions.counitAlg_entry]
    simp only [g, g', Fin.sum_univ_two, AlgHom.comp_apply, Algebra.ofId_apply, groupPoint,
      diagonalPoint, lift_entry, ← map_mul, ← map_add]
    congr 1
    fin_cases i <;> fin_cases j <;> norm_num
  have hr : pairPoint.comp Algebra.TensorProduct.includeRight = g.ofConv :=
    AlgHom.ext fun x => by simp [pairPoint, g]
  have hl : pairPoint.comp Algebra.TensorProduct.includeLeft = tangentPoint :=
    AlgHom.ext fun x => by simp [pairPoint]
  have h := congrArg Units.val (comp_conjugationAlgHom pairPoint)
  rw [hr, hl, Units.val_mul, Units.val_mul, Points.val_ofAlgHom, Points.val_ofAlgHom,
    Points.val_ofAlgHom] at h
  have hinv : ((Points.ofAlgHom ℚ functions g.ofConv)⁻¹).val = g' :=
    Units.inv_eq_of_mul_eq_one_right (by rw [Points.val_ofAlgHom]; exact hg)
  rw [hinv] at h
  have e := congrArg (fun x => x.ofConv (entry ℚ 2 0 1)) h
  refine e.trans ?_
  simp only [convMul_entry, Fin.sum_univ_two]
  simp only [g, g', tangentPoint, groupPoint, diagonalPoint, lift_entry, AlgHom.comp_apply,
    Algebra.ofId_apply]
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
  norm_num

/-- **The point `diag (2, 1/2)` multiplies `e₁₂` by four.** -/
theorem upperForm_rid_coact :
    PointDerivation.toForm ℚ functions
      (TensorProduct.rid ℚ (PointDerivation ℚ functions)
        (groupPoint.toLinearMap.lTensor (PointDerivation ℚ functions)
          ((adjointComodule ℚ functions).coact upperVector))) (entry ℚ 2 0 1) = 4 := by
  have h1 : ∀ z : PointDerivation ℚ functions ⊗[ℚ] functions,
      PointDerivation.toForm ℚ functions (TensorProduct.rid ℚ (PointDerivation ℚ functions)
          (groupPoint.toLinearMap.lTensor (PointDerivation ℚ functions) z)) (entry ℚ 2 0 1) =
        groupPoint (evalTensor ℚ functions functions z (entry ℚ 2 0 1)) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul η a => simp [mul_comm]
  change PointDerivation.toForm ℚ functions (TensorProduct.rid ℚ (PointDerivation ℚ functions)
    (groupPoint.toLinearMap.lTensor (PointDerivation ℚ functions)
      (adjointCoact ℚ functions upperVector))) _ = _
  rw [h1, evalTensor_adjointCoact, conjugatedForm_apply]
  have h2 : ∀ w : functions ⊗[ℚ] functions,
      groupPoint (TensorProduct.lid ℚ functions
          ((PointDerivation.toForm ℚ functions upperVector).rTensor functions w)) =
        TrivSqZeroExt.snd (pairPoint w) := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, TrivSqZeroExt.snd_add, hx, hy]
    | tmul x y =>
      simp [pairPoint, toForm_upperVector, TrivSqZeroExt.algebraMap_eq_inl]
  rw [h2, pairPoint_conjugationAlgHom, TrivSqZeroExt.snd_inr]

end LanglandsTheory.SpecialLinearTwist

namespace LanglandsTheory.DiscSections

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LanglandsStatement

/-- An affine group over a field is flat. -/
theorem flat_hopfGroup (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] :
    Flat (hopfGroup k H).hom :=
  (HasRingHomProperty.Spec_iff (P := @Flat)).2
    (RingHom.flat_algebraMap_iff.2 (inferInstanceAs (Module.Flat k H)))

/-- A group of finite type over a field is of finite presentation. -/
theorem locallyOfFinitePresentation_hopfGroup (k H : Type u) [Field k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] :
    LocallyOfFinitePresentation (hopfGroup k H).hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
    (RingHom.finitePresentation_algebraMap.2
      (Algebra.FinitePresentation.of_finiteType.1 inferInstance))

/-- **On the trivial `SL₂`-torsor on a disc with functions other than zero some tangent vector is
the value of no constant section**; in particular not of the section of that vector. -/
theorem exists_forall_val_ne_one_tmul {X : Over (Spec (CommRingCat.of ℚ))} [IsProper X.hom]
    (D : PuncturedDiscData X) [Nontrivial (PuncturedDiscData.functionsFunctor.obj D)]
    [Flat (hopfGroup ℚ (SpecialLinearFunctions ℚ 2)).hom]
    [LocallyOfFinitePresentation (hopfGroup ℚ (SpecialLinearFunctions ℚ 2)).hom] :
    ∃ v : adjointComodule ℚ (SpecialLinearFunctions ℚ 2),
      (∀ s : DiscSections D (trivialTorsor (SpecialLinearFunctions ℚ 2) D),
        s.val ≠ 1 ⊗ₜ[ℚ] v) ∧
      (frameSection (P := trivialTorsor (SpecialLinearFunctions ℚ 2) D) (snd _ _)
        act_snd_trivialTorsor v).val ≠ 1 ⊗ₜ[ℚ] v := by
  have key : ∀ s : DiscSections D (trivialTorsor (SpecialLinearFunctions ℚ 2) D),
      s.val ≠ 1 ⊗ₜ[ℚ]
        (SpecialLinearTwist.upperVector : adjointComodule ℚ (SpecialLinearFunctions ℚ 2)) :=
    fun s hs => by
      have h := rid_coact_eq_of_constant s SpecialLinearTwist.upperVector hs
        (toConv SpecialLinearTwist.groupPoint)
      have h' := congrArg (fun η : PointDerivation ℚ (SpecialLinearFunctions ℚ 2) =>
        PointDerivation.toForm ℚ _ η (entry ℚ 2 0 1)) h
      exact absurd ((SpecialLinearTwist.upperForm_rid_coact.symm.trans h').trans
        SpecialLinearTwist.toForm_upperVector_entry) (by norm_num)
  exact ⟨_, key, key _⟩

/-- The disc around the rational point of a point is such a disc. -/
theorem exists_forall_val_ne_one_tmul_disc :
    ∃ (_ : Flat (hopfGroup ℚ (SpecialLinearFunctions ℚ 2)).hom)
      (_ : LocallyOfFinitePresentation (hopfGroup ℚ (SpecialLinearFunctions ℚ 2)).hom)
      (v : adjointComodule ℚ (SpecialLinearFunctions ℚ 2)),
      ∀ s : DiscSections UnpuncturedDisc.disc
          (trivialTorsor (SpecialLinearFunctions ℚ 2) UnpuncturedDisc.disc),
        s.val ≠ 1 ⊗ₜ[ℚ] v :=
  have := UnpuncturedDisc.nontrivial_disc
  have h₁ := flat_hopfGroup ℚ (SpecialLinearFunctions ℚ 2)
  have h₂ := locallyOfFinitePresentation_hopfGroup ℚ (SpecialLinearFunctions ℚ 2)
  let ⟨v, hv, _⟩ := exists_forall_val_ne_one_tmul UnpuncturedDisc.disc
  ⟨h₁, h₂, v, hv⟩

end LanglandsTheory.DiscSections
