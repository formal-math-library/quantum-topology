/-
Derived tensor products on the projective modules of a block.
-/
import Canon.Lemmas.FloerLinks.Webster.TensorCorner
import Canon.Lemmas.FoamCategories.Webster.FundamentalCupValue
import Canon.Lemmas.Homology.ZeroDifferential
import Canon.Lemmas.ShortProofs.Webster.ProjectiveValue

/-!
# Derived tensor products on projective modules

The derived tensor product with a bimodule `P` takes the projective module of a triple `t`, placed
in homological degree `p`, to an object whose cohomology lies in degree `p` alone and has there,
in `e(s)` and internal degree `j`, the dimension of `e(t) P_j e(s)`: Webster's `K(P_κ) = e(κ) P`.

## Main results

* `KhovanovStudies.WebsterDerived.finrank_cohomology_derivedTensor_projObj`
* `KhovanovStudies.WebsterDerived.isZero_cohomology_derivedTensor_projObj`
-/

universe u v

open CategoryTheory Limits

noncomputable section

namespace KhovanovStudies.WebsterDerived

open KLR KLR.CupCap QuantumGroup FoamCat.Webster
open FloerLinks.Webster (HasUpperResolutions IsProjectiveCplx projObj bimoduleCorner)

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ} {ν ν' : Multiset I}
  {P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ}
  [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)]
  {K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}

/-- The zero module is a zero object. -/
theorem isZero_fdZero :
    IsZero (GradedModuleCatB.fdZero k _ : Mod C Q D ls ν) :=
  (IsZero.iff_id_eq_zero _).2
    (ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext_apply fun _ => rfl))

variable (C Q D) in
/-- The projective module of a triple in homological degree `p`. -/
abbrev projComplex (t : StendhalTriple ls ν) (p : ℤ) : CochainComplex (Mod C Q D ls ν) ℤ :=
  CochainComplex.zeroDiff fun n : ℤ =>
    if n = p then projObj C Q D t else GradedModuleCatB.fdZero k _

/-- The projective module of a triple in one degree is a complex of projectives. -/
theorem isProjectiveCplx_projComplex (t : StendhalTriple ls ν) (p : ℤ)
    (hL : scaledComplexes C Q D ls ν (projComplex C Q D t p)) :
    IsProjectiveCplx (⟨projComplex C Q D t p, hL⟩ : Cplx C Q D ls ν) := fun n => by
  show Projective (if n = p then projObj C Q D t else GradedModuleCatB.fdZero k _)
  split_ifs
  · exact (FloerLinks.Webster.projective_iff _).2
      (TensorProductAlgebra.projModule (form C D) (symmetrizer C D) Q ls t).property.2
  · exact isZero_fdZero.projective

/-- **The value on a projective module.** In degree `p` the cohomology of `K(P_t)` has in `e(s)`
the dimensions of `e(t) P e(s)`. -/
theorem finrank_cohomology_derivedTensor_projObj (h : HasUpperResolutions C Q D ls ν)
    (hK : IsDerivedTensor P K) (t : StendhalTriple ls ν) (s : StendhalTriple ls' ν') (p j : ℤ)
    (hL : scaledComplexes C Q D ls ν (projComplex C Q D t p)) :
    Module.finrank k ((cohomology C Q D ls' s p j).obj (K.obj
      ((scaledQuasiIso C Q D ls ν).Q.obj ⟨projComplex C Q D t p, hL⟩))) =
      Module.finrank k (bimoduleCorner P t s j) := by
  obtain ⟨e⟩ := ShortProofs.Webster.nonempty_iso_of_isDerivedTensor h P hK
    (isProjectiveCplx_projComplex t p hL)
  rw [((cohomology C Q D ls' s p j).mapIso e).toLinearEquiv.finrank_eq,
    ← FloerLinks.Webster.finrank_piece_tensorWith_projObj P t s j]
  refine LinearEquiv.finrank_eq (Iso.toLinearEquiv ?_)
  refine (ShortComplex.HomologyData.ofZeros
    ((((piece C Q D ls' s j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D P)).obj
        ⟨projComplex C Q D t p, hL⟩).obj).sc p) ?_ ?_).left.homologyIso ≪≫
    (piece C Q D ls' s j).mapIso ((tensorWith P).mapIso (eqToIso (if_pos rfl)))
  all_goals
    show (piece C Q D ls' s j).map ((tensorWith P).map 0) = 0
    rw [Functor.map_zero, Functor.map_zero]

/-- Outside degree `p` the cohomology of `K(P_t)` is zero. -/
theorem isZero_cohomology_derivedTensor_projObj (h : HasUpperResolutions C Q D ls ν)
    (hK : IsDerivedTensor P K) (t : StendhalTriple ls ν) (s : StendhalTriple ls' ν') {n p : ℤ}
    (hn : n ≠ p) (j : ℤ) (hL : scaledComplexes C Q D ls ν (projComplex C Q D t p)) :
    IsZero ((cohomology C Q D ls' s n j).obj (K.obj
      ((scaledQuasiIso C Q D ls ν).Q.obj ⟨projComplex C Q D t p, hL⟩))) := by
  obtain ⟨e⟩ := ShortProofs.Webster.nonempty_iso_of_isDerivedTensor h P hK
    (isProjectiveCplx_projComplex t p hL)
  refine IsZero.of_iso ?_ ((cohomology C Q D ls' s n j).mapIso e)
  rw [isZero_cohomology_iff_of_d_eq_zero C D Q _ (fun a b => (tensorWith P).map_zero _ _)]
  refine (piece C Q D ls' s j).map_isZero ((tensorWith P).map_isZero ?_)
  show IsZero (if n = p then projObj C Q D t else GradedModuleCatB.fdZero k _)
  rw [if_neg hn]
  exact isZero_fdZero

end KhovanovStudies.WebsterDerived

end
