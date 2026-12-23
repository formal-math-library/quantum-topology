import Canon.FoamCategories.Webster.Decategorification
import Canon.Lemmas.FloerLinks.Webster.ClassEuler
import Canon.Lemmas.KLR.TensorProductBlocks
import Mathlib.Algebra.Homology.SingleHomology

/-!
# Cohomology of the objects of `𝒱^λ`, and the empty sequence

The graded pieces of the cohomology of an object of `𝒱^λ` have finite dimension; in each
cohomological degree almost all internal degrees vanish, and in each internal degree almost all
cohomological ones. Over the empty sequence of red strands only the block without black strands
is not zero, and there the ground field has Euler characteristic `1` in degree `0`.

## Main results

* `FloerLinks.Webster.finite_cohomology`
* `FloerLinks.Webster.finite_setOf_internalDegree`,
  `FloerLinks.Webster.finite_setOf_cohomologicalDegree`
* `FloerLinks.Webster.eulerCoeff_unitObject`
-/

universe u v

open CategoryTheory Limits

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} (ls : Fin l → I → ℕ) {ν : Multiset I}

/-- The pieces of a module cut by the idempotent of a violated triple vanish. -/
theorem subsingleton_piece_of_isViolated {s : StendhalTriple ls ν} (hs : s.IsViolated) (j : ℤ)
    (M : Mod C Q D ls ν) : Subsingleton ((piece C Q D ls s j).obj M) := by
  have h : ∀ x : (piece C Q D ls s j).obj M, ofVector x.1 = 0 := fun x => by
    rw [← x.2.2, TensorProductAlgebra.idem_eq_zero_of_isViolated Q ls hs]
    exact zero_smul (TensorProductAlgebra Q ls ν) _
  exact ⟨fun x y => Subtype.ext ((h x).trans (h y).symm)⟩

/-- The cohomology of an object in one bidegree has finite dimension. -/
theorem finite_cohomology (s : StendhalTriple ls ν) (i j : ℤ)
    (X : ScaledDerivedCategory C Q D ls ν) :
    Module.Finite k ((cohomology C Q D ls s i j).obj X) := by
  obtain ⟨K, rfl⟩ := (Localization.Construction.objEquiv (scaledQuasiIso C Q D ls ν)).surjective X
  let S := (((piece C Q D ls s j).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj).sc i
  have : Module.Finite k S.X₂ := finite_pieceSubspace s j (K.obj.X i)
  have : IsNoetherian k S.X₂ := inferInstance
  have : Module.Finite k S.moduleCatLeftHomologyData.H := by
    exact Module.Finite.quotient k _
  exact Module.Finite.equiv S.moduleCatHomologyIso.symm.toLinearEquiv

/-- The cohomology vanishes in a bidegree in which the term of a representing complex has no
vectors. -/
theorem subsingleton_cohomology_of_piece (s : StendhalTriple ls ν) (i j : ℤ)
    (K : Cplx C Q D ls ν) (h : Subsingleton ((piece C Q D ls s j).obj (K.obj.X i))) :
    Subsingleton ((cohomology C Q D ls s i j).obj ((scaledQuasiIso C Q D ls ν).Q.obj K)) :=
  ModuleCat.isZero_iff_subsingleton.1
    ((HomologicalComplex.exactAt_iff_isZero_homology _ i).1
      (ShortComplex.exact_of_isZero_X₂ ((((piece C Q D ls s j).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K.obj).sc i) (ModuleCat.isZero_iff_subsingleton.2 h)))

/-- In one cohomological degree almost all internal degrees of the cohomology vanish. -/
theorem finite_setOf_internalDegree (s : StendhalTriple ls ν) (i : ℤ)
    (X : ScaledDerivedCategory C Q D ls ν) :
    {j | ¬Subsingleton ((cohomology C Q D ls s i j).obj X)}.Finite := by
  obtain ⟨K, rfl⟩ := (Localization.Construction.objEquiv (scaledQuasiIso C Q D ls ν)).surjective X
  obtain ⟨S, hS⟩ := @GradedModuleCatB.exists_degree_bound k _ _ _ _ _ _ (K.obj.X i).obj
    (K.obj.X i).property
  refine S.finite_toSet.subset fun j hj => by_contra fun hjS => hj ?_
  refine subsingleton_cohomology_of_piece C Q D ls s i j K (subsingleton_piece_of_deg s _ _ ?_)
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_
  rw [← hS x]
  refine Finset.sum_eq_zero fun n hn =>
    GradedModule.component_of_mem_ne (K.obj.X i).obj.isInternal hx ?_
  rintro rfl
  exact hjS hn

/-- In one internal degree almost all cohomological degrees vanish. -/
theorem finite_setOf_cohomologicalDegree [NeZero D] (s : StendhalTriple ls ν) (j : ℤ)
    (X : ScaledDerivedCategory C Q D ls ν) :
    {i | ¬Subsingleton ((cohomology C Q D ls s i j).obj X)}.Finite := by
  obtain ⟨K, rfl⟩ := (Localization.Construction.objEquiv (scaledQuasiIso C Q D ls ν)).surjective X
  exact (finite_deg_ne_bot K j).subset fun i hi hb => hi
    (subsingleton_cohomology_of_piece C Q D ls s i j K (subsingleton_piece_of_deg s j _ hb))

section EmptyRow

/-- Over the empty sequence of red strands the blocks with black strands have no cohomology. -/
theorem subsingleton_cohomology_of_ne_zero (ls : Fin 0 → I → ℕ) (hν : ν ≠ 0)
    (s : StendhalTriple ls ν) (i j : ℤ) (X : ScaledDerivedCategory C Q D ls ν) :
    Subsingleton ((cohomology C Q D ls s i j).obj X) := by
  obtain ⟨K, rfl⟩ := (Localization.Construction.objEquiv (scaledQuasiIso C Q D ls ν)).surjective X
  exact subsingleton_cohomology_of_piece C Q D ls s i j K
    (subsingleton_piece_of_isViolated C Q D ls
      ⟨⟨0, Multiset.card_pos.2 hν⟩, fun m => m.elim0⟩ j _)

/-- Without black strands every idempotent of a triple is `1`. -/
theorem idem_eq_one (s : StendhalTriple ls (0 : Multiset I)) :
    TensorProductAlgebra.idem Q ls s = 1 := by
  have := StendhalTriple.subsingleton_zero (lam := ls)
  rw [← TensorProductAlgebra.sum_idem Q ls, Fintype.sum_subsingleton _ s]

/-- The degree `j` of the ground field, as a module over the block without black strands, has
dimension `1` for `j = 0` and `0` otherwise. -/
theorem finrank_piece_regular (s : StendhalTriple ls (0 : Multiset I)) (j : ℤ) :
    Module.finrank k ((piece C Q D ls s j).obj
      ⟨GradedModuleCatB.regular (grading C Q D ls 0), isFiniteDimensional_regular C Q D ls 0⟩) =
      if j = 0 then 1 else 0 := by
  split_ifs with hj
  · subst hj
    let one : pieceSubspace C Q D ls s 0
        ⟨GradedModuleCatB.regular (grading C Q D ls 0), isFiniteDimensional_regular C Q D ls 0⟩ :=
      ⟨(1 : TensorProductAlgebra Q ls (0 : Multiset I)),
        TensorProductAlgebra.one_mem_grading Q ls (form C D) (symmetrizer C D),
        (mul_one _).trans (idem_eq_one Q ls s)⟩
    refine finrank_eq_one one (fun h => ?_) fun x => ?_
    · have := (TensorProductAlgebra.algebraMap_zero_bijective Q ls).1.nontrivial
      exact one_ne_zero (α := TensorProductAlgebra Q ls (0 : Multiset I)) (congrArg Subtype.val h)
    · obtain ⟨r, hr⟩ := (TensorProductAlgebra.algebraMap_zero_bijective Q ls).2
        (x.1 : TensorProductAlgebra Q ls (0 : Multiset I))
      exact ⟨r, Subtype.ext ((mul_one _).trans hr)⟩
  · have := subsingleton_piece_of_deg s j
      ⟨GradedModuleCatB.regular (grading C Q D ls 0), isFiniteDimensional_regular C Q D ls 0⟩
      ((AddSubgroup.eq_bot_iff_forall _).2 fun x hx =>
        TensorProductAlgebra.eq_zero_of_mem_grading_zero _ _ Q ls hj hx)
    exact Module.finrank_zero_of_subsingleton

/-- **The ground field has Euler characteristic `1` in internal degree `0`** and `0` in the
others. -/
theorem eulerCoeff_unitObject (ls : Fin 0 → I → ℕ) (s : StendhalTriple ls (0 : Multiset I))
    (j : ℤ) :
    eulerCoeff C Q D ls s (unitObject C Q D ls 0) j = if j = 0 then 1 else 0 := by
  let M : Mod C Q D ls (0 : Multiset I) :=
    ⟨GradedModuleCatB.regular (grading C Q D ls 0), isFiniteDimensional_regular C Q D ls 0⟩
  let e : ∀ i, (cohomology C Q D ls s i j).obj (unitObject C Q D ls 0) ≅
      ((HomologicalComplex.single (ModuleCat.{max u v} k) (ComplexShape.up ℤ) 0).obj
        ((piece C Q D ls s j).obj M)).homology i := fun i =>
    (HomologicalComplex.homologyFunctor _ _ i).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex (piece C Q D ls s j)
        (ComplexShape.up ℤ) 0).app M)
  rw [eulerCoeff, finsum_eq_single _ (0 : ℤ) fun i hi => by
    have := ModuleCat.isZero_iff_subsingleton.1 ((HomologicalComplex.isZero_single_obj_homology
      (ComplexShape.up ℤ) (0 : ℤ) ((piece C Q D ls s j).obj M) i hi).of_iso (e i))
    rw [Module.finrank_zero_of_subsingleton]
    simp]
  rw [((e 0) ≪≫ HomologicalComplex.singleObjHomologySelfIso
    (ComplexShape.up ℤ) (0 : ℤ) _).toLinearEquiv.finrank_eq, finrank_piece_regular C Q D ls s j]
  split_ifs <;> simp

end EmptyRow

end FloerLinks.Webster
