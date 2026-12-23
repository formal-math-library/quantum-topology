import Canon.FoamCategories.Webster.DerivedCategory
import Canon.Lemmas.Homology.ZeroDifferential
import Canon.Lemmas.KLR.TensorProductModuleExamples

/-!
# The condition `C↑` seen in the derived category of a block

Every object of a block of `𝒱^λ` has zero cohomology in the bidegrees `(i, j)` with `N ≤ i` or
`D i + j ≤ M`, for suitable `M` and `N`, and some object has cohomology in all the bidegrees
`(i, -D i)` with `i ≤ 0`.

## Main results

* `KhovanovStudies.WebsterCatCUp.exists_cohomology_bound`
* `KhovanovStudies.WebsterCatCUp.exists_cohomology_unbounded`
-/

universe u v

open CategoryTheory Limits

namespace KhovanovStudies.WebsterCatCUp

open KLR KLR.CupCap QuantumGroup GradedModuleCatB FoamCat.Webster

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}

/-- The piece of a module in a degree in which it is zero is zero. -/
theorem isZero_piece (s : StendhalTriple ls ν) {j : ℤ} {M : Mod C Q D ls ν}
    (h : M.obj.deg j = ⊥) : IsZero ((piece C Q D ls s j).obj M) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  have hz : ∀ x : pieceSubspace C Q D ls s j M, x = 0 := fun x =>
    Subtype.ext ((AddSubgroup.eq_bot_iff_forall _).1 h _ x.2.1)
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- Every object has zero cohomology outside a region of the shape of `C↑`. -/
theorem exists_cohomology_bound (X : ScaledDerivedCategory C Q D ls ν) :
    ∃ M N : ℤ, ∀ (s : StendhalTriple ls ν) (i j : ℤ), N ≤ i ∨ D * i + j ≤ M →
      IsZero ((cohomology C Q D ls s i j).obj X) := by
  obtain ⟨K, rfl⟩ := (Localization.Construction.objEquiv (scaledQuasiIso C Q D ls ν)).surjective X
  obtain ⟨M, N, hK⟩ := K.property
  exact ⟨M, N, fun s i j h => (HomologicalComplex.exactAt_iff_isZero_homology _ i).1
    (ShortComplex.exact_of_isZero_X₂ _ (isZero_piece C Q D s (hK i j h)))⟩

/-- Some object has cohomology in every bidegree `(i, -D i)` with `i ≤ 0`: the ground field
repeated there. -/
theorem exists_cohomology_unbounded (s : StendhalTriple ls (0 : Multiset I)) :
    ∃ X : ScaledDerivedCategory C Q D ls (0 : Multiset I), ∀ i ≤ (0 : ℤ),
      ¬ IsZero ((cohomology C Q D ls s i (-(D * i))).obj X) := by
  let T : CochainComplex (Mod C Q D ls (0 : Multiset I)) ℤ :=
    CochainComplex.zeroDiff fun i : ℤ =>
      if i ≤ 0 then fdShift (TensorProductAlgebra.regularZero (form C D) (symmetrizer C D) Q ls)
        (-(D * i)) else fdZero k _
  have hT : scaledComplexes C Q D ls 0 T := by
    refine ⟨-1, 1, fun i j h => ?_⟩
    show (if i ≤ 0 then fdShift _ (-(D * i : ℤ)) else fdZero k _).obj.deg j = ⊥
    by_cases hi : i ≤ 0
    · rw [if_pos hi, fdShift_obj_deg_eq_bot_iff]
      refine TensorProductAlgebra.regularZero_deg_of_ne (form C D) (symmetrizer C D) Q ls ?_
      omega
    · rw [if_neg hi]
      rfl
  refine ⟨(scaledQuasiIso C Q D ls 0).Q.obj ⟨T, hT⟩, fun i hi hz => ?_⟩
  have h2 := (CochainComplex.exactAt_map_zeroDiff_iff (piece C Q D ls s (-(D * i))) _ i).1
    ((HomologicalComplex.exactAt_iff_isZero_homology _ i).2 hz)
  rw [if_pos hi, ModuleCat.isZero_iff_subsingleton] at h2
  refine TensorProductAlgebra.regularZero_deg_zero_ne_bot (form C D) (symmetrizer C D) Q ls
    ((AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_)
  have hs : TensorProductAlgebra.idem Q ls s = 1 := by
    have := StendhalTriple.subsingleton_zero (lam := ls)
    rw [← TensorProductAlgebra.sum_idem Q ls, Fintype.sum_subsingleton _ s]
  have hx' : x ∈ (fdShift (TensorProductAlgebra.regularZero (form C D) (symmetrizer C D) Q ls)
      (-(D * i : ℤ))).obj.deg (-(D * i : ℤ)) := by
    change x ∈ (TensorProductAlgebra.regularZero (form C D) (symmetrizer C D) Q ls).obj.deg
      (-(D * i : ℤ) - -(D * i : ℤ))
    rwa [sub_self]
  have hmem : x ∈ pieceSubspace C Q D ls s (-(D * i : ℤ))
      (fdShift (TensorProductAlgebra.regularZero (form C D) (symmetrizer C D) Q ls)
        (-(D * i : ℤ))) := ⟨hx', by rw [hs]; exact one_smul _ x⟩
  exact congrArg Subtype.val (h2.elim ⟨x, hmem⟩ 0)

end KhovanovStudies.WebsterCatCUp
