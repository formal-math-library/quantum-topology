/-
Representatives of the simple real representations of a cyclic group of order four.
-/
import Canon.Lemmas.Checks.TensorCat.NonsplitConformed
import Canon.Lemmas.TensorCat.FDRepDim

/-!
# Simple objects of a pre-modular category over the real numbers

The real representations of the group of fourth roots of unity, with the trivial twist, are a
pre-modular category with all that the state sum of Crane, Kauffman and Yetter asks for, except that
the simple objects need not have the scalars as endomorphisms.

* `exists_representatives_rootsOfUnity`: simple objects, one from each class, with non-zero
  dimensions and bases of the coupling spaces.
* `finrank_end_rootPlane_ne_one`: the plane on which the roots act by multiplication has more
  endomorphisms than the scalars.
-/

open CategoryTheory MonoidalCategory TensorCat Module Checks.NonsplitConformed

namespace FurtherProofs.CraneYetter

/-- For the real representations of the group of fourth roots of unity with the trivial twist there
are simple objects, one from each class and the unit object in its own, with non-zero dimensions
whose squares do not add up to zero, and bases of the coupling spaces. -/
theorem exists_representatives_rootsOfUnity :
    ∃ (S : SimpleClass (FDRep ℝ (rootsOfUnity 4 ℂ)) → FDRep ℝ (rootsOfUnity 4 ℂ))
      (_ : ∀ a b c, Basis (Fin (finrank ℝ (S a ⊗ S b ⟶ S c))) ℝ (S a ⊗ S b ⟶ S c)),
      (∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a) ∧
        (∃ a, S a = 𝟙_ (FDRep ℝ (rootsOfUnity 4 ℂ))) ∧
        (∀ a, ribbonScalarDim ℝ (Iso.refl (𝟭 (FDRep ℝ (rootsOfUnity 4 ℂ)))) (S a) ≠ 0) ∧
        (∑ᶠ a, ribbonScalarDim ℝ (Iso.refl (𝟭 (FDRep ℝ (rootsOfUnity 4 ℂ)))) (S a) ^ 2) ≠ 0 := by
  classical
  have hF := isFusion_fdRep
  have h1 := IsFusion.simple_unit ℝ (FDRep ℝ (rootsOfUnity 4 ℂ))
  let u : SimpleClass (FDRep ℝ (rootsOfUnity 4 ℂ)) := SimpleClass.mk (𝟙_ _)
  let S : SimpleClass (FDRep ℝ (rootsOfUnity 4 ℂ)) → FDRep ℝ (rootsOfUnity 4 ℂ) :=
    fun a => if a = u then 𝟙_ _ else a.out
  have hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a := by
    intro a
    by_cases ha : a = u
    · subst ha
      rw [show S u = 𝟙_ _ from if_pos rfl]
      exact ⟨h1, rfl⟩
    · rw [show S a = a.out from if_neg ha]
      exact ⟨inferInstance, Quotient.out_eq a⟩
  have hd : ∀ a, ribbonScalarDim ℝ (Iso.refl (𝟭 (FDRep ℝ (rootsOfUnity 4 ℂ)))) (S a) ≠ 0 := by
    intro a
    obtain ⟨hs, -⟩ := hS a
    rw [fdRep_ribbonScalarDim_refl]
    exact Nat.cast_ne_zero.2 (fdRep_finrank_pos _ fun h => Simple.not_isZero _ h).ne'
  have := SimpleClass.finite_of_isFiniteAbelian ℝ (FDRep ℝ (rootsOfUnity 4 ℂ))
  have := Fintype.ofFinite (SimpleClass (FDRep ℝ (rootsOfUnity 4 ℂ)))
  have hfin := hF.finite_hom
  refine ⟨S, fun a b c => finBasis ℝ _, hS, ⟨u, if_pos rfl⟩, hd, ?_⟩
  rw [finsum_eq_sum_of_fintype]
  exact (Finset.sum_pos (fun a _ => sq_pos_of_ne_zero (hd a)) ⟨u, Finset.mem_univ _⟩).ne'

/-- The plane on which the fourth roots of unity act by multiplication has endomorphisms that are
not real multiples of the identity. -/
theorem finrank_end_rootPlane_ne_one : finrank ℝ (rootPlane ⟶ rootPlane) ≠ 1 := fun h =>
  not_isSimpleObject_rootPlane ((bijective_algebraMap_end_iff_finrank (k := ℝ) rootPlane).2 h)

end FurtherProofs.CraneYetter
