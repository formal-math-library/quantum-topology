/-
The blocks that carry the category of a sequence of weights.
-/
import Canon.Lemmas.FoamCategories.Webster.ZeroObjects
import Canon.Lemmas.KLR.TensorProductBlocks

/-!
# The blocks that carry `𝒱^λ`

A block whose algebra is zero has only zero objects, so `𝒱^λ` is the product over any set of
blocks outside which the algebras vanish: when this set is finite, the product over all blocks is
a finite one. For `sl₂` and one red strand of weight one these are the blocks with at most one
black strand, the two weights of the two-dimensional representation.

## Main results

* `KhovanovStudies.WebsterBlocks.isZero_of_subsingleton_algebra`: objects over a zero algebra.
* `KhovanovStudies.WebsterBlocks.isEquivalence_restrict`: `𝒱^λ` is carried by the non-zero blocks.
* `KhovanovStudies.WebsterBlocks.setOf_nontrivial_fundamental`: the non-zero blocks for `sl₂`.
* `KhovanovStudies.WebsterBlocks.isEquivalence_restrict_fundamental`: `𝒱^ω` as a product of two
  blocks.
-/

universe u v

open CategoryTheory Limits

noncomputable section

namespace KhovanovStudies.WebsterBlocks

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} (ls : Fin l → I → ℕ)

/-- Over a zero algebra every object of the derived category is zero. -/
theorem isZero_of_subsingleton_algebra {ν : Multiset I}
    [Subsingleton (TensorProductAlgebra Q ls ν)] (X : ScaledDerivedCategory C Q D ls ν) :
    IsZero X := by
  obtain ⟨K, rfl⟩ := (Localization.Construction.objEquiv (scaledQuasiIso C Q D ls ν)).surjective X
  exact isZero_of_subsingleton C Q D ls ν K fun n =>
    Module.subsingleton (TensorProductAlgebra Q ls ν) _

/-- The functor that keeps the blocks in a set. -/
def restrict (s : Set (Multiset I)) :
    Cat C Q D ls ⥤ ∀ ν : s, ScaledDerivedCategory C Q D ls (ν : Multiset I) :=
  Functor.pi' fun ν => Pi.eval (fun ν => ScaledDerivedCategory C Q D ls ν) (ν : Multiset I)

variable {C Q D ls} {s : Set (Multiset I)}

/-- The restriction to the blocks outside which the algebras vanish is faithful. -/
theorem faithful_restrict (hs : ∀ ν ∉ s, Subsingleton (TensorProductAlgebra Q ls ν)) :
    (restrict C Q D ls s).Faithful where
  map_injective {X Y f g} h := funext fun ν => by
    by_cases hν : ν ∈ s
    · exact congrFun h ⟨ν, hν⟩
    · have := hs ν hν
      exact (isZero_of_subsingleton_algebra C Q D ls (X ν)).eq_of_src _ _

/-- The restriction to the blocks outside which the algebras vanish is full. -/
theorem full_restrict (hs : ∀ ν ∉ s, Subsingleton (TensorProductAlgebra Q ls ν)) :
    (restrict C Q D ls s).Full where
  map_surjective {X Y} f := by
    classical
    refine ⟨fun ν => if hν : ν ∈ s then f ⟨ν, hν⟩ else
      (haveI := hs ν hν; (isZero_of_subsingleton_algebra C Q D ls (X ν)).to_ (Y ν)), ?_⟩
    exact funext fun ν => dif_pos ν.2

/-- Every family over the set extends to all blocks. -/
theorem essSurj_restrict : (restrict C Q D ls s).EssSurj where
  mem_essImage Y := by
    classical
    refine ⟨fun ν => if hν : ν ∈ s then Y ⟨ν, hν⟩ else
      (scaledQuasiIso C Q D ls ν).Q.obj (zeroCplx C Q D ls ν),
      ⟨Pi.isoMk fun ν => eqToIso ?_⟩⟩
    exact dif_pos ν.2

/-- **`𝒱^λ` is carried by the non-zero blocks**: if the algebras vanish outside a set of blocks,
keeping the blocks in the set is an equivalence. -/
theorem isEquivalence_restrict (hs : ∀ ν ∉ s, Subsingleton (TensorProductAlgebra Q ls ν)) :
    (restrict C Q D ls s).IsEquivalence :=
  have := faithful_restrict (C := C) (D := D) hs
  have := full_restrict (C := C) (D := D) hs
  have := essSurj_restrict (C := C) (Q := Q) (D := D) (ls := ls) (s := s)
  Functor.IsEquivalence.mk

section Fundamental

variable [Subsingleton I] (i : I) (lam : Fin 1 → I → ℕ)

/-- **For `sl₂` and one red strand of weight one the non-zero blocks are two**: no black strand,
and one. -/
theorem setOf_nontrivial_fundamental (hlam : lam 0 i = 1) :
    {ν : Multiset I | Nontrivial (TensorProductAlgebra Q lam ν)} = {0, {i}} := by
  ext ν
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h => ?_, ?_⟩
  · rcases Nat.lt_or_ge (Multiset.card ν) 2 with h2 | h2
    · rcases Nat.lt_or_ge (Multiset.card ν) 1 with h1 | h1
      · exact .inl (Multiset.card_eq_zero.1 (by omega))
      · obtain ⟨j, rfl⟩ := Multiset.card_eq_one.1 (show Multiset.card ν = 1 by omega)
        exact .inr (by rw [Subsingleton.elim j i])
    · have := TensorProductAlgebra.subsingleton_of_two_le Q lam
        (fun j => by rw [Subsingleton.elim j i, hlam]) h2
      exact absurd h (not_nontrivial _)
  · rintro (rfl | rfl)
    · exact (TensorProductAlgebra.algebraMap_zero_bijective Q lam).1.nontrivial
    · refine Module.nontrivial_of_finrank_pos (R := k) ?_
      rw [TensorProductAlgebra.finrank_oneStrand, hlam]
      exact one_pos

variable (D) in
/-- **`𝒱^ω` for `sl₂` is the product of its two blocks.** -/
theorem isEquivalence_restrict_fundamental (hlam : lam 0 i = 1) :
    (restrict C Q D lam {0, {i}}).IsEquivalence := by
  refine isEquivalence_restrict fun ν hν => ?_
  rw [← setOf_nontrivial_fundamental (Q := Q) i lam hlam] at hν
  exact not_nontrivial_iff_subsingleton.1 hν

end Fundamental

end KhovanovStudies.WebsterBlocks

end
