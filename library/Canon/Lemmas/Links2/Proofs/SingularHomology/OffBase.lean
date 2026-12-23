import Canon.Lemmas.Links2.Proofs.SingularHomology.Classes
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.BasedChains

/-!
# Singular chains off the base point

The complex `Canon.offBaseComplex x₀` of the free groups on the singular simplices that are not
constant at `x₀` is the official complex of singular chains modulo those of the base point,
`TopPair.singularChainComplex ℤ (X, {x₀})`. The other official complex of the pair,
`TopCat.relativeSingularChains`, is made of normalized chains and has the same homology.

## Main results

* `Published2.Links.SingularChains.offBaseEquiv`: the isomorphism in a degree, which takes a chain
  with the constant simplices forgotten to its class (`offBaseEquiv_part`).
* `Published2.Links.SingularChains.offBaseEquiv_d`: it commutes with the differentials.
* `Published2.Links.SingularChains.offBaseClass`: the homology class of a cycle in the complex of
  normalized chains; every class is one (`exists_offBaseClass`), and it vanishes exactly for the
  boundaries (`offBaseClass_eq_zero_iff`).
-/

noncomputable section

open CategoryTheory Limits

namespace Published2.Links.SingularChains

variable {X : Type} [TopologicalSpace X] (x₀ : X) (n : ℕ)

/-- Forgetting the constant simplices of a chain does not change its class modulo the point. -/
theorem modSubset_offBaseLift_part (c : Canon.singularChains X n) :
    modSubset {x₀} n (Canon.offBaseLift x₀ n (Canon.offBasePart x₀ n c)) = modSubset {x₀} n c :=
  (modSubset_eq_iff _ _).2 (Canon.offBaseLift_part_sub_mem x₀ c)

/-- The isomorphism in a degree from the free group on the simplices that are not constant at `x₀`
to the singular chains modulo those of the point. -/
def offBaseEquiv : (Canon.offBaseComplex x₀).X n ≃+
    (TopPair.singularChainComplex ℤ (subsetPair ({x₀} : Set X))).X n :=
  AddEquiv.ofBijective ((modSubset {x₀} n).comp (Canon.offBaseLift x₀ n)) <| by
    refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun z => ?_⟩
    · rw [← Canon.offBasePart_lift x₀ y]
      exact Canon.offBasePart_eq_zero x₀ ((modSubset_eq_zero_iff _ _).1 hy)
    · obtain ⟨c, rfl⟩ := modSubset_surjective {x₀} n z
      exact ⟨Canon.offBasePart x₀ n c, modSubset_offBaseLift_part x₀ n c⟩

/-- The isomorphism takes a chain with the constant simplices forgotten to its class. -/
theorem offBaseEquiv_part (c : Canon.singularChains X n) :
    offBaseEquiv x₀ n (Canon.offBasePart x₀ n c) = modSubset {x₀} n c :=
  modSubset_offBaseLift_part x₀ n c

/-- The isomorphism commutes with the differentials. -/
theorem offBaseEquiv_d (i j : ℕ) (y : (Canon.offBaseComplex x₀).X i) :
    offBaseEquiv x₀ j ((Canon.offBaseComplex x₀).d i j y) =
      ((TopPair.singularChainComplex ℤ (subsetPair ({x₀} : Set X))).d i j).hom
        (offBaseEquiv x₀ i y) := by
  by_cases h : j + 1 = i
  · subst h
    rw [Canon.ElementComplex.ofBasis_d]
    refine (offBaseEquiv_part x₀ j _).trans ?_
    exact modSubset_singularBoundary {x₀} j (Canon.offBaseLift x₀ (j + 1) y)
  · rw [(Canon.offBaseComplex x₀).shape i j h, AddMonoidHom.zero_apply, map_zero,
      (TopPair.singularChainComplex ℤ (subsetPair ({x₀} : Set X))).shape i j h]
    rfl

variable {x₀ n}

/-- The cycles of the complex are the relative cycles. -/
theorem isRelativeCycle_offBaseLift_iff {y : (Canon.offBaseComplex x₀).X n} :
    IsRelativeCycle {x₀} (Canon.offBaseLift x₀ n y) ↔ (Canon.offBaseComplex x₀).IsCycle y := by
  cases n with
  | zero => exact iff_of_true (isRelativeCycle_zero _) (Canon.ElementComplex.isCycle_degree_zero y)
  | succ n =>
    rw [isRelativeCycle_succ, Canon.ElementComplex.isCycle_ofBasis_succ]
    exact ⟨Canon.offBasePart_eq_zero x₀, Canon.mem_chainsWithin_of_offBasePart_eq_zero x₀⟩

/-- The class of a cycle in the official relative homology of normalized chains. -/
def offBaseClass (y : (Canon.offBaseComplex x₀).X n) :
    (TopCat.relativeSingularChains ℤ (TopCat.pair (TopCat.of X) {x₀})).homology (n : ℤ) :=
  relClass {x₀} n (Canon.offBaseLift x₀ n y)

/-- Every class of the official relative homology is the class of a cycle of the complex. -/
theorem exists_offBaseClass
    (z : (TopCat.relativeSingularChains ℤ (TopCat.pair (TopCat.of X) {x₀})).homology (n : ℤ)) :
    ∃ y : (Canon.offBaseComplex x₀).X n,
      (Canon.offBaseComplex x₀).IsCycle y ∧ offBaseClass y = z := by
  obtain ⟨c, hc, rfl⟩ := exists_relClass z
  have h := modSubset_offBaseLift_part x₀ n c
  refine ⟨Canon.offBasePart x₀ n c, isRelativeCycle_offBaseLift_iff.1 ?_, ?_⟩
  · rwa [IsRelativeCycle, h]
  · rw [offBaseClass, relClass, h]
    rfl

/-- The class of a cycle of the complex vanishes exactly if the cycle is a boundary. -/
theorem offBaseClass_eq_zero_iff {y : (Canon.offBaseComplex x₀).X n}
    (hy : (Canon.offBaseComplex x₀).IsCycle y) :
    offBaseClass y = 0 ↔ (Canon.offBaseComplex x₀).IsBoundary y := by
  refine (relClass_eq_zero_iff (isRelativeCycle_offBaseLift_iff.2 hy)).trans ⟨?_, ?_⟩
  · rintro ⟨b, hb⟩
    refine ⟨Canon.offBasePart x₀ (n + 1) b, ?_⟩
    have h := Canon.offBasePart_eq_zero x₀ hb
    rw [map_sub, Canon.offBasePart_lift, sub_eq_zero] at h
    rw [Canon.ElementComplex.ofBasis_d, Canon.offBaseBoundary_part, ← h]
  · rintro ⟨b, hb⟩
    refine ⟨Canon.offBaseLift x₀ (n + 1) b, Canon.mem_chainsWithin_of_offBasePart_eq_zero x₀ ?_⟩
    rw [Canon.ElementComplex.ofBasis_d] at hb
    rw [map_sub, Canon.offBasePart_lift, sub_eq_zero, ← hb]
    rfl

end Published2.Links.SingularChains

end
