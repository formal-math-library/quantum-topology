import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.LisseTorsion
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.StratifiedPerversity
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.SupportDegrees

/-!
# Perverse complexes and the stratifications for a complex

A complex on the quotient of a variety is perverse if and only if the complex on the variety
satisfies the conditions of the perverse `t`-structure on the strata of every stratification for it.

## Main results

* `FurtherNotions.WebsterWilliamson.isPerverse_iff_forall_isPerverseOn`
-/

open AlgebraicGeometry CategoryTheory Set
open WebsterWilliamson QuotientStack Adic

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {L : (constructibleComplex S F E).FullSubcategory} {X : Over (Spec (.of k))}
  (e : S.spaceStack.space ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj X)

/-- **A complex on the quotient of a variety is perverse if and only if the complex on the variety
satisfies the conditions of the perverse `t`-structure on all strata of every stratification for
it.** Such strata are smooth and irreducible, and the cohomology sheaves of the complex are locally
constant on them. -/
theorem isPerverse_iff_forall_isPerverseOn :
    IsPerverse ((ofLattice S F E).obj L) ↔ ∀ Q, IsStratification Q →
      (∀ s ∈ Q, IsStratum e ((forgetGroup S F E).obj L) s) → ∀ s ∈ Q,
        IsPerverseOn e ((forgetGroup S F E).obj L) s := by
  have := locallyOfFiniteType_hom e
  have := noetherianSpace_left e
  refine ⟨fun h Q hQ hs s hsQ ↦ ?_, fun h ↦ (isPerverse_iff_isInPerverseHeart e).2 fun P hP ↦ ?_⟩
  · replace h := isPerverse_ofLattice_iff.1 h
    obtain ⟨U, hU⟩ := exists_complement_eq e (isClosed_closure (s := s))
    obtain ⟨W, Z, hW, hZ, rfl⟩ := hQ.isLocallyClosed hsQ
    obtain ⟨V, hV⟩ := exists_complement_eq e hW.isClosed_compl
    have hUV : closure (W ∩ Z) \ complement V e = W ∩ Z := by
      rw [hV, sdiff_compl]
      exact subset_antisymm (fun x hx ↦ ⟨hx.2, closure_minimal inter_subset_right hZ hx.1⟩)
        fun x hx ↦ ⟨subset_closure hx, hx.1⟩
    have hU' : IsIrreducibleComplement U :=
      (isIrreducibleComplement_iff e).2 (hU ▸ (hs _ hsQ).1.closure)
    obtain ⟨d, hd⟩ := exists_isComplementDim_of_ne_top hU'.1
    obtain ⟨V', hV', h', -⟩ := hasPerverseDegrees_adicι_iff.1 h U d hU' hd
    refine ⟨U, V, d, hU, hUV, hd, fun j hj ↦ ScalarExtension.isZero_iff.2 ?_, fun j hj ↦
      ScalarExtension.isZero_iff.2 (isTorsion_closedSupport h hd hj)⟩
    exact isTorsion_closedRestriction_of_isLisseOn e hU' (by rw [hU, hUV]; exact (hs _ hsQ).2.2) hV'
      (h' j hj)
  · obtain ⟨Q, hQ, hQP, hp⟩ := hP.exists_finer
      (p := IsStratum e ((forgetGroup S F E).obj L)) fun Z hZ hZ' ↦ by
        obtain ⟨W₁, hW₁, hZW₁, h₁⟩ := exists_isSmoothPart X.hom hZ hZ'
        obtain ⟨W₂, hW₂, hZW₂, h₂⟩ := exists_isLisseOn e ((forgetGroup S F E).obj L) hZ hZ'
        exact ⟨W₁ ∩ W₂, hW₁.inter hW₂, hZ'.2 _ _ hW₁ hW₂ hZW₁ hZW₂, fun W' hW' hW hne ↦
          ⟨isIrreducible_inter hZ' hW hne, h₁ W' (hW'.trans inter_subset_left) hW,
            h₂ W' (hW'.trans inter_subset_right) hW⟩⟩
    exact ⟨Q, hQ, hQP, fun s hs ↦ ⟨(hp s hs).2, h Q hQ (fun s hs ↦ (hp s hs).2) s hs⟩⟩

end FurtherNotions.WebsterWilliamson
