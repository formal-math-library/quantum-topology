/-
The scalar state sum across one step between H-triangulations.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.IsotopyStep
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.TwoThreeStep
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Steps.BubbleStep
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Steps.LuneStep

/-!
# One step between H-triangulations

A step is an isotopy, an H-move or an H-move read backwards. Across each of them a class has, for
any positive numberings on both sides, admissible colourings with equal scalar sums.

## Main results

* `SpineCalculus.exists_rankedSum_eq_of_isHStep`: the scalar sum across a step.
-/

open TuraevViro RelativeModular
open scoped Manifold

universe w₁ w v

namespace SpineCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {G : Type w₁} [AddCommGroup G]
  {X : Set G} {k : Type w} [Field k] {Λ : Type v} [DecidableEq Λ]

/-- **The state sum across a step.** For any positive numberings on both sides of a step a class
has admissible colourings with equal scalar sums of a rank free system. -/
theorem exists_rankedSum_eq_of_isHStep (S : SymbolSystem G X k Λ) (hS : S.IsRankFree)
    (hX : IsSmallSymmetric X) (φ : FirstCohomologyClass M G) {L : Set M}
    (Y Z : Σ L' : Set M, HTriangulation M L') (h : IsHStep L Y Z)
    (π : Y.2.tri.Tet → Equiv.Perm (Fin 4)) (hπ : Y.2.tri.IsPositiveNumbering o π)
    (π' : Z.2.tri.Tet → Equiv.Perm (Fin 4)) (hπ' : Z.2.tri.IsPositiveNumbering o π') :
    ∃ (Φ : Y.2.Colouring G) (Φ' : Z.2.Colouring G) (rk : (toTetComplex Y.2 hπ).Vertex ↪ ℕ)
      (rk' : (toTetComplex Z.2 hπ').Vertex ↪ ℕ), Φ.IsAdmissible X ∧ Φ'.IsAdmissible X ∧
      Φ.Represents φ ∧ Φ'.Represents φ ∧
      (toTetComplex Y.2 hπ).rankedSum rk S (toColouring Y.2 Φ hπ) =
        (toTetComplex Z.2 hπ').rankedSum rk' S (toColouring Z.2 Φ' hπ') := by
  rcases h.2 with h | ⟨⟨m⟩⟩ | ⟨⟨m⟩⟩ | ⟨⟨m⟩⟩ | ⟨⟨m⟩⟩ | ⟨⟨m⟩⟩ | ⟨⟨m⟩⟩
  · exact exists_rankedSum_eq_of_isIsotopic S hX φ h hπ hπ'
  · exact exists_rankedSum_eq_of_twoThreeHMove S hS hX φ m hπ hπ'
  · obtain ⟨Φ, Φ', r, r', ha, ha', hr, hr', he⟩ :=
      exists_rankedSum_eq_of_twoThreeHMove S hS hX φ m hπ' hπ
    exact ⟨Φ', Φ, r', r, ha', ha, hr', hr, he.symm⟩
  · exact exists_rankedSum_eq_of_luneHMove S hS hX φ m hπ hπ'
  · obtain ⟨Φ, Φ', r, r', ha, ha', hr, hr', he⟩ :=
      exists_rankedSum_eq_of_luneHMove S hS hX φ m hπ' hπ
    exact ⟨Φ', Φ, r', r, ha', ha, hr', hr, he.symm⟩
  · exact exists_rankedSum_eq_of_bubbleHMove S hS hX φ m hπ hπ'
  · obtain ⟨Φ, Φ', r, r', ha, ha', hr, hr', he⟩ :=
      exists_rankedSum_eq_of_bubbleHMove S hS hX φ m hπ' hπ
    exact ⟨Φ', Φ, r', r, ha', ha, hr', hr, he.symm⟩

end SpineCalculus
