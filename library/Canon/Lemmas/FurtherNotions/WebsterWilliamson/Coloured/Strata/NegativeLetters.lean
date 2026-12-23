import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.ExactScalars
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.LetterCoranks
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.SchurBases
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.SignChange

/-!
# Exactness of the maps of the negative letters

The maps of a negative letter of a coloured diagram are exact on the complement of the open cell of
this letter, and of every larger open substack. By the change of signs it is enough to show this if
all letters are negative.

## Main result

* `FurtherNotions.WebsterWilliamson.exists_isExactFamily_wordArrow_of_eq_false`
-/

universe w

open CategoryTheory DerivedCategory Limits WebsterWilliamson QuotientStack Web
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k]
  {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ}
  [Fact ℓ.Prime] [NeZero (ℓ : k)] (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O]
  [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {c : ChernClasses.{w} k F ℓ} {hN : ClosedBaseChange (∑ r, μ r) k F ℓ} {t : Fin w.length}

/-- The maps of a negative letter are exact on the complement of an open substack that contains the
open cell of the letter. -/
theorem exists_isExactFamily_wordArrow_of_eq_false (ht : (w.get t).2 = false)
    {U : OpenPart ((colouredWeb μ w).stack k)}
    (hU : (_root_.WebsterWilliamson.letterCell μ w t k).1 ≤ U.1) (hU' : U.1 ≠ ⊤) :
    ∃ V : OpenPart _, ¬ V.1 ≤ U.1 ∧
      ∀ j, IsExactFamily (closedCohomology F O U V (w.get t).2 j) (wordArrow O c hN t) := by
  let V : OpenPart ((colouredWeb μ w).stack k) :=
    ⟨⊤, fun _ _ _ _ ↦ ⟨⊤, fun _ _ _ f ↦ iff_of_true trivial (Ideal.map_top f)⟩⟩
  refine ⟨V, fun h ↦ hU' (top_le_iff.1 h), fun j ↦ isExactFamily_wordArrow O ?_⟩
  rw [ht]
  have hM (t : Fin w.length) : maxLevel μ w t ≤ letterSize μ w t := min_le_right _ _
  exact isExactFamily_letterArrow_of_eq c (injective_letterCorner μ w) hM
    (letterCorner_edge_col μ w) hN (σ := 1) (if_neg (by simpa using ht)).symm fun hb ↦
      isExactFamily_twistedArrow c (injective_letterCorner μ w) (fun _ ↦ rfl)
        (letterCorner_edge_col μ w) hN hM hb (corank_letterCorner_le t)
        (fun h ↦ hU _ _ _ (residuePoint_mem_letterCell h)) j

end FurtherNotions.WebsterWilliamson
