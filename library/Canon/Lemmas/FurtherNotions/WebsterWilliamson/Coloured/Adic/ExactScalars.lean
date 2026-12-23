import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.WordMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.Diagram

/-!
# Exactness of the maps of a letter over a finite extension

The pieces of the weight filtration of a coloured diagram and the maps of its letters are defined
over the `ℓ`-adic integers, and over a finite extension by extension of scalars. So on a stratum it
is enough to prove over the `ℓ`-adic integers that the maps of a letter are exact.

## Main result

* `FurtherNotions.WebsterWilliamson.isExactFamily_wordArrow`
-/

open CategoryTheory WebsterWilliamson QuotientStack Web
open _root_.StatementNotions.WebsterWilliamson

universe v

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k]
  {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ}
  [Fact ℓ.Prime] [NeZero (ℓ : k)] (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O]
  [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O]
  [∀ S : QuotientStack k, HasExt.{v} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {c : ChernClasses.{v} k F ℓ} {hN : ClosedBaseChange (∑ r, μ r) k F ℓ} {t : Fin w.length}

/-- If the maps of a letter over the `ℓ`-adic integers are exact on a stratum, then so are those
over a finite extension. -/
theorem isExactFamily_wordArrow {U V : OpenPart ((colouredWeb μ w).stack k)} {b : Bool} {j : ℤ}
    (h : IsExactFamily (closedCohomology F ℤ_[ℓ] U V b j) fun I J : Levels μ w ↦
      letterArrow (injective_letterCorner μ w) (letterSign w) c (letterCorner_edge_col μ w) hN t
        (fun s ↦ I s) fun s ↦ J s) :
    IsExactFamily (closedCohomology F O U V b j) (wordArrow O c hN t) :=
  h.scalarExtension O

end FurtherNotions.WebsterWilliamson
