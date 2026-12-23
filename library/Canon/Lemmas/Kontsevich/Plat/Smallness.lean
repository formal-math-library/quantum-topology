/-
Tempered families of chord diagrams on strands under the cabling maps.
-/
import Canon.Lemmas.KZAssociator.AsymptoticMaps
import Canon.Lemmas.Kontsevich.Link.VariationProof

/-!
# Tempered families in the completed algebras of chord diagrams

The tempered families of `Canon.Lemmas.KZAssociator.Asymptotic`, for families in the completed
algebra of chord diagrams on strands: the cabling maps
`StrandChord.CompletedChordAlgebra.pull` (`Kontsevich.Plat.isTempered_pull`), and hence the
permutations of the strands (`Kontsevich.Plat.isTempered_permute`), preserve tempered families.
-/

open Filter Topology StrandChord KZAssociator

noncomputable section

namespace Kontsevich

namespace Plat

section Cabling

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]
  {S : ℝ → CompletedChordAlgebra ℂ ι}

/-- The cabling maps preserve tempered families. -/
theorem isTempered_pull (f : κ → Option ι) (hS : IsTempered (ChordAlgebra.degreePart ℂ ι) S) :
    IsTempered (ChordAlgebra.degreePart ℂ κ) fun ε => CompletedChordAlgebra.pull ℂ f (S ε) :=
  hS.map _ _

end Cabling

section Permute

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {S : ℝ → CompletedChordAlgebra ℂ ι}

/-- The permutations of the strands preserve tempered families. -/
theorem isTempered_permute (σ : Equiv.Perm ι)
    (hS : IsTempered (ChordAlgebra.degreePart ℂ ι) S) :
    IsTempered (ChordAlgebra.degreePart ℂ ι) fun ε => CompletedChordAlgebra.permute ℂ σ (S ε) :=
  isTempered_pull _ hS

end Permute

end Plat

end Kontsevich

end
