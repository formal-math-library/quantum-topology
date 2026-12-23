import Canon.Lemmas.LinkPoly.MortonCromwell.Blocks
import Canon.Lemmas.LinkPoly.MortonCromwell.Colour
import Canon.Lemmas.LinkPoly.MortonCromwell.Model

/-!
# The two braid words and their cables

The closures of `conwayWord` and `kinoshitaTerasakaWord` on four strands are the mirror images of
the diagrams of the Conway and Kinoshita–Terasaka knots; both have writhe `1`.  `threeCable w` is
the cable of three parallel strands with the inverse full twist in the first cable, which for a
word of writhe `1` has linking number zero between the copies.
-/

namespace LinkPoly.MortonCromwell

/-- The word `σ₁σ₁σ₃⁻¹σ₃⁻¹σ₂σ₂σ₃⁻¹σ₁σ₂⁻¹σ₁σ₂⁻¹`, generators counted from one. -/
def conwayWord : List (Fin (4 - 1) × Bool) :=
  addStrand headWord ++ shiftWord 1 (le_refl 4) middleWord ++ addStrand tailWord

/-- The word `σ₁σ₁σ₂⁻¹σ₃⁻¹σ₃⁻¹σ₂σ₂σ₃⁻¹σ₂σ₁σ₂⁻¹σ₁σ₂⁻¹`: the middle piece of `conwayWord`
conjugated by `σ₂`. -/
def kinoshitaTerasakaWord : List (Fin (4 - 1) × Bool) :=
  addStrand (headWord ++ [((1 : Fin 2), false)]) ++ shiftWord 1 (le_refl 4) middleWord ++
    addStrand (((1 : Fin 2), true) :: tailWord)

/-- The cable of three strands of a word on four strands, with the inverse full twist in the
first cable. -/
def threeCable (w : List (Fin (4 - 1) × Bool)) : List (Fin (12 - 1) × Bool) :=
  cableTwelve cableLetters cableLettersInv w ++ shiftWord 0 (by omega) twistLetters

end LinkPoly.MortonCromwell
