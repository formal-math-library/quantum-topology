/-
Images of submanifolds of a product with planes.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Basic

/-!
# Moved resolutions

## Main definitions

* `SymplecticKhovanov.planesMap φ s`: the product of `φ` with a scaling of the planes.
* `SymplecticKhovanov.planesImage φ s V`: the image of `V` under it.
-/

noncomputable section

namespace SymplecticKhovanov

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] {N : ℕ}

/-- The product of the map `φ` with the multiplication of the planes by `s`. -/
def planesMap (φ : E → F) (s : ℝ) (p : PlaneSpace E N) : PlaneSpace F N :=
  WithLp.toLp 2 (φ p.fst, s • p.snd)

/-- The image of the subset `V` of a product with planes under the map `φ` and the multiplication of
the planes by `s`. -/
def planesImage (φ : E → F) (s : ℝ) (V : Set (PlaneSpace E N)) : Set (PlaneSpace F N) :=
  planesMap φ s '' V

end SymplecticKhovanov
