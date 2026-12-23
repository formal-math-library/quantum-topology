/-
The family of the hierarchical plat data of a braid word, with the scale as the parameter.
-/
import Canon.Lemmas.Kontsevich.Plat.WordDatum
import Canon.Lemmas.Kontsevich.Plat.DatumMorse

/-!
# The hierarchical family of a braid word

The hierarchical plat data `Kontsevich.Plat.hierDatum W ε` of a braid word `W`, for all scales
`ε`, form a family of plat data with the scale as the time, and their pictures a family of link
pictures.  For a plat word these are pictures of Morse links at all scales `0 < ε < 1 / 2`.

## Main definitions

* `Kontsevich.Plat.hierFamily W`: the family of the hierarchical data of `W`.

## Main statements

* `Kontsevich.Plat.eventually_isMorseLike_hierFamily`: the pictures are pictures of Morse links
  for all small positive scales.
-/

open Filter Topology

noncomputable section

namespace Kontsevich

namespace Plat

open Braid LinkInvariance

variable {n k : ℕ}

/-- The family of the hierarchical plat data of the word `W`: at the time `ε` the places are the
hierarchical base points at the scale `ε`, the strands follow the word path of `W` with the
hierarchical parameters at the scale `ε`, and the tips are at the heights of the word datum; so
its datum at the time `ε` is `hierDatum W ε`. -/
def hierFamily (W : List (Fin (2 * n - 1) × Bool)) : DatumFamily n where
  x := fun j ε => (hierBase (2 * n) ε j : ℂ)
  H := fun s _ => 2 + (s : ℕ)
  Z := fun j ε => wordPath (hierBase (2 * n) ε) (hierRadius (2 * n) ε) W j
  τ := BraidGroup.toPerm (2 * n) (BraidGroup.mk (2 * n) (FreeGroup.mk W))

/-- The pictures of the hierarchical family of a plat word are pictures of Morse links at every
scale `0 < ε < 1 / 2`. -/
theorem isMorseLike_hierFamily_pic {W : List (Fin (2 * n - 1) × Bool)} (hW : IsPlatWord W)
    {f : Fin k → Fin n} {g : Fin n → Fin k} (hf : IsBase (hierFamily W).τ f g) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε < 1 / 2) : (((hierFamily W).picture f g).pic ε).IsMorseLike :=
  (hierDatum W ε).isMorseLike_picture (isPlat_hierDatum hW hε hε2) hf

/-- The pictures of the hierarchical family of a plat word are pictures of Morse links for all
small positive scales. -/
theorem eventually_isMorseLike_hierFamily {W : List (Fin (2 * n - 1) × Bool)}
    (hW : IsPlatWord W) {f : Fin k → Fin n} {g : Fin n → Fin k}
    (hf : IsBase (hierFamily W).τ f g) :
    ∀ᶠ ε in 𝓝[>] 0, (((hierFamily W).picture f g).pic ε).IsMorseLike := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
  exact isMorseLike_hierFamily_pic hW hf hε.1 hε.2

end Plat

end Kontsevich

end
