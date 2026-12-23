/-
Dilations of series of words.
-/
import Canon.Lemmas.KZAssociator.Dilate
import Canon.Lemmas.Kontsevich.Invariance.SlabVariation

/-!
# Dilations of series of words

The dilation by `c` of a graded completion (`KZAssociator.dilate`) carries the series of words
`∑ c(w) τ_w` to the series with the same coefficients in the letters `c • τ q`.  In particular
the holonomy of a picture, which is written with the chords themselves and whose term of degree
`m` is divided by `(2 π i) ^ m` in the Kontsevich integral, becomes after the dilation by
`(2 π i)⁻¹` the holonomy written with the chords divided by `2 π i`, the letters of the
Knizhnik–Zamolodchikov associator.
-/

open KZAssociator

noncomputable section

namespace Kontsevich

namespace Plat

open Invariance

section WordSeries

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  {Q : Type*}

omit [SetLike.GradedMonoid 𝒜] in
/-- Multiplying every letter by `c` multiplies the product of a word by `c` to the power of its
length. -/
theorem wordProd_smul (c : ℂ) (τ : Q → 𝒜 1) (l : List Q) :
    wordProd (fun q => c • τ q) l = c ^ l.length • wordProd τ l := by
  induction l with
  | nil => simp [wordProd]
  | cons q l ih =>
    have h1 : wordProd (fun q => c • τ q) (q :: l) =
        (c • (τ q : A)) * wordProd (fun q => c • τ q) l := by
      simp [wordProd]
    have h2 : wordProd τ (q :: l) = (τ q : A) * wordProd τ l := by
      simp [wordProd]
    rw [h1, h2, ih, smul_mul_smul_comm, List.length_cons, pow_succ']

variable [Fintype Q]

/-- The dilation by `c` of a series of words is the series with the same coefficients in the
letters multiplied by `c`. -/
theorem dilate_wordSeries (c : ℂ) (τ : Q → 𝒜 1) (w : List Q → ℂ) :
    dilate 𝒜 c (wordSeries τ w) = wordSeries (fun q => c • τ q) w := by
  refine GradedCompletion.ext fun m => ?_
  rw [component_dilate, component_wordSeries, component_wordSeries, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [wordProd_smul, List.length_ofFn, smul_comm]

end WordSeries

end Plat

end Kontsevich

end
