/-
The bracket of a framed link of space coloured by Chebyshev polynomials, for two framings.
-/
import Canon.Lemmas.FurtherNotions.PlumbingWRT.Basic
import Canon.Lemmas.Knot.FramedSelfLinking
import Canon.Lemmas.Skein.TwistThreading
import Canon.WRT.Bracket

/-!
# Changing the framings of a coloured link

Two framed links on isotopic links of space differ by full twists, as many on each component as
their self-linking numbers differ.  Each twist multiplies the bracket, coloured by Chebyshev
polynomials, by the twist factor of the colour.

## Main results

* `FurtherNotions.PlumbingWRT.exists_hasSelfLinking`: every framed link has self-linking numbers.
* `FurtherNotions.PlumbingWRT.HasSelfLinking.twist`: a full twist raises them by one.
* `FurtherNotions.PlumbingWRT.bracket_thread_eq_prod_twistFactor_mul`: the brackets of two framings.
-/

open Polynomial LaurentPolynomial Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.PlumbingWRT

variable {n : ℕ}

/-- Every framed link of space has self-linking numbers. -/
theorem exists_hasSelfLinking (F : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ f : Fin n → ℤ, HasSelfLinking F f := by
  obtain ⟨f, ε₀, hε₀, h⟩ := F.exists_int_forall_linkingIntegral_pushoff
  exact ⟨f, ε₀, hε₀, fun ε hε hle i => (h ε hε hle i).1⟩

/-- Adding `k i` full twists to the `i`-th component adds `k i` to its self-linking number. -/
theorem HasSelfLinking.twist {F : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} {f : Fin n → ℤ}
    (h : HasSelfLinking F f) (k : Fin n → ℤ) : HasSelfLinking (F.twist k) (f + k) := by
  obtain ⟨ε₁, hε₁, h1⟩ := h
  obtain ⟨ε₂, hε₂, h2⟩ := F.exists_pos_forall_linkingIntegral_pushoff_twist k
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hle i => ?_⟩
  rw [Knot.FramedLink.twist_toLink, h2 ε hε (hle.trans (min_le_right _ _)) i,
    h1 ε hε (hle.trans (min_le_left _ _)) i, Pi.add_apply]
  push_cast
  ring

/-- Framed links on isotopic links with the same self-linking numbers are isotopic. -/
theorem HasSelfLinking.isotopic {F F' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    {f : Fin n → ℤ} (h : HasSelfLinking F f) (h' : HasSelfLinking F' f)
    (hiso : F.toLink.IsotopicB F'.toLink) : F.IsotopicB F' := by
  obtain ⟨ε₁, hε₁, h1⟩ := h
  obtain ⟨ε₂, hε₂, h2⟩ := h'
  exact Knot.FramedLink.isotopic_of_isotopic_toLink_of_linkingIntegral_eq hiso
    ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hle i => by
      rw [h1 ε hε (hle.trans (min_le_left _ _)), h2 ε hε (hle.trans (min_le_right _ _))]⟩

/-- **The brackets of two framings of one link.**  For framed links `F` and `F'` on isotopic links
of space, with self-linking numbers `f` and `f'`, the bracket of `F` threaded by the Chebyshev
polynomials `S_(c i)` is that of `F'` times the product of the twist factors to the powers
`f i - f' i`. -/
theorem bracket_thread_eq_prod_twistFactor_mul {A₀ : ℤ[T;T⁻¹]ˣ}
    (hA₀ : A₀ = (isUnit_T (R := ℤ) 1).unit)
    {F F' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (hiso : F.toLink.IsotopicB F'.toLink)
    {f f' : Fin n → ℤ} (h : HasSelfLinking F f) (h' : HasSelfLinking F' f') {w w' : ℝ}
    (hw : 0 < w) (hb : IsBandFamily (𝓡 3) (F.bandOfWidth w)) (hw' : 0 < w')
    (hb' : IsBandFamily (𝓡 3) (F'.bandOfWidth w')) (c : Fin n → ℕ) :
    SkeinModule.bracket A₀ (threadFamily (Manifold.Orientation.euclidean 3) A₀
        (fun i => Chebyshev.S ℤ[T;T⁻¹] (c i)) (F.bandOfWidth w)) =
      ((∏ i, WRT.twistFactor A₀ (c i) ^ (f i - f' i) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        SkeinModule.bracket A₀ (threadFamily (Manifold.Orientation.euclidean 3) A₀
          (fun i => Chebyshev.S ℤ[T;T⁻¹] (c i)) (F'.bandOfWidth w')) := by
  obtain ⟨v, hv, hfam⟩ := (F'.twist (f - f')).exists_pos_isBandFamily
  have ht : HasSelfLinking (F'.twist (f - f')) f := by simpa using h'.twist (f - f')
  rw [(h.isotopic ht hiso).thread_bandOfWidth_eq _ A₀ hw hv hb (hfam v hv le_rfl),
    bracket_thread_twist_chebyshevS hA₀ F' (f - f') c hw' hb' hv (hfam v hv le_rfl)]
  rfl

end FurtherNotions.PlumbingWRT
