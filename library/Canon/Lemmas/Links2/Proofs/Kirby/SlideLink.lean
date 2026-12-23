import Canon.Kirby.HandleSlide
import Canon.Lemmas.Kirby.SlideLink

/-!
# The link of a slide along a band chart is a handle slide

`Kirby.slideLink` is a link built from a link `L` in a 3-manifold, a tube and the chart of a band
that joins half of a component `i` to half of the parallel of a component `j`: the component `i` is
replaced by the band sum that the chart gives.  In the 3-sphere it is a handle slide in the official
sense, for every band chart that the official notion admits.

## Main results

* `Published2.Links.Kirby.isHandleSlideAt_slideLink`
-/

open Metric Real
open scoped Manifold

namespace Published2.Links.Kirby

variable {n : ℕ}

/-- **The link of a slide is a handle slide.** Let `L` be a framed link in the 3-sphere, `T` a tube
of the link with the orientations `ε`, and `b` the chart of a band from the component `i ≠ j` to the
parallel of the component `j`, for which `Kirby.slideLink` is defined.  If the parallel has the
linking number `L.framing j` with the component `j` and the band stays outside the open solid torus
about that component, as the official notion asks, then `Kirby.slideLink`, with the framing
`n_i + n_j + 2 lk(L_i, L_j)` on the new component, arises from `L` by sliding the component `i` over
the component `j`. -/
theorem isHandleSlideAt_slideLink
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (ε : Fin n → Bool) (T : Knot.Tube (L.toLink.reorient ε)) {i j : Fin n} (hij : i ≠ j)
    (b : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (c : ℝ)
    (hb : _root_.Kirby.IsBand b ((L.toLink.reorient ε).component i) (T.parallel j))
    (h₀ : ∀ y, b (0, y) = (L.toLink.reorient ε) i (π * y))
    (h₁ : ∀ y, b (1, y) = T j (c - π * y, 1))
    (hmiss : ∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, ∀ k, k ≠ i → b p ∉ Set.range (L.toLink k))
    (hT : (T.corePair j).sphereLinkingNumber 0 1 = L.framing j)
    (htube : ∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, b p ∉ T j '' (Set.univ ×ˢ ball (0 : ℂ) 1)) :
    _root_.Kirby.IsHandleSlideAt (Equiv.refl (Fin n)) i j L
      ⟨_root_.Kirby.slideLink L.toLink ε T i j b c hb h₀ h₁ hmiss,
        Function.update L.framing i
          (L.framing i + L.framing j + 2 * (L.toLink.reorient ε).sphereLinkingNumber i j)⟩ :=
  ⟨hij, fun _ hk => ⟨_root_.Kirby.slideLink_of_ne L.toLink ε T i j b c hb h₀ h₁ hmiss hk,
      Function.update_of_ne hk _ _⟩, ε, T, b, hT, hmiss, htube,
    _root_.Kirby.isBandSum_slideLink L.toLink ε T i j b c hb h₀ h₁ hmiss,
    _root_.Kirby.slideLink_codirected_left L.toLink ε T i j b c hb h₀ h₁ hmiss,
    _root_.Kirby.slideLink_codirected_right L.toLink ε T i j b c hb h₀ h₁ hmiss,
    Function.update_self _ _ _⟩

end Published2.Links.Kirby
