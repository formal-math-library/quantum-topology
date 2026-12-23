/-
A Seifert picture gives a Seifert surface of its knot.
-/
import Canon.Lemmas.Knot.SeifertAlgorithm.Type
import Canon.Lemmas.Surface.ArcChainCircle
import Canon.Lemmas.Knot.SpanSplit

/-!
# The Seifert surface of a Seifert picture

A knot of `ℝ³` whose image is the knot of a valid Seifert picture has a Seifert surface of genus
`g` with `2 g + O = n + 1`, where `O` is the number of Seifert circles and `n` the number of
crossings of the picture.

## Main statements

* `Knot.SeifertAlgorithm.SeifertPicture.IsValid.isSeifertSurface_surface`: the surface of the
  picture is a Seifert surface.
* `Knot.SeifertAlgorithm.SeifertPicture.IsValid.exists_isSeifertSurface`.
-/

open Set
open scoped ContDiff Manifold

namespace Knot.SeifertAlgorithm.SeifertPicture

variable {ι κ : Type*} {S : SeifertPicture ι κ} {M : BandModel}

/-- The Seifert circles of a valid picture bound a system of cups. -/
theorem IsValid.exists_isCupSystem [Finite ι] (hS : S.IsValid M) :
    ∃ cup : ι → Set E3, IsCupSystem S.circle cup :=
  SeifertAlgorithm.exists_isCupSystem S.circle
    (fun j => by
      obtain ⟨γ, h1, h2, h3, -⟩ := (hS.isClosedChain j).exists_circle
      exact ⟨γ, h1, h2, h3⟩)
    hS.isPlaneCurveAt hS.disjoint

/-- **The surface of a picture is a Seifert surface.**  The surface of a valid picture with a system
of cups under its circles is a Seifert surface of every knot whose image is the knot of the picture,
of some genus `g` such that `2 g` plus the number of Seifert circles is the number of crossings plus
one. -/
theorem IsValid.isSeifertSurface_surface [Fintype ι] [Fintype κ] (hS : S.IsValid M)
    {cup : ι → Set E3} (hcup : IsCupSystem S.circle cup) (L : Knot.Link (𝓡 3) E3 1)
    (hL : L.carrier = S.edge M) :
    ∃ g : ℕ, Knot.IsSeifertSurface L (S.surface M cup) ∧
      Surface.IsOfType ↥(S.surface M cup) g 1 0 ∧ 2 * g + Fintype.card ι = Fintype.card κ + 1 := by
  have hconn : IsConnected (S.edge M) := hL ▸ Knot.isConnected_carrier_of_knot L
  obtain ⟨g, hg, hcount⟩ := hS.exists_isOfType_surface hcup hconn
  refine ⟨g, Knot.IsSeifertSurface.of_isOfType hg ?_ ?_, hg, hcount⟩
  · rintro p ⟨hp, hpL⟩
    exact hS.isSurfaceAt_surface hcup hp (by rwa [hL] at hpL)
  · intro p hp
    rw [hL] at hp ⊢
    exact hS.isSurfaceWithEdgeAt_surface hcup hp

/-- **Seifert's algorithm, in space.**  A knot of `ℝ³` whose image is the knot of a valid
picture has a Seifert surface of some genus `g` such that `2 g` plus the number of Seifert
circles is the number of crossings plus one. -/
theorem IsValid.exists_isSeifertSurface [Fintype ι] [Fintype κ] (hS : S.IsValid M)
    (L : Knot.Link (𝓡 3) E3 1) (hL : L.carrier = S.edge M) :
    ∃ (F : Set E3) (g : ℕ), Knot.IsSeifertSurface L F ∧ Surface.IsOfType ↥F g 1 0 ∧
      2 * g + Fintype.card ι = Fintype.card κ + 1 := by
  obtain ⟨cup, hcup⟩ := hS.exists_isCupSystem
  obtain ⟨g, h⟩ := hS.isSeifertSurface_surface hcup L hL
  exact ⟨S.surface M cup, g, h⟩

end Knot.SeifertAlgorithm.SeifertPicture
