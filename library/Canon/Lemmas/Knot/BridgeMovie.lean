/-
The ribbon movie of a knot in bridge position and its reversed mirror image.
-/
import Canon.Lemmas.Knot.BridgePosition.Normal
import Canon.Lemmas.Knot.BridgePosition.Position
import Canon.Lemmas.Knot.ConnectedSum
import Canon.Lemmas.Knot.SpunAnnulusMovie

/-!
# The movie of a knot with `n` maxima and its mirror image

A Morse knot with `n` maxima of the height can be turned into top-standard position with at most
`n - 1` maxima of the first coordinate in the window, so the spun annulus gives a movie from an
unknot to the sum of the knot and its reversed mirror image with at most `n - 1` saddles and no
death.

## Main results

* `Knot.exists_planeMovie_of_heightMaxima`: the movie.
-/

open Set
open scoped ContDiff Manifold

namespace Knot

/-- **The ribbon movie of a bridge position.**  For a Morse knot `K` with `n` maxima of the height
there is a connected movie of Euler characteristic zero, in which every component of a level
continues to the next level and at most `n - 1` steps are saddles, from a diagram of an unknot to
a diagram of a connected sum of `K` and its reversed mirror image. -/
theorem exists_planeMovie_of_heightMaxima
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (hK : K.IsMorse)
    {n : ℕ} (hn : (heightMaxima K).encard = n) :
    ∃ (U S : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (M : Diagram.PlaneMovie) (D₀ D₁ : Diagram.PlaneDiagram 1),
      U.IsotopicB unknot ∧ IsConnectedSum K K.mirror.reverse S ∧ M.level 0 = ⟨1, D₀⟩ ∧
      M.level (Fin.last M.length) = ⟨1, D₁⟩ ∧ D₀.IsDiagramOf U ∧ D₁.IsDiagramOf S ∧
      M.euler = 0 ∧ M.IsConnected ∧ (∀ i a, ∃ b, (M.step i).Rel a b) ∧
      Nat.card {i // (M.step i).euler = -1} ≤ n - 1 := by
  obtain ⟨L, tq, tP, hKL, hrange, hnd, hqP, hPq, hmax, hdP, hd2P, hdq, hd2q, hM, hfree, hcount⟩ :=
    BridgePosition.exists_normal K hK hn
  obtain ⟨k, hLk, hstd, hslab, hndk, hm⟩ := BridgePosition.exists_topStandard_of_normal L hrange
    hnd hqP hPq hmax hdP hd2P hdq hd2q hM hfree hcount
  obtain ⟨S, U, M, D₀, D₁, hsum, hU, hrest⟩ := exists_planeMovie_of_topStandard k
    (b₁ := 3 / 5) (b₂ := 99 / 100) (r₀ := 4 / 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hstd hslab hndk hm
  have hkK : k.IsotopicB K := (hKL.trans hLk).symm
  exact ⟨U, S, M, D₀, D₁, hU, (IsConnectedSum.of_isSumPosition hsum).congr hkK
    ((SliceSum.reflect_isotopic k).trans hkK.mirror.reverse) (Link.IsotopicB.refl S), hrest⟩

end Knot
