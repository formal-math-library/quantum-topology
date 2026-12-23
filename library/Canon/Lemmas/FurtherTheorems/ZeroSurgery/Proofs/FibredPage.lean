/-
The least Seifert surfaces of a fibred knot have page functions.
-/
import Canon.KnotFloer.Proofs.Fibred.FibreSurfaceModTwo
import Canon.KnotFloer.Proofs.TopFibred
import Canon.Lemmas.Grid.PresentationExists

/-!
# Page functions of a fibred knot

The hat homology of a fibred knot has rank one at the genus.  So every Seifert surface of least
genus of the knot has a page function: it is a page of a smooth open book.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_isPageFunction_of_isFibred`
-/

open Metric
open FarFloer.FibredDetection (IsPageFunction)
open scoped Manifold

namespace FurtherTheorems.ZeroSurgery

/-- **Page functions of a fibred knot.**  Every Seifert surface of least genus of a fibred knot has
a page function. -/
theorem exists_isPageFunction_of_isFibred
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hK : Knot.IsFibred K)
    {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hF : Knot.IsSeifertSurface K F)
    (hg : Surface.IsOfType F (Knot.genus K) 1 0) : ∃ f, IsPageFunction K F f := by
  obtain ⟨n, G, hn, hG⟩ := Grid.Diagram.exists_presents_of_smooth le_rfl K
  obtain ⟨S⟩ := Grid.nonempty_signAssignment n
  obtain ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨E⟩ := KnotFloer.top_addEquiv_int_of_isFibred_proved K hK G hG S i
  obtain ⟨hone, huniq⟩ := G.zmod_two_of_addEquiv_int S {i} _ E
  exact FarFloer.FibredDetection.exists_isPageFunction_of_top_modTwo G hG i hone huniq hF hg

end FurtherTheorems.ZeroSurgery
