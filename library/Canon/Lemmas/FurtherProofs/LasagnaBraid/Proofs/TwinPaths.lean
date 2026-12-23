/-
Twin pieces along segments of two families.
-/
import Canon.Lemmas.Lasagna.DiffeoIsotopy.FamilyIsotopy
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.TwinChange

/-!
# Twin pieces along segments

A twin piece depends on its two isotopies only up to isotopy with the same ends, so twin pieces
along consecutive segments of the parameters of two families make one along the joined segment.

## Main results

* `FurtherProofs.LasagnaBraid.IsTwinPiece.of_isIsotopic`: isotopic pieces.
* `FurtherProofs.LasagnaBraid.IsTwinPiece.alongTo_trans`: **two segments of the families.**
-/

noncomputable section

open GlFoam FoamCat FoamCat.DrawingCode Knot
open FloerLinks FloerLinks.Sweep
open scoped Manifold

namespace FurtherProofs.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ}
  {L L' L'' K K' K'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {M M' M'' : Fin 2 → Fin n × ℝ}

/-- Isotopic twin pieces. -/
theorem IsTwinPiece.of_isIsotopic {f f' : Link.Isotopy L L'} {g g' : Link.Isotopy K K'}
    (hf : f.IsIsotopic f') (hg : g.IsIsotopic g') (h : IsTwinPiece N k f g M M') :
    IsTwinPiece N k f' g' M M' := fun a b x y x' y' ha hb =>
  (h a b x y x' y' ha hb).imp fun _ hF => hF.imp fun _ p =>
    ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, fun _ hS => Ball.isMovieMap_of_isotopicB
      (p.2.2.2.2.2.1 _ (f.isTrackOf_track (Equiv.refl _) fun _ _ => rfl))
      (Ball.isotopicB_of_isIsotopic hf (f.isTrackOf_track _ _) hS).symm,
    fun _ hS => Ball.isMovieMap_of_isotopicB
      (p.2.2.2.2.2.2 _ (g.isTrackOf_track (Equiv.refl _) fun _ _ => rfl))
      (Ball.isotopicB_of_isIsotopic hg (g.isTrackOf_track _ _) hS).symm⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Q R : V → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {x y z : V}

/-- **Two segments of the families.** -/
theorem IsTwinPiece.alongTo_trans (hQ : Link.IsLinkFamily Q) (hR : Link.IsLinkFamily R)
    {hx : Q x = L} {hy : Q y = L'} {hz : Q z = L''} {gx : R x = K} {gy : R y = K'}
    {gz : R z = K''} (hreg : ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf L')
    (ht : IsTwinAt L' K' M')
    (h : IsTwinPiece N k (Link.Isotopy.alongTo hQ hx hy) (Link.Isotopy.alongTo hR gx gy) M M')
    (h' : IsTwinPiece N k (Link.Isotopy.alongTo hQ hy hz) (Link.Isotopy.alongTo hR gy gz) M' M'') :
    IsTwinPiece N k (Link.Isotopy.alongTo hQ hx hz) (Link.Isotopy.alongTo hR gx gz) M M'' := by
  subst hx hy hz gx gy gz
  exact (h.trans ht hreg h').of_isIsotopic (Link.Isotopy.isIsotopic_along_trans hQ x y z)
    (Link.Isotopy.isIsotopic_along_trans hR x y z)

end FurtherProofs.LasagnaBraid

end
