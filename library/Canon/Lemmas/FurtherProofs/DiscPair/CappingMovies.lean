/-
Movies without births and saddles.
-/
import Canon.Knot.BallSurface.HaydenSundberg

/-!
# Movies without births and saddles

If neither of two movies has births or saddles, neither has the movie that shows one after the
other.

## Main results

* `FurtherProofs.DiscPair.isCappingMovie_comp`.
* `FurtherProofs.DiscPair.isCappingMovie_single`.
-/

open Diagram Knot Knot.HaydenSundberg

namespace FurtherProofs.DiscPair

variable {X Y Z : Σ P : PD, P.Orientation}

/-- A capping movie followed by a capping movie is one. -/
theorem isCappingMovie_comp {m : Movie X Y} (hm : IsCappingMovie m) (m' : Movie Y Z)
    (hm' : IsCappingMovie m') : IsCappingMovie (@Quiver.Path.comp _ movieQuiver _ _ _ m m') := by
  induction m' with
  | nil => exact hm
  | cons m' s ih =>
    rw [IsCappingMovie] at hm'
    rw [@Quiver.Path.comp_cons _ movieQuiver, IsCappingMovie]
    exact ⟨ih hm'.1, hm'.2⟩

/-- A step that is no birth and no saddle is a capping movie. -/
theorem isCappingMovie_single {s : MovieStep X Y}
    (hs : s.kind = .isotopy ∨ s.kind = .reidemeister ∨ s.kind = .death) :
    IsCappingMovie ((Movie.nil X).snoc s) := by
  rw [Movie.snoc, IsCappingMovie]
  exact ⟨by rw [Movie.nil, IsCappingMovie]; trivial, hs⟩

end FurtherProofs.DiscPair
