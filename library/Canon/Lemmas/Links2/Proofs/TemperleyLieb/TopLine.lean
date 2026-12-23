import Canon.Bridge.Proofs.GilmerMasbaum.ClassicalGenerators
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.PictureHomotopy
import Canon.Skein.Spider.TemperleyLieb

/-!
# Planar matchings of the points of the top line

A planar matching without bottom points joins the points of the top line in pairs.  Officially this
is a crossingless matching of the points of a line.  The two are the same for every number of
points.

## Main results

* `topEquiv`: matchings of the top line are the official crossingless matchings.
* `mate_eq_partner`: the other end of an arc is the official partner.
* `partner_rowMatching`, `rowMatching_partner`: the matching with given arcs is the official one.
-/

namespace Published2.Links.TemperleyLieb

open Canon

variable {n : ℕ}

/-- The arcs of an official crossingless matching do not cross in the sense of the proofs. -/
theorem row_noncrossing (a : Spider.CrossinglessMatching n) (x y : Fin n) :
    ¬ (y < x ∧ a.partner x < y ∧ a.partner y < a.partner x) := fun h =>
  a.noncrossing (a.partner y) (a.partner x)
    ⟨h.2.2, by rw [a.involutive]; exact h.2.1, by rw [a.involutive, a.involutive]; exact h.1⟩

/-- Planar matchings of `n` top points and no bottom points are the official crossingless matchings
of `n` points of a line: both record the other end of the arc at each point. -/
def topEquiv (n : ℕ) : PlanarMatching 0 n ≃ Spider.CrossinglessMatching n where
  toFun D :=
    { partner := BHMVPlanar.mate D
      involutive := BHMVPlanar.mate_mate D
      ne_self := BHMVPlanar.mate_ne D
      noncrossing := fun i j h => D.noncrossing (.inr (BHMVPlanar.mate D j))
        (.inr (BHMVPlanar.mate D i)) (by
          simp only [BHMVPlanar.partner_inr, BHMVPlanar.mate_mate,
            PlanarMatching.boundaryPosition_inr, Fin.lt_def] at h ⊢
          omega) }
  invFun a := PlanarMatching.rowMatching a.partner a.involutive a.ne_self (row_noncrossing a)
  left_inv D := PlanarMatching.ext (funext (by
    rintro (i | i)
    · exact i.elim0
    · exact (BHMVPlanar.partner_inr D i).symm))
  right_inv _ := rfl

/-- The other end of the arc at a point of the top line is the official partner of the point. -/
theorem mate_eq_partner (D : PlanarMatching 0 n) (i : Fin n) :
    BHMVPlanar.mate D i = (topEquiv n D).partner i :=
  rfl

/-- The matching of the top line with given arcs has these arcs as an official crossingless
matching. -/
theorem partner_rowMatching (σ : Fin n → Fin n) (hinv : ∀ x, σ (σ x) = x) (hne : ∀ x, σ x ≠ x)
    (hnc : ∀ x y : Fin n, ¬ (y < x ∧ σ x < y ∧ σ y < σ x)) :
    (topEquiv n (PlanarMatching.rowMatching σ hinv hne hnc)).partner = σ :=
  rfl

/-- The matching of the top line with the arcs of an official crossingless matching is this
matching. -/
theorem rowMatching_partner (a : Spider.CrossinglessMatching n) :
    PlanarMatching.rowMatching a.partner a.involutive a.ne_self (row_noncrossing a) =
      (topEquiv n).symm a :=
  rfl

end Published2.Links.TemperleyLieb
