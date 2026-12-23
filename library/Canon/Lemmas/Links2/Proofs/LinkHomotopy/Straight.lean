/-
The straight configuration of strands in the cylinder and the official trivial string link.
-/
import Canon.Lemmas.LinkHomotopy.Config

/-!
# The straight configuration and the trivial string link

The straight configuration consists of the vertical segments over given points of the closed disc.
Over points of the open disc it is the configuration of the official trivial string link, and no
string link has a straight configuration over other points.

## Main results

* `ofDisc_trivial`: the configuration of the trivial string link is the straight one.
* `exists_trivial_iff`: the straight configurations that come from a trivial string link are those
  over points of the open disc.
-/

open Set Function
open LinkHomotopy

namespace Published2.Links.Straight

variable {n : ℕ}

/-- Over points of the open disc, the configuration of the trivial string link is the straight
configuration. -/
theorem ofDisc_trivial (p : Fin n ↪ DiscStringLink.openDisc) :
    Config.ofDisc (DiscStringLink.trivial p) =
      Config.straight (DiscStringLink.centres p) (fun i => Metric.ball_subset_closedBall (p i).2)
        (Subtype.val_injective.comp p.injective) :=
  rfl

/-- The straight configuration over points of the closed disc runs along the trivial string link
over points of the open disc exactly when its own points lie in the open disc. -/
theorem exists_trivial_iff (p : Fin n → ℂ) (hp : ∀ i, p i ∈ Metric.closedBall (0 : ℂ) 1)
    (hinj : Injective p) :
    (∃ q : Fin n ↪ DiscStringLink.openDisc, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      (DiscStringLink.trivial q).curve i s = (Config.straight p hp hinj).curve i s) ↔
      ∀ i, p i ∈ Metric.ball (0 : ℂ) 1 := by
  have hc : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (Config.straight p hp hinj).curve i s = (p i, s) :=
    fun i s hs => Config.curve_coe _ i ⟨s, hs⟩
  refine ⟨fun ⟨q, hq⟩ i => ?_, fun h => ⟨⟨fun i => ⟨p i, h i⟩, fun i j e =>
    hinj (congrArg Subtype.val e)⟩, fun i s hs => (hc i s hs).symm⟩⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have e := congrArg Prod.fst ((hq i 0 h0).trans (hc i 0 h0))
  exact (show (q i : ℂ) = p i from e) ▸ (q i).2

end Published2.Links.Straight
