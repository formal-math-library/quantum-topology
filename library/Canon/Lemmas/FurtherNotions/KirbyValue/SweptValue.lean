/-
The value of a relative 2-handlebody and the bands that sweep out its framed link.
-/
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.SameBands
import Canon.Lemmas.FurtherNotions.KirbySlide.FrontOrientation
import Canon.Lemmas.FurtherNotions.KirbyValue.Directions
import Canon.Lemmas.FurtherNotions.KirbyValue.LinkValue

/-!
# The value and the choice of the bands

The value of band germs in the front boundary of 1-handles does not depend on their order and on the
directions of their cores.  So the value of a relative 2-handlebody is the value of every family of
bands that sweeps out its framed link.

## Main results

* `FurtherNotions.RelativeHandlebody.Position.HasVal.turn`: another order and other directions.
* `FurtherNotions.RelativeHandlebody.Handlebody.HasVal.of_isSweptBy`: the value of all such families.
-/

open Set Skein
open scoped Manifold

noncomputable section

namespace FurtherNotions.RelativeHandlebody

open KirbyIsotopy

variable {s t m n : ℕ} {a : Combination s t}

/-- **The value does not depend on the order and the directions** of the band germs. -/
theorem Position.HasVal.turn {x : Position s t m} (h : x.HasVal a) {κ : Fin n → ℝ}
    (e : Fin n ≃ Fin m) (hκ : ∀ i, κ i = 1 ∨ κ i = -1) : (x.turn e hκ).HasVal a := by
  obtain ⟨y, c, hxy, hy, ha⟩ := h
  refine ⟨y.turn e hκ, c, eqvGen_turn hxy e hκ, hy.turn e hκ, ?_⟩
  have h1 := (OneHandlebody.HasValue.turn ha hy.isStraightUp.1 hy.isUpright
    fun j => hκ (e.symm j)).reorder e
  simp only [e.symm_apply_apply] at h1
  exact h1

/-- **The value of a relative 2-handlebody** is that of all bands that sweep out its framed link. -/
theorem Handlebody.HasVal.of_isSweptBy {W : Handlebody s t} (ha : W.HasVal a)
    {g : Fin n → ℝ × ℝ → W.region.Front} (hg : W.IsSweptBy g) : hg.position.HasVal a := by
  obtain ⟨m, g', hg', ha⟩ := ha
  obtain ⟨o, -⟩ := W.region.exists_orientation (stdOrthonormalBasis ℝ Space).toBasis.orientation
  obtain ⟨e, κ, hκ, h⟩ := exists_germIsotopic_of_bandSet_eq o (by simp) hg.isBandFamily
    hg'.isBandFamily (hg.link_eq.symm.trans hg'.link_eq)
  exact (ha.turn e hκ).of_eqvGen (.rel _ _ (.germ _ _ h.symm))

end FurtherNotions.RelativeHandlebody

end
