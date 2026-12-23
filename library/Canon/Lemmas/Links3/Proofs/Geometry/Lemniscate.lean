/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Braid.Homological.Conf.Lemniscate
import Canon.Published3.Geometry.GeronoLemniscate

/-!
# The figure eight around two punctures as a lemniscate of Gerono

The homological proof of the faithfulness of braid representations runs round two punctures along a
figure eight.  It is the published lemniscate of Gerono, run through below the axis first.

## Main results

* `Published3.Links.lemniscateCurve_eq_geronoLemniscate`: the two curves are equal, the height
  taken with the opposite sign.
-/

namespace Published3.Links

/-- The figure eight of the proof with node `m`, half width `w` and height `h` is the published
lemniscate with the same node and half width and with the height `-h`. -/
theorem lemniscateCurve_eq_geronoLemniscate (m w h : ℝ) :
    Braid.Lemniscate.curve m w h = geronoLemniscate m w (-h) := by
  funext t
  apply Complex.ext
  · simp [Braid.Lemniscate.curve, geronoLemniscate]
  · simp [Braid.Lemniscate.curve, geronoLemniscate]

end Published3.Links
