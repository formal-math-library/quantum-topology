/-
The closed band through a small new handle, seen in the box round the given handle.
-/
import Canon.Lemmas.FurtherNotions.KirbySlide.Flap
import Canon.Lemmas.FurtherNotions.KirbySlide.NearbyPair

/-!
# The band through two handles in a box

The cable through a 1-handle is a box, and the closed band that joins the handle to a small new one
runs through this box once.

## Main statements

* `Region.IsCable.isBox`
* `Region.IsPlugged.isThrough`
-/

open Set Function Metric Skein FurtherNotions.KirbySlide
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.Region

variable {R : Region} {J : Set ℝ} {r h : ℝ}

/-- A box consists of points of the cable. -/
theorem box_subset (J : Set ℝ) (r h : ℝ) : box J r h ⊆ univ ×ˢ Ioo (-h) h :=
  prod_mono_left (subset_univ _)

/-- The chart along a cable of all directions parametrises boxes. -/
theorem IsCable.isBox {l : ℝ} {ℓ : Bool → (ℝ × ℝ) × ℝ → Space} (hℓ : R.IsCable univ l h ℓ)
    (x₀ : R.Front) (hJ : IsOpen J) (hJ' : J.OrdConnected) : IsBox (R.cableChart x₀ ℓ) J r h where
  isOpen := hJ
  ordConnected := hJ'
  isLocalDiffeomorphAt _ hp := hℓ.isLocalDiffeomorphAt_cableChart x₀ (box_subset J r h hp)
  injOn := (hℓ.injOn_cableChart x₀).mono (box_subset J r h)

/-- The closed band through a standard handle and a small new one runs once through the box. -/
theorem IsPlugged.isThrough {i : ℕ} {Z σ d T ε e : ℝ} (hR : R.IsPlugged i Z σ d T ε e)
    (x₀ : R.Front) (hc : R.IsCable univ 1 h fun b q => standardFoot i Z b (radialPoint σ q))
    (hT : h < T) (hd : d ∈ J) (hr : ε / 2 < r) :
    IsThrough (R.cableChart x₀ fun b q => standardFoot i Z b (radialPoint σ q)) J r h d (ε / 2)
      (2 * T) (R.gluedBand x₀ (plugStrip i Z σ d T ε)) where
  isBandFamily := hR.isStripPair.isBandFamily
  mem := hd
  width_pos := half_pos hR.pos
  width_lt := hr
  pos := hc.pos.trans_le hc.le
  two_mul_lt := by linarith
  eq _ _ hs ht := hR.gluedBand_eq_cableChart x₀ hc hT.le hs ht
  exists_int _ _ _ hk := hR.exists_abs_lt_of_mem x₀ hc hT.le
    (image_mono (box_subset J r h) hk)

end FurtherNotions.RelativeHandlebody.Region

end
