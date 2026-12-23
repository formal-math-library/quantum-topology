/-
The half-plane charts of the deformed discs of a gluing setting.
-/
import Canon.Lemmas.Kleinian.Gluing.DiscImage
import Canon.Lemmas.Kleinian.Gluing.FixedPointSolution

/-!
# Charts of the deformed discs

A deformation carries a disc of its group to a quasidisc, so this has a chart on the upper half
plane.  The disc in the deformed plane depends only on the class of the deformation, and the map
between two deformations carries one to the other.

## Main definitions

* `Kleinian.Gluing.Setup.discChart`: the chosen chart of a deformed disc.

## Main results

* `Kleinian.Gluing.Setup.discImage_congr`: the deformed disc of equivalent deformations.
* `Kleinian.Gluing.Setup.image_discImage`: the map between two deformations.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint
open MeasurableRiemann Kleinian.Deformation Kleinian.Teichmueller

namespace Kleinian.Gluing.Setup

variable {I J : Type*} {S : Setup I J} {A : Frame} {i : I} {j : J}

/-- The deformed disc is the image of the disc by the deformation. -/
theorem discImage_eq_image (j : J) (z : Deformation A) :
    S.discImage j z = z.map '' (((↑) : ℂ → OnePoint ℂ) ⁻¹' S.translate j 1) := by
  ext w
  constructor
  · rintro ⟨u, hu, he⟩
    induction u using OnePoint.rec with
    | infty => exact absurd he (OnePoint.coe_ne_infty w).symm
    | coe v => exact ⟨v, hu, OnePoint.coe_injective (by rw [← onePointCongr_coe, he])⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, onePointCongr_coe _ _⟩

/-- **The map between two deformations** carries one deformed disc to the other. -/
theorem image_discImage (j : J) (z z' : Deformation A) :
    (z.map.symm.trans z'.map) '' S.discImage j z = S.discImage j z' := by
  rw [discImage_eq_image, discImage_eq_image, image_image]
  simp

/-- **Equivalent deformations** have one deformed disc. -/
theorem discImage_congr (hS : S.IsValid) (hj : S.piece j = i) {z z' : Deformation (S.frame i)}
    (h : z ≈ z') : S.discImage j z = S.discImage j z' := by
  obtain rfl := hj
  obtain ⟨y, c, hc⟩ := exists_transported (hS.carries j) z
  obtain ⟨y', c', hc'⟩ := exists_transported (hS.carries j) z'
  have hyy : y ≈ y' := Transported.equiv (hS.carries j) h ⟨c, hc⟩ ⟨c', hc'⟩
  obtain rfl : c = c' := by
    have key : ∀ u ∈ (S.frame (S.piece j)).boundary,
        sphereMoebius c (z.map.onePointCongr u) = sphereMoebius c' (z.map.onePointCongr u) := by
      intro u hu
      rw [← hc, hyy (((hS.carries j).mem_boundary u).2 hu), hc', h hu]
    refine eq_of_three ?_ ?_ (key ∞ (S.frame _).infty_mem)
    · simpa [onePointCongr_coe, z.map_zero] using key _ (S.frame _).zero_mem
    · simpa [onePointCongr_coe, z.map_one] using key _ (S.frame _).one_mem
  have key : ∀ (x : Deformation (S.frame (S.piece j))) (w : Deformation (S.side j)),
      (∀ u, w.map.onePointCongr (sphereMoebius (S.chart j) u) =
        sphereMoebius c (x.map.onePointCongr u)) →
      x.map.onePointCongr '' S.translate j 1 =
        (fun p => sphereMoebius c⁻¹ p) '' ((↑) '' (w.map '' S.disc j)) := by
    intro x w hw
    have e : ((↑) '' (w.map '' S.disc j) : Set (OnePoint ℂ)) =
        w.map.onePointCongr '' ((fun u => sphereMoebius (S.chart j) u) '' S.translate j 1) := by
      rw [translate, mul_one, image_preimage_eq _ (sphereMoebius _).surjective]
      simp only [image_image]
      exact image_congr fun v _ => (onePointCongr_coe _ _).symm
    rw [e]
    simp only [image_image, hw, map_inv, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  simp only [discImage, key z y hc, key z' y' hc', hS.image_disc_congr j hyy]

variable (hS : S.IsValid) (hQ : ∀ j, Nonempty (QuasidiscChart (S.disc j)))

include hS hQ in
/-- A deformed disc is a quasidisc. -/
theorem nonempty_quasidiscChart_discImage (j : J) (z : Deformation (S.frame (S.piece j))) :
    Nonempty (QuasidiscChart (S.discImage j z)) := by
  obtain ⟨c⟩ := hQ j
  obtain ⟨hden, he⟩ := preimage_translate hS (one_mem _)
  obtain ⟨c'⟩ := c.nonempty_moebiusMap_image hden
  obtain ⟨d, hd, hz⟩ := z.exists_bound
  rw [discImage_eq_image, he]
  exact c'.nonempty_image (tanh_nonneg hd) (Real.tanh_lt_one d) hz

/-- The chosen chart of a deformed disc. -/
def discChart (j : J) (z : Deformation (S.frame (S.piece j))) :
    QuasidiscChart (S.discImage j z) :=
  (nonempty_quasidiscChart_discImage hS hQ j z).some

end Kleinian.Gluing.Setup
