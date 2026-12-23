/-
A homeomorphism of a disc with holes which keeps the legs of a star is isotopic to the identity.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.AxisGaps
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.RowStar
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.StarCell

/-!
# The Alexander method for stars

A star in the lower half of a standard disc with holes joins a point to the lowest points of all
circles.  A homeomorphism which moves only points of the open disc with holes and keeps every leg of
the star is isotopic to the identity there.

## Main result

* `FurtherTheorems.MaximalMarkings.IsLowerStar.isotopicThrough_one`
-/

open Metric Set Surface.Planar

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {R : ℝ} {a : Finset ℂ} {A : ℂ → Set ℂ} {p : ℂ}

/-- **The Alexander method for a star below the axis.** -/
theorem IsLowerStar.isotopicThrough_of_im_neg (h : IsRowDisc R a) (hA : IsLowerStar R a A p)
    {u : ℂ ≃ₜ ℂ} (hu : ∀ z ∉ openHoledDisc R a, u z = z) (huA : ∀ v ∈ vertices R a, u '' A v = A v)
    (hi : ∀ v ∈ vertices R a, ∀ z ∈ A v, z.im < 0) :
    Homeomorph.IsotopicThrough (Homeomorph.fixing (openHoledDisc R a)ᶜ) u 1 := by
  set J := holedDisc R a ∩ {z : ℂ | z.im = 0}
  have hJ : IsClosed J := (BordismPresentation.isCompact_holedDisc R a).isClosed.inter
    (isClosed_eq Complex.continuous_im continuous_const)
  have hJA : ∀ v ∈ vertices R a, Disjoint J (A v) := fun v hv =>
    disjoint_left.2 fun z hz hz' => (hi v hv z hz').ne hz.2
  obtain ⟨T, hT, hTb, hTs⟩ := hA.exists_cell h (hJ.union (u.isClosedMap J hJ)) fun v hv =>
    disjoint_union_left.2 ⟨hJA v hv, by
      simpa only [huA v hv] using (disjoint_image_iff u.injective).2 (hJA v hv)⟩
  have hJx : ∀ x : ℝ, (x : ℂ) ∈ holedDisc R a → (x : ℂ) ∈ J := fun x hx => ⟨hx, Complex.ofReal_im x⟩
  refine h.isotopicThrough_of_cell hu hT (fun x hx => ?_) fun x hx => hTs ⟨Or.inl (hJx x hx.1), hx⟩
  have hxJ := hJx x (BordismPresentation.openHoledDisc_subset R a hx)
  refine ⟨hTb ⟨Or.inl hxJ, hx⟩, hTb ⟨Or.inr (mem_image_of_mem u hxJ), ?_⟩⟩
  by_contra hn
  exact hn (by rwa [u.injective (hu _ hn)])

/-- **The Alexander method in a disc with holes.**  A homeomorphism which moves only points of a
disc with a row of holes and keeps the legs of a star in the lower half is isotopic to the identity
in this disc. -/
theorem IsLowerStar.isotopicThrough_one (h : IsRowDisc R a) (hA : IsLowerStar R a A p) {u : ℂ ≃ₜ ℂ}
    (hu : ∀ z ∉ openHoledDisc R a, u z = z) (huA : ∀ v ∈ vertices R a, u '' A v = A v) :
    Homeomorph.IsotopicThrough (Homeomorph.fixing (openHoledDisc R a)ᶜ) u 1 := by
  have hR := h.half_lt
  set v₀ : ℂ := ⟨0, -(R + 1 / 2) / 2⟩
  have hv₀ : ‖v₀‖ < R := by
    have : ‖v₀‖ = |v₀.im| := Complex.abs_im_eq_norm.2 rfl |>.symm
    rw [this, abs_lt]
    constructor <;> simp only [v₀] <;> linarith
  have hv₀i : v₀.im < -1 / 2 := by simp only [v₀]; linarith
  obtain ⟨w, hw, hwA⟩ := hA.exists_isotopicThrough h (h.isLowerStar hv₀ hv₀i)
  have hwm := hw.mem_left
  have := (h.isLowerStar hv₀ hv₀i).isotopicThrough_of_im_neg h (u := w * u * w⁻¹) (fun z hz => ?_)
    (fun v hv => ?_) fun v hv => ?_
  · simpa [mul_assoc] using this.conj (inv_mem hwm)
  · exact mul_mem (mul_mem hwm hu) (inv_mem hwm) z hz
  · rw [← hwA v hv]
    nth_rw 2 [← huA v hv]
    simp [image_image]
  · have hvi : v.im < 0 := by
      rcases hv with rfl | ⟨b, hb, rfl⟩
      · simp; linarith
      · simp [(h.mem b hb).1]
    exact fun z hz => (convex_halfSpace_im_lt 0).segment_subset (by
      show v₀.im < 0
      linarith) hvi hz

end FurtherTheorems.MaximalMarkings
