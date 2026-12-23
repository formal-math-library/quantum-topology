/-
Isometries keep what is asked of the chords of a link.
-/
import Canon.KnotContact.LinkChord
import Canon.Lemmas.Knot.LinearIsotopy
import Canon.Lemmas.KnotContact.MorseChords
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Basic
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.Discs

/-!
# Images of links under isometries

An isometry between two knots carries a point off the first one to a point off the second one.  The
chords of the two links are nondegenerate together, and on simple lines together.  So there are
almost complex structures that are regular for a knot and for its images.

## Main definitions

* `KnotContact.KnotIsometry.flip K`: the reflection that changes the sign of the second coordinate,
  to the reflected knot with the reversed parameter.

## Main results

* `KnotContact.KnotIsometry.hasMorseLinkChords`, `KnotContact.KnotIsometry.hasSimpleLines`.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact

namespace KnotIsometry

variable {K K' : SpaceKnot} (σ : KnotIsometry K K') {p : Space}

/-- Every parameter of the image belongs to one of the knot. -/
theorem exists_parameter (s : ℝ) : ∃ t, s = σ.slope * t + σ.shift :=
  ⟨σ.slope * (s - σ.shift), by rw [← mul_assoc, σ.slope_mul_slope]; ring⟩

include σ in
/-- The image of a knot in a ball about the origin lies there, too. -/
theorem norm_knot_lt {R : ℝ} (h : ∀ s, ‖K 0 s‖ < R) (s : ℝ) : ‖K' 0 s‖ < R := by
  obtain ⟨t, rfl⟩ := σ.exists_parameter s
  rw [← σ.map_knot, σ.map.norm_map]
  exact h t

/-- **Nondegenerate chords** are carried to nondegenerate chords, also for a point off the knot. -/
theorem hasMorseLinkChords (h : HasMorseLinkChords K p) :
    HasMorseLinkChords K' (σ.map p) where
  notMem s hs := by
    obtain ⟨t, rfl⟩ := σ.exists_parameter s
    exact h.notMem t (σ.map.injective ((σ.map_knot t).trans hs))
  pure c := by
    obtain ⟨c, rfl⟩ := σ.bijective_chord.2 c
    rw [hessian_chord]
    exact h.pure c
  mixed s hs := by
    obtain ⟨t, rfl⟩ := σ.exists_parameter s
    obtain ⟨h1, h2⟩ := σ.deriv_parameter_map (q := K 0 t) ⟨t, rfl⟩
    have h3 : deriv (K' 0) (σ.slope * t + σ.shift) = (σ.slope : ℝ) • σ.map (deriv (K 0) t) := by
      rw [σ.map_deriv, smul_smul, σ.slope_mul_slope, one_smul]
    rw [h3, ← σ.map_knot, ← map_sub, real_inner_smul_right, σ.map.inner_map_map] at hs
    have h4 := h.mixed t ((mul_eq_zero.1 hs).resolve_left σ.slope.ne_zero)
    rw [← σ.map_knot, footHessian, h1, h2, ← map_sub, σ.map.inner_map_map, real_inner_smul_left,
      real_inner_smul_right, σ.map.inner_map_map, ← mul_assoc, σ.slope_mul_slope, one_mul]
    exact h4

/-- **Simple lines** are carried to simple lines. -/
theorem hasSimpleLines (h : HasSimpleLines (unitConormal K ∪ unitFibre p)) :
    HasSimpleLines (unitConormal K' ∪ unitFibre (σ.map p)) := by
  have h1 {x : Phase} : σ.lift x ∈ unitConormal K' ∪ unitFibre (σ.map p) →
      x ∈ unitConormal K ∪ unitFibre p := by
    rintro (hx | ⟨hx, hx'⟩)
    · exact .inl (by simpa [symm_lift] using σ.symm.lift_mem_unitConormal hx)
    · exact .inr ⟨σ.map.injective hx, (σ.map.norm_map x.2).symm.trans hx'⟩
  have h2 (t : ℝ) (x : Phase) : reebFlow t (σ.lift x) = σ.lift (reebFlow t x) := by
    simp [reebFlow, lift_apply]
  intro x hx s t hs ht hxs hxt
  obtain ⟨x, rfl⟩ := σ.lift.surjective x
  rw [h2] at hxs hxt
  exact h x (h1 hx) s t hs ht (h1 hxs) (h1 hxt)

end KnotIsometry

/-- The reflection that changes the sign of the second coordinate. -/
def axisFlip : Space ≃ₗᵢ[ℝ] Space :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i => if i = 1 then .neg ℝ else .refl ℝ ℝ

theorem axisFlip_apply (v : Space) : axisFlip v = !₂[v 0, -v 1, v 2] := by
  ext i
  fin_cases i <;> simp [axisFlip]

/-- The isometry from a knot to the reflected knot with the reversed parameter. -/
def KnotIsometry.flip (K : SpaceKnot) :
    KnotIsometry K (K.mapEquiv axisFlip.toContinuousLinearEquiv).reverse where
  map := axisFlip
  sign := -1
  sign_mul_self := by simp
  map_cross v w := by
    ext i
    fin_cases i <;> simp [axisFlip_apply, cross, crossProduct] <;> ring
  slope := -1
  slope_mul_self := by simp
  shift := 0
  map_knot s := by
    simp [Knot.Link.reverse, Knot.Link.reorient, Knot.Link.flip]

end KnotContact

end
