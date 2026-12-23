/-
The shift to renormalized degrees under a change of the orientations of a framed link.
-/
import Canon.FoamCategories.Kirby.ColouredHomology
import Canon.Lemmas.Knot.LinkingNumber

/-!
# Orientations and the shift to renormalized degrees

A framed link read with some components reversed has the linking matrix conjugated by the signs
of the components, so the class `x` of a cable is read there as the class of the signed numbers.
The shift `FoamCat.KirbyColour.orientationShift` follows the cable: it is a function of the framed
link without labels and orientations.  Between two orientations of the components it changes by
half the difference of the two framing numbers.

## Main results

* `KhovanovStudies.KirbyShift.linkingMatrix_reorient`: the conjugated linking matrix.
* `KhovanovStudies.KirbyShift.orientationShift_reorient`: the shift of a reoriented link.
* `KhovanovStudies.KirbyShift.exists_orientationShift_eq`: the shift of isotopic framed links.
* `KhovanovStudies.KirbyShift.orientationShift_sub_orientationShift`: the change between two
  orientations.
* `KhovanovStudies.KirbyShift.exists_orientationShift_sub_eq`: it is integral within a parity class.
-/

noncomputable section

open scoped Manifold ContDiff Matrix
open FoamCat.KirbyColour

namespace KhovanovStudies.KirbyShift

variable {n : ℕ}

/-- The sign of a component that may be reversed. -/
def sign (b : Bool) : ℤ := bif b then -1 else 1

theorem sign_mul_self (b : Bool) : sign b * sign b = 1 := by
  cases b <;> rfl

/-- The linking matrix of a reoriented link is conjugated by the signs of the components. -/
theorem linkingMatrix_reorient
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (f : Fin n → ℤ)
    (ε : Fin n → Bool) (i j : Fin n) :
    (L.reorient ε).linkingMatrix f i j = sign (ε i) * sign (ε j) * L.linkingMatrix f i j := by
  rcases eq_or_ne i j with rfl | h
  · simp [Knot.Link.linkingMatrix, sign_mul_self]
  · simp [Knot.Link.linkingMatrix, h, Knot.Link.sphereLinkingNumber_reorient, sign]

/-- **Reversing components.**  The class `x` of the reoriented link is the signed class of the
link, and the two have one shift. -/
theorem orientationShift_reorient
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (ε : Fin n → Bool) (x : Fin n → ℤ) :
    orientationShift ⟨L.toLink.reorient ε, L.framing⟩ x =
      orientationShift L fun i => sign (ε i) * x i := by
  have hw : x ⬝ᵥ ((L.toLink.reorient ε).linkingMatrix L.framing *ᵥ x) =
      (fun i => sign (ε i) * x i) ⬝ᵥ
        (L.toLink.linkingMatrix L.framing *ᵥ fun i => sign (ε i) * x i) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, linkingMatrix_reorient]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [orientationShift, hw]

/-- **The shift of isotopic framed links**: along the bijection of the components and with their
reversals, every class keeps its shift. -/
theorem exists_orientationShift_eq
    {L L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : L.IsotopicB L') :
    ∃ (e : Equiv.Perm (Fin n)) (ε : Fin n → Bool), ∀ x : Fin n → ℤ,
      orientationShift L' x =
        orientationShift L fun i => sign (ε (e.symm i)) * x (e.symm i) := by
  obtain ⟨e, ε, hi, hf⟩ := h
  refine ⟨e, ε, fun x => ?_⟩
  have hM : ∀ i j, L'.toLink.linkingMatrix L'.framing i j =
      sign (ε i) * sign (ε j) * L.toLink.linkingMatrix L.framing (e i) (e j) := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · simp [Knot.Link.linkingMatrix, sign_mul_self, hf]
    · simp [Knot.Link.linkingMatrix, hij, ← hi.sphereLinkingNumber_eq i j,
        Knot.Link.sphereLinkingNumber_reorient, Knot.Link.sphereLinkingNumber_sublink, sign]
  have hw : x ⬝ᵥ (L'.toLink.linkingMatrix L'.framing *ᵥ x) =
      (fun i => sign (ε (e.symm i)) * x (e.symm i)) ⬝ᵥ
        (L.toLink.linkingMatrix L.framing *ᵥ fun i => sign (ε (e.symm i)) * x (e.symm i)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, hM]
    refine Fintype.sum_equiv e _ _ fun i => ?_
    refine Fintype.sum_equiv e _ _ fun j => ?_
    simp only [Equiv.symm_apply_apply]
    ring
  simp only [orientationShift, hw]

/-- **The change between two orientations.**  With `x` read in the orientations of `L` and again
with the components in `ε` reversed, the shifts differ by half the difference of the framing
numbers `w` and `w'`, raising `h` and lowering `q`. -/
theorem orientationShift_sub_orientationShift
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (ε : Fin n → Bool) (x : Fin n → ℤ) :
    let w : ℤ := x ⬝ᵥ (L.toLink.linkingMatrix L.framing *ᵥ x)
    let w' : ℤ := x ⬝ᵥ ((L.toLink.reorient ε).linkingMatrix L.framing *ᵥ x)
    orientationShift L x - orientationShift ⟨L.toLink.reorient ε, L.framing⟩ x =
      ((((w - w' : ℤ) : ℚ) / 2), -(((w - w' : ℤ) : ℚ) / 2)) := by
  intro w w'
  refine Prod.ext ?_ ?_ <;>
    simp only [orientationShift, w, w', Prod.fst_sub, Prod.snd_sub] <;> push_cast <;> ring

/-- **Within a parity class the change is integral**, so a renormalized bidegree lies over
bidegrees of integers for all orientations of the cables of that class or for none. -/
theorem exists_orientationShift_sub_eq
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (ε : Fin n → Bool) (x : Fin n → ℤ) :
    ∃ d : ℤ, orientationShift L x - orientationShift ⟨L.toLink.reorient ε, L.framing⟩ x =
      ((d : ℚ), -(d : ℚ)) := by
  have h : (2 : ℤ) ∣ x ⬝ᵥ (L.toLink.linkingMatrix L.framing *ᵥ x) -
      x ⬝ᵥ ((L.toLink.reorient ε).linkingMatrix L.framing *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib,
      linkingMatrix_reorient]
    refine Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ => ?_
    cases ε i <;> cases ε j <;> simp [sign] <;>
      exact ⟨x i * (L.toLink.linkingMatrix L.framing i j * x j), by ring⟩
  obtain ⟨d, hd⟩ := h
  refine ⟨d, ?_⟩
  have := orientationShift_sub_orientationShift L ε x
  simp only at this
  rw [this, hd]
  refine Prod.ext ?_ ?_ <;> push_cast <;> ring

end KhovanovStudies.KirbyShift

end
