/-
The value of framed links of three-space built from the writhe and the HOMFLY value of the link.
-/
import Canon.Lemmas.Homfly.Writhe.Points
import Canon.Lemmas.Homfly.SkeinModuleEuclidean
import Canon.Lemmas.Homfly.PolynomialExists
import Canon.Homfly.ClosedSkein

/-!
# The value of a framed link of three-space

For units `x`, `v` and an invertible `z` the class of a link in the skein module of three-space is
a unique multiple of the class of the empty link. The value of a framed link is this multiple
times `x v⁻¹` to the power of the writhe; it depends on the isotopy class only.

## Main definitions

* `Homfly.linkValue v hz K`: the multiple.
* `Homfly.planeInvariant x v hz L`: the value of a framed link.

## Main results

* `Homfly.planeInvariant_eq_of_isotopic`: isotopic framed links have the same value.
* `Homfly.planeInvariant_empty`: the value of the empty link is `1`.
-/

noncomputable section

namespace Homfly

open Set
open scoped Manifold ContDiff

variable {R : Type*} [CommRing R] (x v : Rˣ) {z : R}

/-- For invertible `z` a linear form on the skein module of three-space is `1` on the empty
link. -/
theorem exists_linkValue (hz : IsUnit z) :
    ∃ f : SkeinModule.Over (Manifold.Orientation.euclidean 3) R v z →ₗ[R] R,
      f (SkeinModule.Over.mk (Manifold.Orientation.euclidean 3) R v z (Knot.unlink 0)) = 1 := by
  obtain ⟨z', hz'⟩ := hz.exists_right_inv
  obtain ⟨P, hP⟩ := exists_isHomflyPolynomial_of_isUnit v⁻¹ hz
  obtain ⟨b, hb⟩ := SkeinModule.Over.exists_basis_euclidean z' hz' hP
  exact ⟨b.coord 0, by rw [← hb]; simp⟩

/-- The multiple of the class of the empty link that is the class of a link of three-space. -/
def linkValue (hz : IsUnit z) {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : R :=
  (exists_linkValue v hz).choose (SkeinModule.Over.mk (Manifold.Orientation.euclidean 3) R v z K)

/-- The value of the empty link. -/
theorem linkValue_unlink_zero (hz : IsUnit z) : linkValue v hz (Knot.unlink 0) = 1 :=
  (exists_linkValue v hz).choose_spec

/-- Equivalent links have the same value, also when their numbers of components are written
differently. -/
theorem linkValue_eq_of_equivalent (hz : IsUnit z) {m n : ℕ}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hn : m = n)
    (h : (hn ▸ K).Equivalent K') : linkValue v hz K = linkValue v hz K' := by
  subst hn
  rw [linkValue, linkValue, SkeinModule.Over.mk_eq_of_equivalent _ R v z h]

/-- The value of a framed link: `x v⁻¹` to the power of the writhe times the value of its
link. -/
def planeInvariant (hz : IsUnit z) {F : Set ℂ} (L : ClosedLink F) : R :=
  ((x * v⁻¹) ^ L.1.writhe : Rˣ) * linkValue v hz L.2.link

variable (hz : IsUnit z) {F F' : Set ℂ}

/-- Isotopic framed links have the same value. -/
theorem planeInvariant_eq_of_isotopic {L L' : ClosedLink F}
    (h : FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅) L L') :
    planeInvariant x v hz L = planeInvariant x v hz L' := by
  obtain ⟨hn, he⟩ := equivalent_link_of_isotopic h
  rw [planeInvariant, planeInvariant, writhe_eq_of_isotopic h,
    linkValue_eq_of_equivalent v hz hn he]

/-- The value of the empty link is `1`. -/
theorem planeInvariant_empty : planeInvariant x v hz (ClosedLink.empty F) = 1 := by
  have h0 : (ClosedLink.empty F).1.writhe = 0 :=
    Writhe.writhe_eq (Filter.Eventually.of_forall fun ε => by
      simp only [Writhe.bandLinking, ClosedLink.empty, Int.cast_zero, mul_zero]
      rw [Finset.sum_eq_zero fun i _ => i.elim0])
  rw [planeInvariant, h0, zpow_zero, Units.val_one, one_mul]
  exact (linkValue_eq_of_equivalent v hz (K := (ClosedLink.empty F).2.link) (K' := Knot.unlink 0)
    rfl ((Knot.Link.ext fun i => i.elim0 :
      (ClosedLink.empty F).2.link = Knot.unlink 0) ▸ Knot.Link.Equivalent.refl _)).trans
        (linkValue_unlink_zero v hz)

end Homfly
