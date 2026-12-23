/-
The value of framed links of three-space under a change of coefficients.
-/
import Canon.Lemmas.Homfly.PlaneValue.Basic
import Canon.Lemmas.Homfly.QuantumSpecialization

/-!
# The value in the plane under a change of coefficients

The value of a link with a component is its HOMFLY polynomial times `(v⁻¹ - v) z⁻¹`, and HOMFLY
polynomials are unique, so a ring homomorphism carries the value of a framed link to its value for
the images of the parameters.

## Main results

* `Homfly.linkValue_eq_mul_homfly`: the value of a link with a component.
* `Homfly.map_planeInvariant`: the change of coefficients.
-/

noncomputable section

namespace Homfly

open scoped Manifold

variable {R : Type*} [CommRing R] (x v : Rˣ) {z : R} (hz : IsUnit z)

/-- The value of a link with a component is its HOMFLY polynomial times `(v⁻¹ - v) z⁻¹`. -/
theorem linkValue_eq_mul_homfly
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ → R}
    (hP : IsHomflyPolynomial v⁻¹ z P) (k : ℕ)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k.succ) :
    linkValue v hz L =
      P k L.toSphere * ((((v⁻¹ : Rˣ) : R) - (v : R)) * ((hz.unit⁻¹ : Rˣ) : R)) := by
  obtain ⟨e, he⟩ := SkeinModule.Over.exists_linearEquiv_toSphere R v z
  have hu : SkeinModule.Over.mk (Manifold.Orientation.euclidean 3) R v z Knot.unknot =
      ((((v⁻¹ : Rˣ) : R) - (v : R)) * ((hz.unit⁻¹ : Rˣ) : R)) •
        SkeinModule.Over.mk (Manifold.Orientation.euclidean 3) R v z (Knot.unlink 0) := by
    apply e.injective
    rw [map_smul, he, he]
    exact SkeinModule.Over.mk_unknot_eq_smul_mk_empty _ hz.mul_val_inv
  rw [linkValue, SkeinModule.Over.mk_eq_smul_mk_unknot_euclidean hz hP k L, hu, smul_smul,
    map_smul, (exists_linkValue v hz).choose_spec, smul_eq_mul, mul_one]

variable {S : Type*} [CommRing S] (φ : R →+* S) {x' v' : Sˣ} {z' : S} (hz' : IsUnit z')
  (hx : φ (x : R) = (x' : S)) (hv : φ (v : R) = (v' : S)) (hzz : φ z = z')

include hv hzz in
/-- A ring homomorphism carries the value of a link to its value for the images. -/
theorem map_linkValue {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    φ (linkValue v hz L) = linkValue v' hz' L := by
  cases n with
  | zero =>
    rw [show L = Knot.unlink 0 from Knot.Link.ext fun i => i.elim0, linkValue_unlink_zero,
      linkValue_unlink_zero, map_one]
  | succ k =>
    obtain ⟨P, hP⟩ := exists_isHomflyPolynomial_of_isUnit v⁻¹ hz
    have hv' : Units.map (φ : R →* S) v = v' := Units.ext hv
    have hP' := hP.map φ (hzz ▸ hz'.isRegular.left)
    rw [map_inv, hv', hzz] at hP'
    have hinv : φ ((hz.unit⁻¹ : Rˣ) : R) = ((hz'.unit⁻¹ : Sˣ) : S) := by
      refine (Units.inv_eq_of_mul_eq_one_right ?_).symm
      rw [hz'.unit_spec, ← hzz, ← map_mul, hz.mul_val_inv, map_one]
    have hvi : φ ((v⁻¹ : Rˣ) : R) = ((v'⁻¹ : Sˣ) : S) := by
      rw [← hv', ← map_inv]
      rfl
    rw [linkValue_eq_mul_homfly v hz hP, linkValue_eq_mul_homfly v' hz' hP', map_mul, map_mul,
      map_sub, hinv, hvi, hv]

include hx hv hzz in
/-- **A ring homomorphism carries the value of a framed link to its value for the images.** -/
theorem map_planeInvariant {F : Set ℂ} (L : ClosedLink F) :
    φ (planeInvariant x v hz L) = planeInvariant x' v' hz' L := by
  have h : Units.map (φ : R →* S) (x * v⁻¹) = x' * v'⁻¹ := by
    rw [map_mul, map_inv, show Units.map (φ : R →* S) x = x' from Units.ext hx,
      show Units.map (φ : R →* S) v = v' from Units.ext hv]
  rw [planeInvariant, planeInvariant, map_mul, map_linkValue v hz φ hz' hv hzz, ← h, ← map_zpow]
  rfl

end Homfly
