/-
The truncated tetrahedron with dihedral angles zero in Klein coordinates.
-/
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Minkowski
import Canon.Lemmas.Links2.KleinOctahedron
import Canon.Lemmas.Links3.Hyperbolic.OctahedronExample

/-!
# The truncated tetrahedron with dihedral angles zero

The truncated tetrahedron `Published3.octahedronExample` of hyperbolic space has the dihedral angles
zero.  In Klein coordinates it is the octahedron `|k₀| + |k₁| + |k₂| ≤ 1`, whose faces are its faces
and truncation faces.

## Main results

* `Published2.KleinOctahedron.angles_octahedronExample`: its dihedral angles.
* `Published2.KleinOctahedron.exampleCoord`: its points in barycentric coordinates.
* `Published2.KleinOctahedron.exampleHomeomorph`: it is homeomorphic to the Euclidean truncated
  tetrahedron without its edges, with the same faces and truncation faces.
-/

open Hyperbolic.IsBorromeanStructure Published3 Topology
open FundamentalShadowLink (octBelow)
open UpperHalfSpace (toMinkowski minkowskiPairing)

noncomputable section

namespace Published2.KleinOctahedron

/-- The dihedral angles are zero. -/
theorem angles_octahedronExample :
    octahedronExample.angles = fun _ => 0 := by
  funext i
  fin_cases i <;>
    simp [UpperHalfSpace.TruncatedTetrahedron.angles,
      UpperHalfSpace.TruncatedTetrahedron.dihedralAngle, minkowskiPairing, octahedronExample,
      octahedronNormal] <;> norm_num

/-- The two models of the upper half-space, with the coordinates `(x, y, t)` and `(x + i y, t)`. -/
def halfSpaceHomeomorph : UpperHalfSpace ≃ₜ Hyperbolic.UpperHalfSpace where
  toEquiv := UpperHalfSpace.toCoord.toEquiv
  continuous_toFun := by
    have hi (i : Fin 3) : Continuous fun p : UpperHalfSpace => p.1 i :=
      (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) => v i).comp continuous_induced_dom
    exact Continuous.subtype_mk ((Complex.equivRealProdCLM.symm.continuous.comp
      ((hi 0).prodMk (hi 1))).prodMk (hi 2)) _
  continuous_invFun := by
    refine continuous_induced_rng.2 ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    have hz : Continuous fun q : Hyperbolic.UpperHalfSpace => q.z :=
      continuous_fst.comp continuous_subtype_val
    fin_cases i
    exacts [Complex.continuous_re.comp hz, Complex.continuous_im.comp hz,
      continuous_snd.comp continuous_subtype_val]

/-- The Klein coordinates of a point in terms of its vector in Minkowski space. -/
theorem kleinCoord_halfSpaceHomeomorph (p : UpperHalfSpace) (j : Fin 3) :
    toMinkowski p 0 * kleinCoord (halfSpaceHomeomorph p) j = toMinkowski p j.succ := by
  have h := p.height_pos
  have h0 : 0 < p.1 0 * p.1 0 + p.1 1 * p.1 1 + p.1 2 ^ 2 + 1 := by
    nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)]
  change _ * kleinCoord (UpperHalfSpace.toCoord p) j = _
  fin_cases j <;>
    simp [kleinCoord, toMinkowski, UpperHalfSpace.toCoord_z, UpperHalfSpace.toCoord_t,
      Complex.normSq_apply] <;> field_simp

/-- The products with the normals of the faces. -/
theorem minkowskiPairing_normal (p : UpperHalfSpace) (i : Fin 4) :
    minkowskiPairing (toMinkowski p) (octahedronExample.normal i) = toMinkowski p 0 *
      (1 - ∑ j, ((corner i j : ℤ) : ℝ) * kleinCoord (halfSpaceHomeomorph p) j) := by
  have h (j : Fin 3) := (kleinCoord_halfSpaceHomeomorph p j).symm
  have h1 : toMinkowski p 1 = _ := h 0
  have h2 : toMinkowski p 2 = _ := h 1
  have h3 : toMinkowski p 3 = _ := h 2
  simp only [minkowskiPairing, h1, h2, h3]
  fin_cases i <;> simp [octahedronExample, octahedronNormal, corner, Fin.sum_univ_three] <;> ring

/-- The products with the normals of the truncation faces. -/
theorem minkowskiPairing_vertex (p : UpperHalfSpace) (i : Fin 4) :
    minkowskiPairing (toMinkowski p) (octahedronExample.vertex i) = toMinkowski p 0 *
      (1 + ∑ j, ((corner i j : ℤ) : ℝ) * kleinCoord (halfSpaceHomeomorph p) j) := by
  have h (j : Fin 3) := (kleinCoord_halfSpaceHomeomorph p j).symm
  have h1 : toMinkowski p 1 = _ := h 0
  have h2 : toMinkowski p 2 = _ := h 1
  have h3 : toMinkowski p 3 = _ := h 2
  simp only [minkowskiPairing, h1, h2, h3]
  fin_cases i <;> simp [octahedronExample, corner, Fin.sum_univ_three] <;> ring

/-- The truncated tetrahedron is the octahedron. -/
theorem mem_toSet_iff (p : UpperHalfSpace) :
    p ∈ octahedronExample.toSet ↔ halfSpaceHomeomorph p ∈ idealOctahedron := by
  have h0 := UpperHalfSpace.toMinkowski_zero_pos p
  change (∀ i, _ ∧ _) ↔ ∑ j, |_| ≤ (1 : ℝ)
  simp only [minkowskiPairing_normal, minkowskiPairing_vertex, mul_nonneg_iff_of_pos_left h0]
  generalize kleinCoord (halfSpaceHomeomorph p) = k
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Fin.sum_univ_three]
  simp [corner]
  constructor
  · intro h
    rcases abs_choice (k 0) with e1 | e1 <;> rcases abs_choice (k 1) with e2 | e2 <;>
      rcases abs_choice (k 2) with e3 | e3 <;> rw [e1, e2, e3] <;> linarith
  · intro h
    have := le_abs_self (k 0); have := neg_le_abs (k 0)
    have := le_abs_self (k 1); have := neg_le_abs (k 1)
    have := le_abs_self (k 2); have := neg_le_abs (k 2)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The truncated tetrahedron in Klein coordinates. -/
def exampleKlein : ↥octahedronExample.toSet ≃ₜ ↥kleinOctahedron :=
  (halfSpaceHomeomorph.subtype mem_toSet_iff).trans kleinHomeomorph

/-- The reflection of the octahedron in its centre. -/
def negKlein : ↥kleinOctahedron ≃ₜ ↥kleinOctahedron :=
  (Homeomorph.neg (Fin 3 → ℝ)).subtype fun k => by simp [kleinOctahedron]

/-- **The truncated tetrahedron with dihedral angles zero in barycentric coordinates.** -/
def exampleCoord : ↥octahedronExample.toSet ≃ₜ ↥(octBelow 1) :=
  (exampleKlein.trans negKlein).trans (kleinHomeomorph.symm.trans octahedronCoord)

/-- The barycentric coordinates of a point in terms of its Klein coordinates. -/
theorem exampleCoord_apply (x : ↥octahedronExample.toSet) (i : Fin 4) : (exampleCoord x).1 i =
    (1 - ∑ j, ((corner i j : ℤ) : ℝ) * kleinCoord (halfSpaceHomeomorph x) j) / 4 := by
  change weights (kleinHomeomorph (kleinHomeomorph.symm (negKlein (exampleKlein x)))).1 i = _
  rw [kleinHomeomorph.apply_symm_apply]
  change (1 + ∑ j, ((corner i j : ℤ) : ℝ) * -kleinCoord (halfSpaceHomeomorph x) j) / 4 = _
  simp [sub_eq_add_neg]

/-- A barycentric coordinate is zero on a face. -/
theorem exampleCoord_eq_zero_iff (x : ↥octahedronExample.toSet) (i : Fin 4) :
    (exampleCoord x).1 i = 0 ↔ x.1 ∈ octahedronExample.face i := by
  change _ ↔ _ ∧ minkowskiPairing _ _ = 0
  rw [exampleCoord_apply, and_iff_right x.2, minkowskiPairing_normal,
    mul_eq_zero_iff_left (UpperHalfSpace.toMinkowski_zero_pos _).ne', div_eq_zero_iff]
  simp

/-- It is a half on a truncation face. -/
theorem exampleCoord_eq_half_iff (x : ↥octahedronExample.toSet) (i : Fin 4) :
    (exampleCoord x).1 i = 1 / 2 ↔ x.1 ∈ octahedronExample.truncationFace i := by
  change _ ↔ _ ∧ minkowskiPairing _ _ = 0
  rw [exampleCoord_apply, and_iff_right x.2, minkowskiPairing_vertex,
    mul_eq_zero_iff_left (UpperHalfSpace.toMinkowski_zero_pos _).ne']
  constructor <;> intro h <;> linarith

/-! ### The truncated tetrahedron without its edges -/

open ShadowBlock

/-- The hyperbolic truncated tetrahedron with dihedral angles zero and the Euclidean one without its
edges are homeomorphic. -/
def exampleHomeomorph : ↥octahedronExample.toSet ≃ₜ openPiece :=
  (exampleCoord.trans octahedronCoord.symm).trans octahedronHomeomorph

/-- The coordinates of the point of the octahedron between them. -/
theorem octahedronCoord_exampleCoord (x : ↥octahedronExample.toSet) :
    octahedronCoord ((exampleCoord.trans octahedronCoord.symm) x) = exampleCoord x :=
  octahedronCoord.apply_symm_apply _

/-- The faces go to the faces. -/
theorem exampleHomeomorph_mem_hexagon_iff (x : ↥octahedronExample.toSet) (i : Fin 4) :
    (exampleHomeomorph x).1 ∈ hexagon i ↔ x.1 ∈ octahedronExample.face i :=
  (octahedronHomeomorph_mem_hexagon_iff _ i).trans ((octahedronCoord_eq_zero_iff _ i).symm.trans
    (octahedronCoord_exampleCoord x ▸ exampleCoord_eq_zero_iff x i))

/-- The truncation faces go to the truncation faces. -/
theorem exampleHomeomorph_mem_triangle_iff (x : ↥octahedronExample.toSet) (i : Fin 4) :
    (exampleHomeomorph x).1 ∈ triangle i ↔ x.1 ∈ octahedronExample.truncationFace i :=
  (octahedronHomeomorph_mem_triangle_iff _ i).trans ((octahedronCoord_eq_half_iff _ i).symm.trans
    (octahedronCoord_exampleCoord x ▸ exampleCoord_eq_half_iff x i))

end Published2.KleinOctahedron
