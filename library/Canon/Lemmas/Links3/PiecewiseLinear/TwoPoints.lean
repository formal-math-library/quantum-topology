/-
The piecewise linear homeomorphisms of two points.
-/
import Canon.Lemmas.SimplicialComplex.Points
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic

/-!
# The identity and the exchange of two points

The complex of the points `1` and `-1` of the line has two piecewise linear homeomorphisms, which
tell apart constructions that start from a given homeomorphism from arbitrary choices.
-/

namespace Published3.TwoPoints

open Geometry Geometry.SimplicialComplex

/-- The complex of the two points `1` and `-1` of the line. -/
def complex : SimplicialComplex ℝ ℝ :=
  ofPoints {1, -1}

/-- A point of the complex is `1` or `-1`. -/
theorem mem_space_iff (x : ℝ) : x ∈ complex.space ↔ x = 1 ∨ x = -1 := by
  rw [complex, space_ofPoints]
  rfl

/-- An affine involution of the line that keeps the two points gives a piecewise linear
homeomorphism. -/
def ofInvolution (g : ℝ →ᵃ[ℝ] ℝ) (hg : ∀ x : complex.space, g x ∈ complex.space)
    (hi : ∀ x, g (g x) = x) : PLEquiv complex complex :=
  have h : complex.IsPLMap fun x => g x :=
    have hf : complex.faces.Finite := (finite_faces_ofPoints_iff _).2 (by simp)
    ⟨hf, complex, hf, rfl, fun _ _ => ⟨g, fun _ _ => rfl⟩⟩
  { toFun := fun x => ⟨g x, hg x⟩
    invFun := fun x => ⟨g x, hg x⟩
    left_inv := fun x => Subtype.ext (hi x)
    right_inv := fun x => Subtype.ext (hi x)
    isPLMap_toFun := h
    isPLMap_invFun := h }

/-- The identity of the two points. -/
noncomputable def same : PLEquiv complex complex :=
  ofInvolution (AffineMap.id ℝ ℝ) (fun x => x.2) fun _ => rfl

/-- The exchange of the two points. -/
noncomputable def swap : PLEquiv complex complex :=
  ofInvolution (-AffineMap.id ℝ ℝ) (fun x => (mem_space_iff _).2 <| by
    rcases (mem_space_iff _).1 x.2 with h | h <;> simp [h]) fun x => neg_neg x

/-- The point `1`. -/
def one : complex.space :=
  ⟨1, (mem_space_iff 1).2 (Or.inl rfl)⟩

/-- The exchange moves the point `1`. -/
theorem swap_one_ne : swap.toEquiv one ≠ same.toEquiv one := fun h => by
  have : (-1 : ℝ) = 1 := congrArg Subtype.val h
  norm_num at this

end Published3.TwoPoints
