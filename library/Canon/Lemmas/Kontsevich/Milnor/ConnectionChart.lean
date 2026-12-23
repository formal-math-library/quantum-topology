/-
Charts of the connection of a string picture: local primitives on boxes.
-/
import Canon.Lemmas.Analysis.NilpotentPoincare
import Canon.Lemmas.Kontsevich.Milnor.Holonomy

/-!
# Charts of the connection of a string picture

The connection of a family `Θ` of series on a string picture lives on the complement of the
picture in the slab of heights `[0, h]`; its points are pairs of a position in the plane and a
height.  A *chart* of the connection on a box `B × J` (`StringPicture.IsChart`) is a family of
coefficient functions `G` on the box, with constant term `1`, continuous on the box, which
solves `dG = G θ` at the points of the box whose height is strictly between `0` and `h` and is
not an end of the interval of heights of an edge, and whose restrictions to the two faces
`t = h` and `t = 0` solve the planar equations with the variables, respectively with the bottom
values of `Θ`, as residues at the end points of the strings.

## Main definitions

* `planeLevel`: the position in the plane and the height of a point of space.
* `StringPicture.curve`: the points of the edges of a string picture.
* `faceForm`: the planar connection with given residues at the end points of the strings.
* `StringPicture.IsChart`: charts of the connection.
-/

open Set NilpotentConnection

noncomputable section

namespace Kontsevich

namespace Milnor

open TangleB

variable {m : ℕ}

/-- The position in the plane, as a complex number, and the height of a point of space. -/
def planeLevel (q : ℝ × ℝ × ℝ) : ℂ × ℝ :=
  (planePhase 0 q, q.2.2)

/-- The position of a point, read in the plane. -/
@[simp]
theorem planeLevel_fst (q : ℝ × ℝ × ℝ) : (planeLevel q).1 = planePhase 0 q :=
  rfl

/-- The height of a point. -/
@[simp]
theorem planeLevel_snd (q : ℝ × ℝ × ℝ) : (planeLevel q).2 = q.2.2 :=
  rfl

/-- The position and the height are continuous. -/
theorem continuous_planeLevel : Continuous planeLevel := by
  unfold planeLevel planePhase
  fun_prop

/-- The position and the height determine the point. -/
theorem planeLevel_injective : Function.Injective planeLevel := by
  intro q q' h
  have h1 := congrArg (fun x : ℂ × ℝ => x.1.re) h
  have h2 := congrArg (fun x : ℂ × ℝ => x.1.im) h
  have h3 := congrArg (fun x : ℂ × ℝ => x.2) h
  simp only [planeLevel, planePhase_re, planePhase_im, sub_zero] at h1 h2 h3
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- The planar connection with the residues `-r l` at the points `p l`, in coefficients: the
coefficient of the word `w` at the point `z` is the form
`-(2πi)⁻¹ ∑ l, r l w / (z - p l) dz`. -/
def faceForm (p : Fin m → ℝ) (r : Fin m → List (Fin m) → ℂ) (w : List (Fin m)) (z : ℂ) :
    ℂ →L[ℝ] ℂ :=
  (-(2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∑ l, r l w / (z - (p l : ℂ))) •
    ContinuousLinearMap.id ℝ ℂ

/-- The value of the planar connection of a face on a vector. -/
theorem faceForm_apply (p : Fin m → ℝ) (r : Fin m → List (Fin m) → ℂ) (w : List (Fin m))
    (z v : ℂ) :
    faceForm p r w z v = -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∑ l, r l w / (z - (p l : ℂ))) * v :=
  rfl

/-- The planar connection of a face along a segment is the planar connection at the point of
the segment, evaluated on the velocity of the segment. -/
theorem faceRate_eq_faceForm (p : Fin m → ℝ) (r : Fin m → List (Fin m) → ℂ) (x y : ℝ × ℝ × ℝ)
    (s : ℝ) (w : List (Fin m)) :
    faceRate p r x y s w =
      faceForm p r w (planePhase 0 (segPoint x y s)) (planePhase 0 y - planePhase 0 x) := by
  have h : ∀ l : Fin m, planePhase (p l) (segPoint x y s) =
      planePhase 0 (segPoint x y s) - (p l : ℂ) := fun l => by
    simp only [planePhase]
    push_cast
    ring
  rw [faceRate, faceForm_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h l]
  ring

namespace StringPicture

variable (M : StringPicture m)

/-- The curve of a string picture: the points `(z, t)` such that `z` is the position of an edge
at the height `t`. -/
def curve : Set (ℂ × ℝ) :=
  {x | ∃ f, M.Alive f x.2 ∧ x.1 = M.pos f x.2}

open Finset (range) in
/-- The family `G` of coefficient functions is a chart of the connection of the family `Θ` on
the box `B × J`, in a slab of height `h` whose strings end over the points `p l`: its constant
term is `1`; its coefficients are continuous on the box; at the points of the box whose height
is strictly between `0` and `h` and is not an end of the interval of heights of an edge, it
solves `dG = G θ` for the connection `θ` of `Θ`; and its restrictions to the faces `t = h` and
`t = 0`, where the box meets them, solve the planar equations with the variables, respectively
with the bottom values of `Θ`, as residues. -/
structure IsChart (Θ : Fin M.c → ℝ → List (Fin m) → ℂ) (h : ℝ) (p : Fin m → ℝ)
    (G : List (Fin m) → ℂ × ℝ → ℂ) (B : Set ℂ) (J : Set ℝ) : Prop where
  /-- The constant term is `1`. -/
  nil : ∀ x, G [] x = 1
  /-- The coefficients are continuous on the box. -/
  continuousOn : ∀ w, ContinuousOn (G w) (B ×ˢ J)
  /-- The equation `dG = G θ` at the regular heights inside the slab. -/
  hasFDerivAt : ∀ w, ∀ x ∈ B ×ˢ J, x.2 ∈ Ioo 0 h → (∀ f, x.2 ≠ M.lo f ∧ x.2 ≠ M.hi f) →
    HasFDerivAt (G w)
      (∑ i ∈ range (w.length + 1), G (w.take i) x • M.connection Θ (w.drop i) x) x
  /-- The planar equation in the top face. -/
  top : h ∈ J → IsPrimitiveOn (faceForm p wordGen) (fun w z => G w (z, h)) B
  /-- The planar equation in the bottom face. -/
  bottom : 0 ∈ J → IsPrimitiveOn (faceForm p (M.bottomValue Θ)) (fun w z => G w (z, 0)) B

end StringPicture

end Milnor

end Kontsevich

end
