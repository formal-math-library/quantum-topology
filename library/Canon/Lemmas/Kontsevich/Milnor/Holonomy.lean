/-
Holonomy systems of the connection of a string picture: the properties of the holonomy that
the Milnor side of the theorem of Habegger and Masbaum uses.
-/
import Canon.Lemmas.Kontsevich.Milnor.ConnectionFlat
import Canon.Lemmas.Kontsevich.Milnor.WordTransport
import Canon.Lemmas.RingTheory.FreeSeriesCoeff
import Canon.Lemmas.RingTheory.GradedCompletionFiltration
import Canon.Lemmas.Tangle.WallLoop
import Canon.Lemmas.Topology.CechHolonomyPath

/-!
# Holonomy systems of a string picture

A solution `Θ` of the Wirtinger–KZ system of a string picture `M` of a string link `T` gives a
flat connection on the complement of `T`, and its local primitives form a system of local
primitives (`Topology.LocalPrimitives`) with values in the units of the completed free algebra.
This file fixes what is used of such a system, as the predicate `StringPicture.IsHolonomy`:

* the local primitives have constant term `1`;
* along a straight segment in the top face of the box the coefficients of the holonomy are the
  end value of a transport (`IsWordTransport`) of the planar connection with the residues
  `-A_l` at the end points of the strings, and along a segment in the bottom face of the one
  with the residues `-Θ_l`, the values of `Θ` at the bottom ends;
* along the front edge they are the end value of a transport of the connection restricted to
  the vertical line through the midpoint of the front edge.

## Main definitions

* `StringPicture.bottomValue`: the value of a family of series at the bottom end of a string.
* `faceRate`: the planar connection of a face along a straight segment.
* `StringPicture.frontRate`: the connection along the front edge.
* `StringPicture.IsHolonomy`: the predicate.
-/

open Set unitInterval GradedCompletion

noncomputable section

namespace Kontsevich

namespace Milnor

open TangleB

variable {m : ℕ}

/-- The planar connection of a face of the box along the straight segment from `x` to `y`, in
coefficients: the sum over the strings `l` of the series `r l` times `-(2πi)⁻¹` times the
derivative, at the time `s`, of the logarithm of the horizontal position relative to the end
point `p l` of the string.  The sign is that of a descending edge: the strings leave the top
face and reach the bottom face downwards. -/
def faceRate (p : Fin m → ℝ) (r : Fin m → List (Fin m) → ℂ) (x y : ℝ × ℝ × ℝ) (s : ℝ)
    (w : List (Fin m)) : ℂ :=
  ∑ l, r l w * (-(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ((planePhase 0 y - planePhase 0 x) / planePhase (p l) (segPoint x y s)))

namespace StringPicture

variable (M : StringPicture m)

/-- The series at the bottom end of the string `l`: the value of the family `Θ` at the lower end
of the last edge of the string. -/
def bottomValue (Θ : Fin M.c → ℝ → List (Fin m) → ℂ) (l : Fin m) (w : List (Fin m)) : ℂ :=
  open Classical in
  ∑ e, if ¬ M.IsTip e ∧ M.strand e = l then Θ e (M.lo e) w else 0

/-- The connection of the family `Θ` along the front edge of a box of the given width and
height, in coefficients: its value at the point of the vertical line over the midpoint
`width / 2 - i` of the front edge at the height `height * (1 - s)`, on the downward velocity of
the edge. -/
def frontRate (Θ : Fin M.c → ℝ → List (Fin m) → ℂ) (width height : ℝ) (s : ℝ)
    (w : List (Fin m)) : ℂ :=
  M.connection Θ w (((width / 2 : ℝ) : ℂ) - Complex.I, height * (1 - s)) (0, -height)

/-- The system `c` of local primitives on the complement of the string link `T`, with values in
the units of the completed free algebra, is a holonomy system of the family `Θ` on the string
picture `M`: its local primitives have constant term `1`; along every straight segment in the
top face the coefficients of its holonomy are the end value of a transport of the planar
connection with the variables as residues; along every straight segment in the bottom face, of
the planar connection with the bottom values of `Θ` as residues; and along the front edge, of
the connection of `Θ` on the vertical line through the edge, off a countable set of
parameters. -/
structure IsHolonomy (T : TangleB m 0) (p : Fin m → ℝ) (Θ : Fin M.c → ℝ → List (Fin m) → ℂ)
    {ι : Type*} (c : Topology.LocalPrimitives ι ↥T.complement
      (GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m)))ˣ) : Prop where
  /-- The local primitives have constant term `1`. -/
  component_zero : ∀ a, ∀ x ∈ c.U a, component (FreeAlgebra.gradedPart ℂ (Fin m)) 0
    (c.g a x : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))) = 1
  /-- Segments in the top face. -/
  top : ∀ (x y : ℝ × ℝ × ℝ) (h : ∀ t : I, segPoint x y t ∈ T.complement),
    x.2.2 = T.height → y.2.2 = T.height →
    ∃ G, IsWordTransport (faceRate p wordGen x y) G 0 1 ∅ ∧ ∀ w, G 1 w =
      FreeAlgebra.wordCoeff ℂ w
        (c.hol (segPath x y h) : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m)))
  /-- Segments in the bottom face. -/
  bottom : ∀ (x y : ℝ × ℝ × ℝ) (h : ∀ t : I, segPoint x y t ∈ T.complement),
    x.2.2 = 0 → y.2.2 = 0 →
    ∃ G, IsWordTransport (faceRate p (M.bottomValue Θ) x y) G 0 1 ∅ ∧ ∀ w, G 1 w =
      FreeAlgebra.wordCoeff ℂ w
        (c.hol (segPath x y h) : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m)))
  /-- The front edge. -/
  front : ∃ G S, S.Countable ∧ IsWordTransport (M.frontRate Θ T.width T.height) G 0 1 S ∧
    ∀ w, G 1 w = FreeAlgebra.wordCoeff ℂ w
      (c.hol T.frontEdge : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m)))

/-- The holonomy of every path along a holonomy system has constant term `1`. -/
theorem IsHolonomy.component_zero_hol {M : StringPicture m} {T : TangleB m 0} {p : Fin m → ℝ}
    {Θ : Fin M.c → ℝ → List (Fin m) → ℂ} {ι : Type*}
    {c : Topology.LocalPrimitives ι ↥T.complement
      (GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m)))ˣ}
    (hc : M.IsHolonomy T p Θ c) {x y : ↥T.complement} (γ : Path x y) :
    component (FreeAlgebra.gradedPart ℂ (Fin m)) 0
      (c.hol γ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))) = 1 := by
  let H : Subgroup (GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m)))ˣ :=
    { carrier := {u | component (FreeAlgebra.gradedPart ℂ (Fin m)) 0
        (u : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))) = 1}
      mul_mem' := fun {u v} hu hv => by
        have hu' : component (FreeAlgebra.gradedPart ℂ (Fin m)) 0
            (u : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))) = 1 := hu
        have hv' : component (FreeAlgebra.gradedPart ℂ (Fin m)) 0
            (v : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))) = 1 := hv
        rw [Set.mem_ofPred_eq, Units.val_mul, component_zero_mul, hu', hv', one_mul]
      one_mem' := component_zero_one
      inv_mem' := fun {u} hu =>
        component_zero_of_mul_eq_one (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) hu }
  exact c.hol_mem H hc.component_zero γ

end StringPicture

end Milnor

end Kontsevich

end
