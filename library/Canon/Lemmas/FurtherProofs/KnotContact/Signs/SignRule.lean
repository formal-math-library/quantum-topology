/-
Families of Cauchy-Riemann problems with one end, and rules that give them signs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.EndRealisation

/-!
# Rules of signs

The sign of a framed problem against the operator at infinity is constant in families, is not changed
by two further unknowns whose images are cancelled by two further equations, and is reversed with an
equation.  These rules determine it, so another quantity that satisfies them is the same up to a
constant.  That is how the signs of glued problems are found.

## Main definitions

* `KnotContact.EndProblem.IsComparable`: the problems that have a sign.
* `KnotContact.EndFamily top`: families of problems that are `top` far out.
* `KnotContact.EndProblem.addPair`: two further unknowns and equations.
* `KnotContact.IsSignRule top r s`: the rules.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- A framed problem that is the operator `top` far out, and has its boundary condition up to a change of
frame. -/
structure EndProblem.IsComparable (P : EndProblem) (top : EndOperator) (r : Vec) : Prop where
  isOver : P.IsOver top
  isFramed : P.IsFramed r
  exists_gauge : ∃ Φ, P.IsGauge top Φ
  image_far : ∃ R : ℝ, ∀ j, ∀ z ∈ upperHalf, R ≤ ‖z‖ → P.image j z = 0

/-- A smooth family of problems with one end that are the operator `top` far out. -/
structure EndFamily (top : EndOperator) where
  /-- The number of added unknowns. -/
  unknowns : ℕ
  /-- The number of added equations. -/
  equations : ℕ
  /-- The frames of the boundary condition. -/
  frame : ℝ → ℝ → (Fin 3 → ℝ) →L[ℝ] Vec
  /-- The terms of order zero. -/
  potential : ℝ → ℂ → Vec →L[ℝ] Vec
  /-- The images of the added unknowns. -/
  image : ℝ → Fin unknowns → ℂ → Vec
  /-- The added equations. -/
  form : ℝ → Fin equations → (ℂ → Vec) → ℝ
  /-- Beyond this radius nothing changes. -/
  radius : ℝ
  contDiff_frame : ContDiff ℝ ∞ fun x : ℝ × ℝ => frame x.1 x.2
  totallyReal : ∀ t s, LinearIndependent ℂ fun i => frame t s (Pi.single i 1)
  contDiffOn_potential :
    ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => potential x.1 x.2) (univ ×ˢ upperHalf)
  continuousOn_image : ∀ j, ContinuousOn (fun x : ℝ × ℂ => image x.1 j x.2) (univ ×ˢ upperHalf)
  isContinuousForm : ∀ i, IsContinuousForm fun t => form t i
  frame_far : ∀ t s : ℝ, radius ≤ |s| → frame t s = top.frame s
  potential_far : ∀ t, ∀ z ∈ upperHalf, radius ≤ ‖z‖ → potential t z = top.potential z
  image_far : ∀ t j, ∀ z ∈ upperHalf, radius ≤ ‖z‖ → image t j z = 0

/-- The problem at a time. -/
def EndFamily.at {top : EndOperator} (Z : EndFamily top) (t : ℝ) : EndProblem :=
  ⟨Z.frame t, Z.potential t, Z.unknowns, Z.image t, Z.equations, Z.form t⟩

/-- The problem with two further unknowns, whose images are those of the sections `η`, and the further
equations `q`. -/
def EndProblem.addPair (P : EndProblem) (η : Fin 2 → ℂ → Vec) (q : Fin 2 → (ℂ → Vec) → ℝ) :
    EndProblem where
  frame := P.frame
  potential := P.potential
  unknowns := P.unknowns + 2
  image := Fin.append P.image fun j => dbarOperator (Fin.elim0 : Fin 0 → ℝ) P.potential (η j)
  equations := P.equations + 2
  form := Fin.append P.form q

/-- The numbers `s P` change like signs. -/
structure IsSignRule (top : EndOperator) (r : Vec) (s : EndProblem → ℤˣ) : Prop where
  family : ∀ Z : EndFamily top, (∀ t ∈ Icc (0 : ℝ) 1, (Z.at t).IsComparable top r) →
    s (Z.at 0) = s (Z.at 1)
  neg : ∀ (P : EndProblem) (i : Fin P.equations), P.IsComparable top r →
    s { P with form := Function.update P.form i fun ξ => -P.form i ξ } = -s P
  addPair : ∀ (P : EndProblem) (η : Fin 2 → ℂ → Vec) (q : Fin 2 → (ℂ → Vec) → ℝ),
    P.IsComparable top r → (∀ j, η j ∈ discSections (Fin.elim0 : Fin 0 → ℝ) P.frame r) →
    (∃ R : ℝ, ∀ j, ∀ z ∈ upperHalf, R ≤ ‖z‖ → η j z = 0) →
    (∀ i, q i ∈ discForms (Fin.elim0 : Fin 0 → ℝ)) → (∀ i j, P.form i (η j) = 0) →
    (∀ i j, q i (η j) = if i = j then 1 else 0) → s (P.addPair η q) = s P

end KnotContact

end
