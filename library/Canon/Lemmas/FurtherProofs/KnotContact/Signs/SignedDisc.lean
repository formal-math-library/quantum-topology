/-
Marked discs with the signs of their linearised equations.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Star
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Solutions
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Star
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TameTarget

/-!
# Signed discs

The equations that mark a disc frame its linearised equation in a framed target, which has a sign for
the operators at its ends.  A rule for the directions of arcs of discs is given by such signs.  So the
direction of a neck between marked discs is the product of their signs.

## Main definitions

* `KnotContact.FramedTarget.IsConic`, `KnotContact.FramedTarget.AgreesOn`: framed targets that do not
  see the scale of covectors, and targets that agree where these are short, or long.
* `KnotContact.FramedTarget.motionField F x u X`: the velocity of the map when its domain moves.
* `KnotContact.FramedTarget.symmetries`: the velocities of the symmetries, in their order.
* `KnotContact.Gluing.MarkedDisc.IsSigned`: marked discs with their signs.
* `KnotContact.FramedTarget.Directs`: the rule for arcs that signs give.
-/

open Filter Topology UpperHalfPlane

noncomputable section

namespace KnotContact

namespace FramedTarget

variable (F : FramedTarget) (L : Set Phase)

/-- The structure and the frames are invariant under the scaling of covectors, those of the boundary
along `L`. -/
def IsConic : Prop :=
  F.IsInvariant ∧ ∀ c : ℝ, 0 < c → ∀ x ∈ L, ∀ e,
    F.boundary (scaleFibre c x) e = scaleFibre c (F.boundary x e)

/-- The structures and the frames agree on the set `S`, those of the boundary along `L`. -/
def AgreesOn (F' : FramedTarget) (S : Set Phase) : Prop :=
  ∀ x ∈ S, F.acs x = F'.acs x ∧ F.frame x = F'.frame x ∧ (x ∈ L → F.boundary x = F'.boundary x)

/-- The frames of the boundary span the velocities of the paths in `L`. -/
def SpansVelocities : Prop :=
  ∀ (γ : ℝ → Phase) (t : ℝ), (∀ᶠ s in 𝓝 t, γ s ∈ L) → DifferentiableAt ℝ γ t →
    deriv γ t ∈ Set.range (F.boundary (γ t))

variable {k : ℕ} (x : Fin k → ℝ) (u : ℂ → Phase)

/-- The velocity of the map `u` when its domain moves along the field `X`. -/
def motionField (X : ℂ → ℂ) : ℂ → Vec :=
  F.field x u fun z => fderivWithin ℝ u upperHalf z (X z)

/-- The velocities of the symmetries in their order: if there are three, those of translation, of
scaling and of the scaling of covectors; if not, those of scaling and of translation. -/
def symmetries (n : ℕ) (i : Fin n) : ℂ → Vec :=
  if n = 3 then ![F.translationField x u, F.scalingField x u, F.radialField x u] (Fin.ofNat 3 i)
  else ![F.scalingField x u, F.translationField x u] (Fin.ofNat 2 i)

/-- The arcs in `A` that cross the symmetries in `S` run through discs, given by `IsD`, whose linearised
equations have the ends of the operators `top` and `E i`.  Their velocity solves the equation, and
oriented by the symmetries followed by the velocity it has the sign that the rule `κ` gives. -/
def Directs (S : Subgroup ℝˣ) (A : Set HalfMap) (IsD : (Fin k → ℝ) → (ℂ → Phase) → Prop) (r : Vec)
    (n : ℕ) (top : EndOperator) (E : Fin k → EndOperator) (κ : HalfMap → (ℍ → Phase) → ℤ) : Prop :=
  ∀ (γ : ℝ → HalfMap) (t : ℝ), IsSmoothArcAt γ t → (∀ᶠ s in 𝓝 t, γ s ∈ A) →
    IsCrossing S (γ t) (arcVelocity γ t) → ∃ (x : Fin k → ℝ) (u V : ℂ → Phase) (σ : ℤˣ),
      StrictMono x ∧ IsD x u ∧ (∀ z : ℍ, γ t z = u z ∧ arcVelocity γ t z = V z) ∧
        (F.problem x u r).HasIndex (n + 1) ∧ (F.problem x u r).HasEnds top E ∧
          (∀ i, F.IsSolution x u r (F.symmetries x u n i)) ∧ F.IsSolution x u r (F.field x u V) ∧
            F.HasSign x u r (Fin.snoc (α := fun _ => ℂ → Vec) (F.symmetries x u n) (F.field x u V))
              top E σ ∧ κ (γ t) (arcVelocity γ t) = σ

/-- The framed target carried back by the map `g`. -/
def pullBack (g : Phase → Phase) : FramedTarget where
  acs := KnotContact.pullBack g F.acs
  frame x := (fderiv ℝ g x).inverse.comp (F.frame (g x))
  boundary x := (fderiv ℝ g x).inverse.comp (F.boundary (g x))

end FramedTarget

namespace Gluing.MarkedDisc

variable {k n : ℕ} (D : MarkedDisc k n) (F : FramedTarget)

/-- The equations of the disc for fields in the frame of `F`. -/
def read (j : Fin n) (ξ : ℂ → Vec) : ℝ :=
  (D.form j).sum fun z ℓ =>
    ℓ ((complexFrame D.target.acs (D.map z)).inverse (F.frame (D.map z) (ξ z)))

/-- The linearised equation of the disc has the ends of the operators `top` and `E i`, and its
equations frame it.  Oriented by the symmetries it has the sign `σ`. -/
structure IsSigned (r : Vec) (top : EndOperator) (E : Fin k → EndOperator) (σ : ℤˣ) : Prop where
  acs_eq : Set.EqOn D.target.acs F.acs Compactness.punctured
  form_mem : ∀ j, ∀ z ∈ (D.form j).support, ∀ i,
    2 * FramedTarget.cutoffRadius D.point < ‖z - D.point i‖
  hasIndex : (F.problem D.point D.map r).HasIndex n
  hasEnds : (F.problem D.point D.map r).HasEnds top E
  isFramedBy : (F.problem D.point D.map r).IsFramedBy (D.read F)
  isSolution : ∀ i, F.IsSolution D.point D.map r (F.symmetries D.point D.map n i)
  hasSign : F.HasSign D.point D.map r (F.symmetries D.point D.map n) top E σ

end Gluing.MarkedDisc

end KnotContact

end
