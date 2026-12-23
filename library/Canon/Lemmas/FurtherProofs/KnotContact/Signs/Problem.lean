/-
The linearised equation of a punctured map in a framed target, with its signs.
-/
import Canon.KnotContact.DiscOrientation
import Canon.KnotContact.LinkOrientation
import Canon.Lemmas.KnotContact.FramedCapping
import Canon.Lemmas.FurtherProofs.KnotContact.Data

/-!
# Linear problems of discs

The linearised equations of the official discs, of the discs on a link and of the discs of a
cobordism are problems of one kind: a Cauchy-Riemann operator on the half plane with punctures, a
frame of its boundary condition, and the images of finitely many added unknowns.  With operators
glued in at the punctures the problem has one end, and forms that frame it have a sign against the
operator at infinity.

A target comes with a complex frame and a frame of its boundary spaces.  For a cobordism these are
the frames of the lower data below and those of the upper data above, joined between the ends; that
is legitimate when the diffeomorphism is near the identity.

## Main definitions

* `KnotContact.FramedTarget`: `linkTarget K p J`, `knotTarget K J`, `Cobordism.target`.
* `KnotContact.DiscProblem`: linear problems; `FramedTarget.problem`: that of a map.
* `KnotContact.DiscProblem.IsRegular`, `KnotContact.DiscProblem.IsFramedBy`,
  `KnotContact.DiscProblem.HasSign`.
* `KnotContact.FramedTarget.HasSign`: the sign of the problem of a map, oriented by velocities.
* `KnotContact.ConeDisc.HasFramedSign`: that of a disc on the conormal torus.

## Main results

* `KnotContact.LinkDisc.isRegular_iff`, `KnotContact.LinkDisc.hasSign_iff`,
  `KnotContact.ConeDisc.isRegular_iff`: the official notions are instances.
-/

open scoped ContDiff

noncomputable section

namespace KnotContact

open SingularInstanton

/-- A Cauchy-Riemann problem on the half plane with punctures, with added unknowns. -/
structure DiscProblem where
  /-- The number of finite punctures. -/
  arity : ℕ
  /-- The finite punctures. -/
  puncture : Fin arity → ℝ
  /-- The frame of the boundary condition. -/
  frame : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec
  /-- The term of order zero. -/
  potential : ℂ → Vec →L[ℝ] Vec
  /-- The limits at infinity are its real multiples. -/
  radial : Vec
  /-- The number of added unknowns. -/
  unknowns : ℕ
  /-- The images of the added unknowns. -/
  image : Fin unknowns → ℂ → Vec

namespace DiscProblem

variable (P : DiscProblem)

/-- The operator. -/
def operator : (ℂ → Vec) → ℂ → Vec :=
  dbarOperator P.puncture P.potential

/-- The admitted sections. -/
def sections : Set (ℂ → Vec) :=
  discSections P.puncture P.frame P.radial

/-- The equation with the added unknowns is onto. -/
def IsRegular : Prop :=
  ∀ f ∈ discTargets P.puncture, ∃ ξ ∈ P.sections, ∃ v : Fin P.unknowns → ℝ,
    P.operator ξ + ∑ j, v j • P.image j = f

/-- The forms `Q` frame the equation with the added unknowns. -/
def IsFramedBy {n : ℕ} (Q : Fin n → (ℂ → Vec) → ℝ) : Prop :=
  Border.IsFraming
    (⟨P.unknowns, n, P.image, fun ξ i => Q i ξ, 0⟩ : Border (ℂ → Vec) (ℂ → Vec))
    P.operator P.sections (discTargets P.puncture) (discForms P.puncture)

/-- The problem with further unknowns, whose images are `ψ`. -/
def addUnknowns {m : ℕ} (ψ : Fin m → ℂ → Vec) : DiscProblem :=
  { P with
    unknowns := P.unknowns + m
    image := Fin.append P.image ψ }

variable (top : EndOperator) (C : Fin P.arity → EndOperator)

/-- The boundary condition with the operators `C i` inserted at the scale `ε`, and made that of
`top` far out. -/
def cappedFrame (ε : ℝ) (s : ℝ) : (Fin 3 → ℝ) →L[ℝ] Vec :=
  P.frame s +
    ∑ i, Real.smoothTransition (2 - |s - P.puncture i| / ε) •
      ((C i).frame (insertedCoord (P.puncture i) ε s).re - P.frame s) +
    Real.smoothTransition (2 * |s| * ε - 1) • (top.frame s - P.frame s)

/-- The term of order zero with the operators `C i` inserted at the scale `ε`. -/
def cappedPotential (ε : ℝ) (z : ℂ) : Vec →L[ℝ] Vec :=
  P.potential z +
    ∑ i, Real.smoothTransition (2 - ‖z - P.puncture i‖ / ε) •
      (insertedPotential (P.puncture i) ε (C i).potential z - P.potential z) +
    Real.smoothTransition (2 * ‖z‖ * ε - 1) • (top.potential z - P.potential z)

/-- The forms `Q` followed by those of the inserted operators. -/
def cappedForms {n : ℕ} (Q : Fin n → (ℂ → Vec) → ℝ) (ε : ℝ) : List ((ℂ → Vec) → ℝ) :=
  List.ofFn Q ++ (List.ofFn fun i => List.ofFn fun l (ξ : ℂ → Vec) =>
    (C i).forms l fun ζ => ξ (insertedPoint (P.puncture i) ε ζ)).flatten

/-- A change of frame that is the identity far out and carries the boundary condition of `top` to
that with the operators inserted. -/
def IsGauge (ε : ℝ) (Φ : ℂ → Vec →L[ℂ] Vec) : Prop :=
  ContDiffOn ℝ ∞ Φ upperHalf ∧ (∀ z ∈ upperHalf, Function.Bijective (Φ z)) ∧
    IsIdFarOut Φ ∧ ∀ (s : ℝ) v, P.cappedFrame top C ε s v = Φ s (top.frame s v)

/-- The forms `Q`, followed by those of the operators `C i` inserted at the punctures, are carried
to those of `top` with the sign `σ`, at every small scale and for every change of frame. -/
def HasSign {n : ℕ} (Q : Fin n → (ℂ → Vec) → ℝ) (σ : ℤˣ) : Prop :=
  ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, (∃ Φ, P.IsGauge top C ε Φ) ∧
    ∀ Φ : ℂ → Vec →L[ℂ] Vec, P.IsGauge top C ε Φ →
    let none : Fin 0 → ℝ := Fin.elim0
    let L := P.cappedForms C Q ε
    TransportSign
      (fun t => dbarOperator none fun z =>
        (1 - t) • gaugePotential Φ (P.cappedPotential top C ε) z + t • top.potential z)
      (discSections none top.frame P.radial) (discTargets none) (discForms none)
      ⟨P.unknowns, L.length, fun j z => (Φ z).inverse (P.image j z),
        fun ξ i => L.get i fun z => Φ z (ξ z), 0⟩
      ⟨0, top.index, Fin.elim0, fun ξ i => top.forms i ξ, 0⟩
      (σ : ℤ)

end DiscProblem

/-- An almost complex structure with a complex frame and a frame of the boundary spaces. -/
structure FramedTarget where
  /-- The almost complex structure. -/
  acs : Phase → Phase →L[ℝ] Phase
  /-- The complex frame. -/
  frame : Phase → Vec →L[ℝ] Phase
  /-- The frame of the boundary spaces. -/
  boundary : Phase → (Fin 3 → ℝ) →L[ℝ] Phase

/-- The target of the discs on the link. -/
def linkTarget (K : SpaceKnot) (p : Space) (J : Phase → Phase →L[ℝ] Phase) : FramedTarget where
  acs := J
  frame := complexFrame J
  boundary := linkFrame K p

/-- The target of the discs on the conormal torus. -/
def knotTarget (K : SpaceKnot) (J : Phase → Phase →L[ℝ] Phase) : FramedTarget where
  acs := J
  frame := complexFrame J
  boundary := coneFrame K

namespace FramedTarget

variable (T : FramedTarget) {k : ℕ} (x : Fin k → ℝ) (u : ℂ → Phase)

/-- The boundary condition of the linearised equation at the map `u`. -/
def boundaryFrame (s : ℝ) : (Fin 3 → ℝ) →L[ℝ] Vec :=
  (T.frame (u s)).inverse.comp (T.boundary (u s))

/-- The term of order zero of the linearised equation at the map `u`. -/
def potential (z : ℂ) : Vec →L[ℝ] Vec :=
  (T.frame (u z)).inverse.comp
    (fderivWithin ℝ (fun w => T.frame (u w)) upperHalf z 1 +
      (T.acs (u z)).comp (fderivWithin ℝ (fun w => T.frame (u w)) upperHalf z Complex.I) +
      ((fderiv ℝ T.acs (u z)).comp (T.frame (u z))).flip (fderivWithin ℝ u upperHalf z Complex.I))

open Classical in
/-- A velocity along the map `u` in the complex frame, zero at the punctures and off the domain. -/
def field (V : ℂ → Phase) (z : ℂ) : Vec :=
  if z ∈ puncturedHalf x then (T.frame (u z)).inverse (V z) else 0

/-- The velocity of translation of the domain. -/
def translationField : ℂ → Vec :=
  T.field x u fun z => fderivWithin ℝ u upperHalf z 1

/-- The velocity of scaling of the domain about the origin. -/
def scalingField : ℂ → Vec :=
  T.field x u fun z => fderivWithin ℝ u upperHalf z z

/-- The velocity of scaling of the covectors. -/
def radialField : ℂ → Vec :=
  T.field x u fun z => (0, (u z).2)

/-- The radius of the cut-offs at the punctures. -/
def cutoffRadius : ℝ :=
  sInf (insert 1 {r | ∃ i j, i ≠ j ∧ r = |x i - x j|}) / 5

/-- The variations added at the punctures, two at each: scaling of the covectors and then the
motion of the puncture. -/
def endVariation (j : Fin (k * 2)) (z : ℂ) : Vec :=
  Real.smoothTransition (2 - ‖z - x j.divNat‖ / cutoffRadius x) •
    if (j.modNat : ℕ) = 0 then T.radialField x u z else T.translationField x u z

/-- The linearised equation at the map `u`; its variations tend to multiples of `r` at infinity. -/
def problem (r : Vec) : DiscProblem where
  arity := k
  puncture := x
  frame := T.boundaryFrame u
  potential := T.potential u
  radial := r
  unknowns := k * 2
  image j := dbarOperator x (T.potential u) (T.endVariation x u j)

/-- The forms `Q` vanish on the variations at the punctures, frame the linearised equation and are
positive on the fields `v`, in this order. -/
def IsPositiveFraming (r : Vec) {n : ℕ} (v : Fin n → ℂ → Vec) (Q : Fin n → (ℂ → Vec) → ℝ) : Prop :=
  (∀ i j, Q i (T.endVariation x u j) = 0) ∧ (T.problem x u r).IsFramedBy Q ∧
    0 < (Matrix.of fun i j => Q i (v j)).det

/-- The linearised equation at the map `u`, oriented by the fields `v`, has the sign `σ` for the
operator `top` at infinity and the operators `E i` glued in at the punctures. -/
def HasSign (r : Vec) {n : ℕ} (v : Fin n → ℂ → Vec) (top : EndOperator) (E : Fin k → EndOperator)
    (σ : ℤˣ) : Prop :=
  (∃ Q, T.IsPositiveFraming x u r v Q) ∧
    ∀ Q, T.IsPositiveFraming x u r v Q → (T.problem x u r).HasSign top E Q σ

/-- The velocities of the symmetries of a disc of a symplectisation. -/
def symmetryFields : Fin 3 → ℂ → Vec :=
  ![T.translationField x u, T.scalingField x u, T.radialField x u]

end FramedTarget

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

theorem ConeDisc.isRegular_iff (D : ConeDisc K J) : D.IsRegular ↔
    ((knotTarget K J).problem D.puncture D.toFun (radialVector J D.positive)).IsRegular :=
  Iff.rfl

/-- The capping operator of a chord of the conormal torus as an operator with one end. -/
def FramedCapping.toEndOperator {c : ReebChord K} (C : FramedCapping J c) : EndOperator :=
  ⟨C.frame, C.potential, c.degree + 2, C.forms⟩

/-- The sign of a rigid disc on the conormal torus for capping operators with equations: its
linearised equation, oriented by its symmetries, has this sign for the operators. -/
def ConeDisc.HasFramedSign (D : ConeDisc K J)
    (cap : ∀ c : ReebChord K, FramedCapping J c) (σ : ℤˣ) : Prop :=
  (knotTarget K J).HasSign D.puncture D.toFun (radialVector J D.positive)
    ((knotTarget K J).symmetryFields D.puncture D.toFun) (cap D.positive).toEndOperator
    (fun i => (cap (D.negative i)).toEndOperator) σ

theorem ConeDisc.hasFramedSign_iff (D : ConeDisc K J) (cap : ∀ c, FramedCapping J c)
    (σ : ℤˣ) : D.HasFramedSign cap σ ↔
      (knotTarget K J).HasSign D.puncture D.toFun (radialVector J D.positive)
        ((knotTarget K J).symmetryFields D.puncture D.toFun) (cap D.positive).toEndOperator
        (fun i => (cap (D.negative i)).toEndOperator) σ :=
  Iff.rfl

namespace LinkDisc

variable (D : LinkDisc K p J)

theorem isRegular_iff : D.IsRegular ↔
    ((linkTarget K p J).problem D.puncture D.toFun (D.top.radial J)).IsRegular :=
  Iff.rfl

theorem hasSign_iff (cap cocap : LinkChord K p → EndOperator) (σ : ℤˣ) :
    D.HasSign cap cocap σ ↔ D.HasCappingOperators cap cocap ∧
      (linkTarget K p J).HasSign D.puncture D.toFun (D.top.radial J)
        ((linkTarget K p J).symmetryFields D.puncture D.toFun) (cap D.top) (D.insertedAt cap cocap)
        σ :=
  Iff.rfl

end LinkDisc

namespace Cobordism

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁)

/-- A smooth function that is zero on the lower end and one on the upper end. -/
def height (x : Phase) : ℝ :=
  Real.smoothTransition (‖x.2‖ - 1) / (Real.smoothTransition (‖x.2‖ - 1) +
    Real.smoothTransition (C.ratio - ‖(cotangentLift C.map x).2‖))

/-- A linear map to the vectors at a point, joined by the cut-off to the one that it gives at the
image of the point, carried back. -/
def joined {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (A B : V →L[ℝ] Phase) (x : Phase) :
    V →L[ℝ] Phase :=
  (1 - C.height x) • A + C.height x • (fderiv ℝ (cotangentLift C.map) x).inverse.comp B

/-- The target of the discs of a cobordism.  Its frames are those of the lower data below and those
of the upper data, carried back, above; between the ends the horizontal vectors are joined by a
cut-off, and so are the frames of the boundary. -/
def target : FramedTarget where
  acs := C.acs
  frame x := C.joined horizontalRe horizontalRe x +
    (C.acs x).comp (C.joined horizontalIm horizontalIm x)
  boundary x := C.joined (linkFrame K₀ p₀ x) (linkFrame K₁ p₁ (cotangentLift C.map x)) x

/-- The diffeomorphism is near the identity: the frames of the target are frames. -/
def IsShort : Prop :=
  (∀ x : Phase, x.2 ≠ 0 → Function.Bijective (C.target.frame x)) ∧
    ∀ x ∈ conormalCone K₀ ∪ fibreCone p₀, Function.Injective (C.target.boundary x)

namespace Disc

variable {C} (D : C.Disc)

/-- The linearised equation of a disc of a cobordism. -/
def problem : DiscProblem :=
  C.target.problem D.puncture D.toFun (D.top.radial J₁)

/-- A rigid disc of a cobordism has the sign `σ` for the operator `top` at infinity and the
operators `E i` glued in at its finite punctures: it is oriented by scaling and translation of the
domain, in this order. -/
def HasSign (top : EndOperator) (E : Fin D.arity → EndOperator) (σ : ℤˣ) : Prop :=
  C.target.HasSign D.puncture D.toFun (D.top.radial J₁)
    ![C.target.scalingField D.puncture D.toFun, C.target.translationField D.puncture D.toFun]
    top E σ

end Disc

end Cobordism

end KnotContact

end
