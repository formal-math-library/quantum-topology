/-
The map of a third Reidemeister move as a simplification followed by an unsimplification.
-/
import Canon.ClarkMorrisonWalker.MoveThree

/-!
# The third move by way of a retract

Simplifying a side of a third move removes the small circle and cancels it against two states next
to it.  What is left is the orthogonal layer and one parallel state, the straight one, and onto this
complex both sides retract.

## Main definitions

* `ClarkMorrisonWalker.IsSimplification`, `ClarkMorrisonWalker.IsUnsimplification`: a complex
  retracted onto some of its states, by an inclusion or by a projection.
* `ClarkMorrisonWalker.SimplifiesThenIncludes`, `ClarkMorrisonWalker.ProjectsThenUnsimplifies`:
  simplifying followed by unsimplifying, by whether the isotopies come last or first.
* `Triangle.IsRetractState`, `Triangle.slideState`: the states of the retract and those that show
  the same pictures after the slide.
* `ClarkMorrisonWalker.IsSlideCoefficient`: the coefficients of the inclusion after the slide.
-/

open BarNatan CategoryTheory

namespace ClarkMorrisonWalker

namespace Triangle

variable (h : Equiv.Perm (Fin 3))

/-- The state that smooths the apex as the state with the small circle and both other crossings
the other way; it has neither the circle nor an isotopy. -/
def straightState : Fin 3 → Bool := fun k =>
  if k = apex h then triangleCircle (heights h) k
  else !triangleCircle (heights h) k

/-- The states that are left by simplifying a side, onto which both sides retract: the orthogonal
layer and, of the parallel layer, the straight state. -/
def IsRetractState (v : Fin 3 → Bool) : Prop :=
  IsOrthogonal h v ∨ v = straightState h

/-- The state after the slide that shows the same picture: where the slide is an isotopy the two
crossings of the lowest strand change places, and the straight state stays. -/
def slideState (v : Fin 3 → Bool) : Fin 3 → Bool :=
  if v (apex h) = triangleCircle (heights h) (apex h) then v
  else v ∘ Equiv.swap (apex h + 1) (apex h + 2)

/-- The states of a side into which a state of the retract is included on its own side: itself
and, from the straight state, the state with the circle. -/
def IncludesTo (v w : Fin 3 → Bool) : Prop :=
  w = v ∨ v = straightState h ∧ w = triangleCircle (heights h)

/-- The states of the other side into which a state of the retract is included: the state that
shows the same picture after the slide and, from the straight state, the state with the circle. -/
def SlidesTo (v w : Fin 3 → Bool) : Prop :=
  w = slideState h v ∨ v = straightState h ∧ w = triangleCircle (heights h)

instance (v : Fin 3 → Bool) : Decidable (IsOrthogonal h v) := inferInstanceAs (Decidable (_ ≠ _))

instance (v : Fin 3 → Bool) : Decidable (IsRetractState h v) := inferInstanceAs (Decidable (_ ∨ _))

end Triangle

section Retract

variable {C : Type*} [Category C] [Preadditive C] {S S' : Type} [Fintype S] [Fintype S']
  {A : S → C} {B : S' → C}

open Classical in
/-- The maps `g` and `p` **simplify** the complex `d` to the states `kept`, cancelling the others:
`g` includes the kept states as a subcomplex, each by the identity and corrections `own` into
cancelled states, `p` is a left inverse of `g`, and `p` followed by `g` is homotopic to the
identity, as `homotopicToId` says. -/
def IsSimplification (d : ∀ v z, A v ⟶ A z) (kept : S → Prop)
    (own : ∀ u v, (A u ⟶ A v) → Prop) (homotopicToId : (∀ v z, A v ⟶ A z) → Prop)
    (g : ∀ u v, A u ⟶ A v) (p : ∀ v u, A v ⟶ A u) : Prop :=
  let simplified := fun u u₁ => ∑ v, g u v ≫ d v u₁
  homotopicToId (fun v z => ∑ u ∈ Finset.univ.filter kept, p v u ≫ g u z) ∧
    ∀ u, kept u → g u u = 𝟙 _ ∧ (∀ v, v ≠ u → if kept v then g u v = 0 else own u v (g u v)) ∧
      (∀ u₁, kept u₁ → ∑ v, g u v ≫ p v u₁ = g u u₁) ∧
      ∀ z, ∑ v, g u v ≫ d v z =
        ∑ u₁ ∈ Finset.univ.filter kept, simplified u u₁ ≫ g u₁ z

open Classical in
/-- The map `i` **unsimplifies** from the complex `simplified` on the states `kept` to the complex
`d'`: `g'` projects `d'` onto it by a chain map, `i` is a right inverse of `g'`, with `δ` the
identity of the kept states, and `g'` followed by `i` is homotopic to the identity, as
`homotopicToId` says. -/
def IsUnsimplification (d' : ∀ w z, B w ⟶ B z) (simplified : ∀ u u₁, A u ⟶ A u₁) (kept : S → Prop)
    (δ : ∀ u₁ u, A u₁ ⟶ A u) (homotopicToId : (∀ w z, B w ⟶ B z) → Prop)
    (g' : ∀ w u, B w ⟶ A u) (i : ∀ u w, A u ⟶ B w) : Prop :=
  homotopicToId (fun w z => ∑ u ∈ Finset.univ.filter kept, g' w u ≫ i u z) ∧
    ∀ u, kept u → (∀ u₁, kept u₁ → ∑ w, i u₁ w ≫ g' w u = δ u₁ u) ∧
      ∀ w, ∑ z, d' w z ≫ g' z u =
        ∑ u₁ ∈ Finset.univ.filter kept, g' w u₁ ≫ simplified u₁ u

open Classical in
/-- The map `f` is a simplification `p` of the complex `d` followed by an inclusion `g'` of the
simplified complex with entries `slide`. -/
def SimplifiesThenIncludes (f : ∀ v w, A v ⟶ B w) (d : ∀ v z, A v ⟶ A z) (kept : S → Prop)
    (own : ∀ u v, (A u ⟶ A v) → Prop) (slide : ∀ u w, (A u ⟶ B w) → Prop)
    (homotopicToId : (∀ v z, A v ⟶ A z) → Prop) : Prop :=
  ∃ (g : ∀ u v, A u ⟶ A v) (p : ∀ v u, A v ⟶ A u) (g' : ∀ u w, A u ⟶ B w),
    IsSimplification d kept own homotopicToId g p ∧ (∀ u w, kept u → slide u w (g' u w)) ∧
      ∀ v w, f v w = ∑ u ∈ Finset.univ.filter kept, p v u ≫ g' u w

open Classical in
/-- The map `f` is a projection `g` of the complex `d` onto the states `kept`, by the identity and
corrections `own` from cancelled states, followed by an unsimplification `i` to the complex `d'`,
which projects onto the same complex by `g'` with entries `slide`. -/
def ProjectsThenUnsimplifies (f : ∀ v w, A v ⟶ B w) (d : ∀ v z, A v ⟶ A z)
    (d' : ∀ w z, B w ⟶ B z) (kept : S → Prop) (own : ∀ v u, (A v ⟶ A u) → Prop)
    (slide : ∀ w u, (B w ⟶ A u) → Prop) (homotopicToId : (∀ w z, B w ⟶ B z) → Prop) : Prop :=
  ∃ (g : ∀ v u, A v ⟶ A u) (i : ∀ u w, A u ⟶ B w) (g' : ∀ w u, B w ⟶ A u),
    let simplified := fun u₁ u => ∑ z, d u₁ z ≫ g z u
    (∀ u, kept u → g u u = 𝟙 _ ∧ (∀ v, v ≠ u → if kept v then g v u = 0 else own v u (g v u)) ∧
      ∀ v, ∑ z, d v z ≫ g z u = ∑ u₁ ∈ Finset.univ.filter kept, g v u₁ ≫ simplified u₁ u) ∧
    IsUnsimplification d' simplified kept g homotopicToId g' i ∧
      (∀ w u, kept u → slide w u (g' w u)) ∧
      ∀ v z, f v z = ∑ u ∈ Finset.univ.filter kept, g v u ≫ i u z

end Retract

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The entries `r` are those of a chain map of the complex of the diagram `X` to itself that is
homotopic to the identity. -/
def IsHomotopicToId (X : OrientedTangleDiagram [])
    (r : ∀ v z, stateObject R ω X v ⟶ stateObject R ω X z) : Prop :=
  ∃ ρ : recordComplex R ω X ⟶ recordComplex R ω X,
    Nonempty (Homotopy ρ (𝟙 _)) ∧ ∀ v z, chainEntry ρ v z = r v z

open Triangle

variable (h : Equiv.Perm (Fin 3)) (a b c : Bool)

/-- What the inclusion after the slide allows between a state of the retract and a state of the
other side: from an orthogonal state to the slid state, from the straight state to it and to
the state with the circle, a unit, at the normal state `normalCoefficient`.  Where the retract is
reached by a projection instead, the entries back take it at `ω⁻¹`, which gives the inverse. -/
def IsSlideCoefficient (ω : Rˣ) (v w : Fin 3 → Bool) (k : R) : Prop :=
  SlidesTo h v w ∧ IsUnit k ∧ (v = normalState h a b c → k = normalCoefficient h a b c ω)

end ClarkMorrisonWalker
