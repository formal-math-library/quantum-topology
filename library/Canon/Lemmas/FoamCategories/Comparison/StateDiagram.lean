/-
The homology of a diagram as the homology of a complex of its resolutions.
-/
import Canon.Lemmas.FoamCategories.Comparison.StateSplits

/-!
# The resolutions of a diagram

A tuple of states of the crossings of a diagram turns its factors into those of webs, and two
tuples that differ at one crossing have a step between these.

* `FoamCat.ColouredKR.Place`: an arc or a crossing.
* `FoamCat.ColouredKR.Place.split`: its splitting by states.
* `FoamCat.ColouredKR.resolution`: the factors of webs of a tuple of states.
* `FoamCat.ColouredKR.resolutionStep`: `δ` between the factors of two tuples.
-/

noncomputable section

namespace FoamCat.ColouredKR

open MvPolynomial CategoryTheory

variable {k P : Type} {colP : P → ℕ}

variable (colP) in
/-- An arc or a crossing between marks. -/
abbrev Place : Type :=
  Arc colP ⊕ Corners colP

/-- The states of an arc or a crossing. -/
abbrev Place.State : Place colP → Type
  | .inl _ => Unit
  | .inr C => CrossingState C.1 C.2.1

instance Place.fintypeState : ∀ q : Place colP, Fintype q.State
  | .inl _ => inferInstanceAs (Fintype Unit)
  | .inr C => inferInstanceAs (Fintype (CrossingState C.1 C.2.1))

/-- The homological degree of a state. -/
def Place.degree : ∀ q : Place colP, q.State → ℤ
  | .inl _, _ => 0
  | .inr C, t => stateDegree C.2.2.1 t

/-- The shift of parity of a place. -/
def Place.parityShift : Place colP → ZMod 2
  | .inl _ => 0
  | .inr C => commonColour C.1 C.2.1

/-- The shift of the quantum degree of a state. -/
def Place.qShift (N : ℕ) : ∀ q : Place colP, q.State → ℤ
  | .inl _, _ => 0
  | .inr C, t => signOf C.2.2.1 *
      ((commonColour C.1 C.2.1 : ℤ) * (N + 1 - commonColour C.1 C.2.1) -
        ((C.2.1 : ℤ) - (t.1 : ℕ)))

variable [CommRing k] (N : ℕ)
  (χ : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
    (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k)

/-- The factor of an arc or a crossing. -/
def Place.factor : Place colP → Factor k (Σ p, Fin (colP p))
  | .inl A => A.factor k N
  | .inr C => Factor.ofCrossing N C.1 C.2.1 C.2.2.1 (χ C.1 C.2.1 C.2.2.1) C.2.2.2.1 C.2.2.2.2

variable (k) in
/-- The factor of the web of a state. -/
def Place.web : ∀ q : Place colP, q.State → Factor k (Σ p, Fin (colP p))
  | .inl A, _ => A.factor k N
  | .inr C, t => Factor.ofWeb k N (crossingWeb C.1 C.2.1 t) C.2.2.2.1 C.2.2.2.2

/-- The state of a basis element. -/
def Place.stateOf : ∀ q : Place colP, (q.factor N χ).Gen → q.State
  | .inl _, _ => ()
  | .inr _, g => g.1

/-- The homological degree of a basis element is that of its state. -/
theorem Place.homDegree_eq : ∀ (q : Place colP) (g : (q.factor N χ).Gen),
    (q.factor N χ).homDegree g = q.degree (q.stateOf N χ g)
  | .inl _, _ => rfl
  | .inr _, _ => rfl

/-- `d` keeps the states. -/
theorem Place.stateOf_d : ∀ (q : Place colP) (g h : (q.factor N χ).Gen),
    (q.factor N χ).d g h ≠ 0 → q.stateOf N χ h = q.stateOf N χ g
  | .inl _, _, _, _ => rfl
  | .inr C, g, h, hne => by
    classical
    by_contra e
    refine hne (Finsupp.mapDomain_of_notMem_range _ _ ?_)
    rintro ⟨u, rfl⟩
    exact e rfl

/-- The basis of a factor at a state is that of the web of the state. -/
def Place.stateEquiv : ∀ (q : Place colP) (t : q.State),
    ((q.factor N χ).restrict fun g => q.stateOf N χ g = t).Gen ≃ (q.web k N t).Gen
  | .inl _, _ => Equiv.subtypeUnivEquiv fun _ => rfl
  | .inr _, t => crossingStateEquiv t

/-- A factor at a state is the web of the state, shifted. -/
theorem Place.stateEquiv_spec : ∀ (q : Place colP) (t : q.State)
    (g : ((q.factor N χ).restrict fun g => q.stateOf N χ g = t).Gen),
    (q.web k N t).d (q.stateEquiv N χ t g) =
        (((q.factor N χ).restrict fun g => q.stateOf N χ g = t).d g).mapDomain
          (q.stateEquiv N χ t) ∧
      (q.web k N t).parity (q.stateEquiv N χ t g) =
        ((q.factor N χ).restrict fun g => q.stateOf N χ g = t).parity g + q.parityShift ∧
      (q.web k N t).homDegree (q.stateEquiv N χ t g) =
        ((q.factor N χ).restrict fun g => q.stateOf N χ g = t).homDegree g + -q.degree t ∧
      (q.web k N t).qDegree (q.stateEquiv N χ t g) =
        ((q.factor N χ).restrict fun g => q.stateOf N χ g = t).qDegree g + -q.qShift N t
  | .inl A, t, g => by
    classical
    refine ⟨Finsupp.ext fun h => ?_, (add_zero _).symm, ?_, ?_⟩
    · exact (Finsupp.mapDomain_apply
        (f := (Equiv.subtypeUnivEquiv (p := fun _ : (A.factor k N).Gen => () = t) fun _ => rfl))
        (Equiv.injective _)
        (((A.factor k N).d g.1).subtypeDomain fun _ => () = t) ⟨h, rfl⟩).symm
    · exact (add_zero _).symm
    · exact (add_zero _).symm
  | .inr _, t, g => crossingStateEquiv_spec t g

/-- An arc or a crossing split by its states. -/
abbrev Place.split (q : Place colP) : StateSplit (q.factor N χ) q.State where
  state := q.stateOf N χ
  degree := q.degree
  parityShift := q.parityShift
  qShift := q.qShift N
  term := q.web k N
  equiv := q.stateEquiv N χ
  homDegree_eq := q.homDegree_eq N χ
  state_d := q.stateOf_d N χ
  equiv_spec := q.stateEquiv_spec N χ

variable {m : ℕ} (q : Fin m → Place colP)

/-- The factors of the webs of a tuple of states. -/
abbrev resolution (τ : ∀ l, (q l).State) : Fin m → Factor k (Σ p, Fin (colP p)) :=
  fun l => (q l).web k N (τ l)

/-- The family of the factors of the places. -/
abbrev placeFamily : Fin m → Factor k (Σ p, Fin (colP p)) :=
  fun l => (q l).factor N χ

/-- The tuple of the basis of a tuple of webs among those of the factors. -/
def resolutionGen (τ : ∀ l, (q l).State) (g : ∀ l, (resolution (k := k) N q τ l).Gen) :
    ∀ l, (placeFamily N χ q l).Gen :=
  splitGen (fun l => (q l).split N χ) τ g

/-- `δ` between the factors of two tuples of states. -/
def resolutionStep (τ τ' : ∀ l, (q l).State) :
    Total (resolution (k := k) N q τ) →ₗ[MvPolynomial (Σ p, Fin (colP p)) k]
      Total (resolution (k := k) N q τ') :=
  splitStep (fun l => (q l).split N χ) τ τ'

variable {N χ q}

section Diagram

open Diagram.Layered

variable {n : ℕ} (D : LinkDiagram n)
  (χ : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
    (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k)

/-- The places of a diagram. -/
def diagramPlaces : List (Place (pointColour D)) :=
  (arcs D).map Sum.inl ++ (crossings D).map Sum.inr

end Diagram

end FoamCat.ColouredKR

end
