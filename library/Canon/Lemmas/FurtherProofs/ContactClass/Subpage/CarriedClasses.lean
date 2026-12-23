/-
Classes on given generators that are carried along by moves.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Pinned.Vertex
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.PageIn
import Canon.StatementNotions.FloerLimit

/-!
# Classes carried along by moves

A sequence of moves between two vertices of a based manifold may carry all classes on one set of
generators to classes on another one.  This is the finest way to compare the classes on the middles
of a page at two vertices; classes in the direct limit and classes that vanish are followed by it.

## Main definitions

* `FurtherProofs.ContactClass.IsMovesMap n n' m`: the map `m` is composed of the maps of moves.
* `FurtherProofs.ContactClass.CarriesClasses n T n' T'`: moves carry the classes on `T` to such on
  `T'`.
* `FurtherProofs.ContactClass.MatchesMiddles G n n' m`: the map `m` matches the classes on the
  middles of the strips `G`.

## Main results

* `FurtherProofs.ContactClass.CarriesClasses.exists_floerLimit_of_eq`: they agree in the limit.
* `FurtherProofs.ContactClass.CarriesClasses.eq_zero`: they vanish with their images.
* `FurtherProofs.ContactClass.carriesClasses_of_matchesMiddles`: moves that match the classes.
-/

open FloerAnalysis HeegaardFloer StatementNotions
open scoped Polynomial

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- The isomorphism of Floer groups is *composed of the maps of moves*. -/
inductive IsMovesMap (n : FloerVertex X f s) : ∀ n' : FloerVertex X f s,
    (n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup) → Prop
  | refl : IsMovesMap n n (.refl _ _)
  | tail {n' n'' : FloerVertex X f s} {m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}
      {e : n'.floerGroup ≃ₗ[(ZMod 2)[X]] n''.floerGroup} (h : IsMovesMap n n' m)
      (he : IsStepMap n' n'' e.toLinearMap) : IsMovesMap n n'' (m.trans e)

variable {n n' n'' : FloerVertex X f s} {m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup}

theorem IsMovesMap.trans {e : n'.floerGroup ≃ₗ[(ZMod 2)[X]] n''.floerGroup}
    (hm : IsMovesMap n n' m) (he : IsMovesMap n' n'' e) : IsMovesMap n n'' (m.trans e) := by
  induction he with
  | refl => exact hm
  | tail _ he' ih => exact ih.tail he'

/-- Sequences of moves do not change the element of the direct limit. -/
theorem IsMovesMap.floerLimit_of_apply (hm : IsMovesMap n n' m) (x : n.floerGroup) :
    FloerLimit.of n' (m x) = FloerLimit.of n x := by
  induction hm with
  | refl => rfl
  | @tail n' n'' m e _ he ih =>
    exact Eq.trans ((Submodule.Quotient.eq _).2
      (Submodule.subset_span ⟨n', n'', e.toLinearMap, m x, he, rfl⟩)) ih

/-- Moves from the vertex `n` to `n'` *carry* all classes on the generators in `T` to classes on the
generators in `T'`. -/
def CarriesClasses (n : FloerVertex X f s) (T : Set n.diagram.Generator) (n' : FloerVertex X f s)
    (T' : Set n'.diagram.Generator) : Prop :=
  ∃ m, IsMovesMap n n' m ∧ ∀ h, IsVertexClassOn n T h → IsVertexClassOn n' T' (m h)

variable {T U : Set n.diagram.Generator} {T' : Set n'.diagram.Generator}
  {T'' : Set n''.diagram.Generator}

theorem CarriesClasses.of_subset (h : T ⊆ U) : CarriesClasses n T n U :=
  ⟨_, .refl, fun _ hT => hT.mono h⟩

theorem CarriesClasses.trans (h : CarriesClasses n T n' T') (h' : CarriesClasses n' T' n'' T'') :
    CarriesClasses n T n'' T'' := by
  obtain ⟨m, hm, hT⟩ := h
  obtain ⟨e, he, hT'⟩ := h'
  exact ⟨_, hm.trans he, fun x hx => hT' _ (hT x hx)⟩

/-- The classes are carried by one move. -/
theorem CarriesClasses.of_isStepMap (h : IsStepMap n n' m.toLinearMap)
    (hT : ∀ x, IsVertexClassOn n T x → IsVertexClassOn n' T' (m x)) : CarriesClasses n T n' T' :=
  ⟨_, .tail .refl h, hT⟩

/-- **In the direct limit** the classes that are carried along stay the same. -/
theorem CarriesClasses.exists_floerLimit_of_eq (h : CarriesClasses n T n' T') {x : n.floerGroup}
    (hx : IsVertexClassOn n T x) :
    ∃ y, IsVertexClassOn n' T' y ∧ FloerLimit.of n' y = FloerLimit.of n x := by
  obtain ⟨m, hm, hT⟩ := h
  exact ⟨m x, hT x hx, hm.floerLimit_of_apply x⟩

/-- **Vanishing classes.**  If the classes to which they are carried vanish, they vanish. -/
theorem CarriesClasses.eq_zero (h : CarriesClasses n T n' T')
    (h0 : ∀ y, IsVertexClassOn n' T' y → y = 0) {x : n.floerGroup} (hx : IsVertexClassOn n T x) :
    x = 0 := by
  obtain ⟨m, -, hT⟩ := h
  exact m.map_eq_zero_iff.1 (h0 _ (hT x hx))

/-- The isomorphism `m` of Floer groups *matches the classes* on the generators through the middles
of the strips `G`. -/
def MatchesMiddles {κ : Type*} (G : κ → ℂ → X.carrier) (n n' : FloerVertex X f s)
    (m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup) : Prop :=
  ∀ h, IsVertexClassOn n (middles n.diagram G) h ↔
    IsVertexClassOn n' (middles n'.diagram G) (m h)

/-- A move whose map matches the classes on the middles carries them there and back. -/
theorem carriesClasses_of_matchesMiddles {κ : Type*} {G : κ → ℂ → X.carrier}
    (h : IsStepMap n n' m.toLinearMap) (hm : MatchesMiddles G n n' m) :
    CarriesClasses n (middles n.diagram G) n' (middles n'.diagram G) ∧
      CarriesClasses n' (middles n'.diagram G) n (middles n.diagram G) :=
  ⟨.of_isStepMap h fun x => (hm x).1, .of_isStepMap (.symm m h) fun x hx => (hm _).2 <| by
    rwa [LinearEquiv.apply_symm_apply]⟩

end FurtherProofs.ContactClass
