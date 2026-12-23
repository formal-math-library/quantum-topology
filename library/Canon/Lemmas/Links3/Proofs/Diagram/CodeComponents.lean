import Canon.Bridge.Proofs.Diagram.CodeInvariants
import Canon.Bridge.Proofs.Diagram.OfLinkDiagram

/-!
# Components of link diagrams and their writhes

The components of a code `Canon.UnorientedDiagram` are sets of slots together with the free
circles; those of an official code `Diagram.PD` are classes of darts together with the loops.
Whenever the slots of the one are the darts of the other, the components correspond in exactly one
way that respects slots and free circles, and then the self-writhe of a component is its linking
number with itself.

## Main results

* `Published3.Links.existsUnique_component_equiv_ofUnoriented`,
  `existsUnique_component_equiv_toUnoriented`: the components agree.
* `Published3.Links.selfWrithe_toLinkDiagram`, `linking_ofLinkOrientation_self`: the writhes of the
  components agree.
* `Published3.Links.toLinkDiagram_ofUnoriented`: every planar code is a translated official one.
-/

open Diagram.PD

namespace Published3.Links

/-- If the slots of a code name the darts of an official code, so that edges, passages straight
through the crossings and the numbers of free circles agree, then there is exactly one bijection
of the components that sends the component through a dart to the component through its slot, and
each loop to the free circle of the same number. -/
theorem existsUnique_component_equiv (P : Diagram.PD) (D : Canon.UnorientedDiagram)
    (τ : Fin D.numCrossings × Fin 4 ≃ P.Dart) (hedge : ∀ x, τ (D.edge x) = P.edge (τ x))
    (hopp : ∀ x, τ (D.opposite x) = P.opp (τ x)) (hloops : P.loops = D.numFreeCircles) :
    ∃! e : P.Component ≃ D.Component, (∀ x, e (P.componentOf (τ x)) = D.componentOf x) ∧
      ∀ k, e (P.loopComponent k) = Sum.inr (Fin.cast hloops k) := by
  have hiff : ∀ x y, P.componentOf (τ x) = P.componentOf (τ y) ↔
      D.componentOf x = D.componentOf y := by
    refine fun x y => ⟨fun h => ?_, fun h => ?_⟩
    · have := P.eq_of_componentOf_eq (fun d => D.componentOf (τ.symm d)) (fun d => ?_)
        (fun d => ?_) h
      · simpa using this
      · obtain ⟨z, rfl⟩ := τ.surjective d
        rw [← hedge, τ.symm_apply_apply, τ.symm_apply_apply, D.componentOf_edge]
      · obtain ⟨z, rfl⟩ := τ.surjective d
        rw [← hopp, τ.symm_apply_apply, τ.symm_apply_apply, D.componentOf_opposite]
    · rw [D.componentOf_eq_iff] at h
      induction h with
      | rel a b h =>
        rcases h with rfl | rfl
        · rw [hedge, P.componentOf_edge]
        · rw [hopp, P.componentOf_opp]
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih ih' => exact ih.trans ih'
  let f : Quotient P.componentSetoid → {S // S ∈ Finset.univ.image D.componentSlots} :=
    Quotient.lift (fun d => ⟨D.componentSlots (τ.symm d),
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩) fun a b hab => by
        have h := (hiff (τ.symm a) (τ.symm b)).1 (by
          simpa [componentOf_eq_iff_rel] using hab)
        exact Sum.inl_injective h
  have hf : Function.Bijective f := by
    refine ⟨fun p q h => ?_, fun S => ?_⟩
    · induction p, q using Quotient.inductionOn₂ with | _ a b => ?_
      have h' := (hiff (τ.symm a) (τ.symm b)).2 (congrArg Sum.inl h)
      exact Quotient.sound (by simpa [componentOf_eq_iff_rel] using h')
    · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 S.2
      exact ⟨Quotient.mk _ (τ x),
        Subtype.ext ((congrArg D.componentSlots (τ.symm_apply_apply x)).trans hx)⟩
  refine ⟨Equiv.sumCongr (Equiv.ofBijective f hf) (finCongr hloops), ⟨fun x => ?_, fun k => rfl⟩,
    fun e he => Equiv.ext ?_⟩
  · exact congrArg Sum.inl (Subtype.ext (congrArg D.componentSlots (τ.symm_apply_apply x)))
  · rintro (q | k)
    · induction q using Quotient.inductionOn with | _ d => ?_
      obtain ⟨x, rfl⟩ := τ.surjective d
      exact (he.1 x).trans
        (congrArg Sum.inl (Subtype.ext (congrArg D.componentSlots (τ.symm_apply_apply x)))).symm
    · exact he.2 k

/-- **The components agree**: the components of a planar code correspond to those of the official
code read from it, the component through a slot to the component through the dart with the same
name, and the free circles to the loops, in exactly one way. -/
theorem existsUnique_component_equiv_ofUnoriented (D : Canon.UnorientedDiagram)
    (h : D.IsPlanar) :
    ∃! e : (ofUnoriented D h).Component ≃ D.Component,
      (∀ x : Fin D.numCrossings × Fin 4, e ((ofUnoriented D h).componentOf x) = D.componentOf x) ∧
        ∀ k, e ((ofUnoriented D h).loopComponent k) = Sum.inr k :=
  existsUnique_component_equiv (ofUnoriented D h) D (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) rfl

/-- **The components agree**: the components of an official code correspond to those of the code
`P.toUnoriented`, in which the over strands lie on the odd slots, in exactly one way that respects
darts and free circles. -/
theorem existsUnique_component_equiv_toUnoriented (P : Diagram.PD) :
    ∃! e : P.Component ≃ P.toUnoriented.Component,
      (∀ x, e (P.componentOf (P.slotMap x)) = P.toUnoriented.componentOf x) ∧
        ∀ k, e (P.loopComponent k) = Sum.inr k :=
  existsUnique_component_equiv P P.toUnoriented P.slotMap P.slotMap_edge_toUnoriented
    (fun _ => Prod.ext rfl (add_right_comm _ _ _)) rfl

/-- Every oriented planar code is the translation of an official one, so that statements on
`Diagram.PD.toLinkDiagram` speak of all planar codes. -/
theorem toLinkDiagram_ofUnoriented (D : Canon.LinkDiagram) (h : D.IsPlanar) :
    (ofUnoriented D.toUnorientedDiagram h).toLinkDiagram (ofLinkOrientation D h) = D := by
  have hx : ∀ y : Fin D.numCrossings × Fin 4,
      (ofUnoriented D.toUnorientedDiagram h).slotDart (ofLinkOrientation D h) y = y := fun y =>
    Prod.ext rfl (zero_add ((ZMod.finEquiv 4) y.2))
  have he : ((ofUnoriented D.toUnorientedDiagram h).toLinkDiagram (ofLinkOrientation D h)).edge =
      D.edge := Equiv.ext fun x => by
    have he := slotDart_toLinkDiagram_edge (ofUnoriented D.toUnorientedDiagram h)
      (ofLinkOrientation D h) x
    exact ((hx _).symm.trans he).trans (congrArg D.edge (hx x))
  have hp : ((ofUnoriented D.toUnorientedDiagram h).toLinkDiagram
      (ofLinkOrientation D h)).isPositive = D.isPositive := funext fun c => by
    show ((false == D.isPositive c) != true) = D.isPositive c
    cases D.isPositive c <;> rfl
  obtain ⟨⟨m, k, e, he₁, he₂⟩, p, hp'⟩ := D
  have key : ∀ (e' : Equiv.Perm (Fin m × Fin 4)) (h₁ : ∀ x, e' (e' x) = x) (h₂ : ∀ x, e' x ≠ x)
      (p' : Fin m → Bool) (h₃ : _), e' = e → p' = p →
        (⟨⟨m, k, e', h₁, h₂⟩, p', h₃⟩ : Canon.LinkDiagram) = ⟨⟨m, k, e, he₁, he₂⟩, p, hp'⟩ := by
    rintro _ _ _ _ _ rfl rfl
    rfl
  exact key _ _ _ _ _ he hp
/-- **The writhes of the components agree**: the self-writhe of a component of an oriented
official code, translated by `Diagram.PD.toLinkDiagram`, is the linking number of the component
with itself. -/
theorem selfWrithe_toLinkDiagram (P : Diagram.PD) (o : P.Orientation) (a : P.Component) :
    (P.toLinkDiagram o).selfWrithe (P.componentEquiv o a) = P.linking o a a :=
  P.selfWrithe_of_componentEquiv (P.componentEquiv_componentOf_dart o) a

/-- **The writhes of the components agree**: for every oriented planar code, the linking number of
a component with itself in the official code read from it is the self-writhe of that component. -/
theorem linking_ofLinkOrientation_self (D : Canon.LinkDiagram) (h : D.IsPlanar)
    {e : (ofUnoriented D.toUnorientedDiagram h).Component ≃ D.Component}
    (he : ∀ x : Fin D.numCrossings × Fin 4,
      e ((ofUnoriented D.toUnorientedDiagram h).componentOf x) = D.componentOf x)
    (a : (ofUnoriented D.toUnorientedDiagram h).Component) :
    (ofUnoriented D.toUnorientedDiagram h).linking (ofLinkOrientation D h) a a =
      D.selfWrithe (e a) := by
  classical
  simp only [linking, Canon.LinkDiagram.selfWrithe, Finset.sum_filter]
  refine Finset.sum_congr rfl fun (c : Fin D.numCrossings) _ => ?_
  have h₁ : D.componentAt (c, true) =
      e ((ofUnoriented D.toUnorientedDiagram h).overComponent c) := by
    refine Eq.trans ?_ (he (c, 1)).symm
    cases hp : D.isPositive c
    · simp [Canon.LinkDiagram.componentAt, Canon.LinkDiagram.inSlot, hp]
    · simp only [Canon.LinkDiagram.componentAt, Canon.LinkDiagram.inSlot, hp, if_true]
      exact D.componentOf_opposite (c, 1)
  have h₀ : D.componentAt (c, false) =
      e ((ofUnoriented D.toUnorientedDiagram h).underComponent c) :=
    (he (c, 0)).symm
  refine if_congr ?_ (sign_ofLinkOrientation D h c) rfl
  rw [h₀, h₁, e.apply_eq_iff_eq, e.apply_eq_iff_eq, and_comm]

end Published3.Links
