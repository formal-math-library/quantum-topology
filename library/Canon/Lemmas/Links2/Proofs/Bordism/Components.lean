import Canon.Bridge.Proofs.Surface.EulerChar
import Canon.Lemmas.Bordism.SurfaceTypeStep
import Canon.Lemmas.Links2.Proofs.Bordism.BoundaryInclusion
import Canon.Other.Proofs.Lemmas.TQFT.Surface.ComponentData
import Canon.Published2.Bordism.Components

/-!
# The components of a bordism, their ends and genera

A two-dimensional bordism `W` of the proofs and the official bordism `official W` have the same
points, hence the same components.  Along this bijection the ends and the genera of the components
agree.

## Main definitions

* `Published2.Links.Bordism.componentEquiv W`: the components of `W` as those of `official W`.

## Main results

* `Published2.Links.Bordism.boundaryInclusion_inl`,
  `Published2.Links.Bordism.boundaryInclusion_inr`: the zero sections `inSection` and `outSection`
  are the official inclusion of the boundary.
* `Published2.Links.Bordism.inComponent_official`, `Published2.Links.Bordism.outComponent_official`:
  the component of an end.
* `Published2.Links.Bordism.isComponentGenus_iff`: the genera.  The proofs read them off the Euler
  characteristic, the official notion off the classification of surfaces.
-/

open Set Function

noncomputable section

namespace Published2.Links.Bordism

variable {X Y : Canon.ClosedOrientedManifold 1} (W : Canon.Bordism X Y)

/-- The zero section of the incoming end is the official inclusion of the boundary on the incoming
manifold. -/
theorem boundaryInclusion_inl (x : X.carrier) :
    Published2.Bordism.boundaryInclusion (official W) (.inl x) = officialPoint W (W.inSection x) :=
  boundaryInclusion_official W (.inl x)

/-- The zero section of the outgoing end is the official inclusion of the boundary on the outgoing
manifold. -/
theorem boundaryInclusion_inr (y : Y.carrier) :
    Published2.Bordism.boundaryInclusion (official W) (.inr y) = officialPoint W (W.outSection y) :=
  boundaryInclusion_official W (.inr y)

/-- The components of a bordism of the proofs are those of the official bordism: the component of a
point corresponds to the component of the same point. -/
def componentEquiv : ConnectedComponents W.carrier ≃ ConnectedComponents (official W).carrier :=
  Canon.TQFT.Labelling.componentsEquiv (officialDiffeomorph W).toHomeomorph

/-- The component of a point corresponds to the component of the same point. -/
theorem componentEquiv_mk (w : W.carrier) :
    componentEquiv W (ConnectedComponents.mk w) = ConnectedComponents.mk (officialPoint W w) :=
  rfl

/-- The component of the bordism at a component of its incoming end is the official one. -/
theorem inComponent_official (c : ConnectedComponents X.carrier) :
    Published2.Bordism.inComponent (official W) c = componentEquiv W (W.inComponent c) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  exact congrArg ConnectedComponents.mk (boundaryInclusion_inl W x)

/-- The component of the bordism at a component of its outgoing end is the official one. -/
theorem outComponent_official (c : ConnectedComponents Y.carrier) :
    Published2.Bordism.outComponent (official W) c = componentEquiv W (W.outComponent c) := by
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
  exact congrArg ConnectedComponents.mk (boundaryInclusion_inr W y)

/-- The circles of the two ends in a component of the official bordism are those of the incoming and
of the outgoing end in the component of the bordism of the proofs. -/
theorem endCount_official (c : ConnectedComponents W.carrier) :
    (official W).endCount (componentEquiv W c) =
      Nat.card {s // W.inComponent s = c} + Nat.card {s // W.outComponent s = c} := by
  have : ∀ Z : Canon.ClosedOrientedManifold 1, Finite (ConnectedComponents Z.carrier) := fun Z =>
    inferInstanceAs
      (Finite (ConnectedComponents (BordismB.ClosedOrientedManifold.ofOther Z).carrier))
  rw [BordismB.endCount, Nat.card_congr (Equiv.subtypeSum (α := ConnectedComponents X.carrier)
    (β := ConnectedComponents Y.carrier)), Nat.card_sum]
  refine congrArg₂ _ (Nat.card_congr (Equiv.subtypeEquivRight fun s => ?_))
    (Nat.card_congr (Equiv.subtypeEquivRight fun s => ?_))
  · rw [BordismB.mk_endCircles_inl, ← (componentEquiv W).injective.eq_iff, ← inComponent_official]
    rfl
  · rw [BordismB.mk_endCircles_inr, ← (componentEquiv W).injective.eq_iff, ← outComponent_official]
    rfl

/-- A function on the components of the official bordism gives their genera, in the official sense,
exactly when on the components of the bordism of the proofs it satisfies the formula for the Euler
characteristic by which the proofs define the genera. -/
theorem isComponentGenus_iff (g : ConnectedComponents (official W).carrier → ℕ) :
    Published2.Bordism.IsComponentGenus (official W) g ↔
      W.IsComponentGenus (g ∘ componentEquiv W) := by
  -- both say that `g` is the genus of the classification of surfaces
  have h₁ : Published2.Bordism.IsComponentGenus (official W) g ↔
      ∀ c, g c = (official W).genus c :=
    forall_congr' fun c => ⟨fun ⟨n, hn⟩ => hn.genus_unique ((official W).isTyped c),
      fun h => ⟨_, h ▸ (official W).isTyped c⟩⟩
  rw [h₁, ← (componentEquiv W).forall_congr_right]
  refine forall_congr' fun c => ?_
  let e := (officialDiffeomorph W).toHomeomorph
  have hset : e ⁻¹' (ConnectedComponents.mk ⁻¹' {componentEquiv W c}) =
      (ConnectedComponents.mk ⁻¹' {c} : Set W.carrier) :=
    Set.ext fun w => (componentEquiv W).injective.eq_iff (a := ConnectedComponents.mk w) (b := c)
  have hχ := (((official W).isTyped (componentEquiv W c)).hasEulerChar.of_homeomorph
    (Canon.preimageHomeomorph e _).symm).of_homeomorph (Homeomorph.setCongr hset)
  rw [endCount_official] at hχ
  push_cast at hχ
  constructor
  · intro h
    rw [comp_apply, h, sub_sub]
    exact hχ
  · intro h
    have := hχ.unique h
    rw [comp_apply] at this
    omega

end Published2.Links.Bordism
