/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Assembly.Proofs.Step
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedSteps.Proofs.Isotopy
import Canon.Lemmas.FurtherTheorems.TangleCobordism.OneMark.ErasedFactors

/-!
# The class of a resting tangle

While a tangle rests, the closed part of its cobordism is one between two projections of one closed
link.  With the same marks on both projections its class is that of the identity inside, tensored
with the identity outside.

## Main results

* `FurtherTheorems.TangleCobordism.exists_extends_id_of_isMovedBy`.
-/

open KhovanovRozansky MatrixFactorization FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool}

section Identity

variable {X : Σ P : Diagram.PD, P.Orientation} {D₀ D : MarkedCode ε} {m : LinkMarking X}

/-- The identity is a morphism, with any part of the diagram outside. -/
theorem ClosureDatum.isInsideMap_id (c : ClosureDatum D₀ D m) (h : ∀ l, 0 < D.marking.loopMarks l)
    {R : D.Mark → D.Mark → Prop} (hR : ∀ x y, R x y → x = y) :
    TangleMovie.IsInsideMap R n 0 0 (LinearMap.id : D.Chain n →ₗ[ℚ] D.Chain n) := by
  rw [TangleMovie.IsInsideMap, zero_add, CharTwo.add_self_eq_zero]
  refine ⟨⟨fun x y hxy v => hR x y hxy ▸ rfl, fun r s hrs e g g' v => ?_⟩, fun e i j v hv => ?_,
    fun v => ?_, 0, ⟨fun _ _ _ _ => by simp, fun _ _ _ _ _ _ _ => by simp⟩,
    fun _ _ _ _ _ _ _ h => by simp at h, fun v => ?_⟩
  · obtain rfl := c.eq_of_ends_eq h (List.forall₂_eq_eq_eq ▸ hrs.2.imp hR)
    simp [paritySign]
  · simpa using hv
  · simp [paritySign]
  · simp

/-- The identity is assigned to an isotopy of the plane that keeps all marks. -/
theorem ClosureDatum.isAssignedMap_id (c : ClosureDatum D₀ D m)
    (h : ∀ l, 0 < D.marking.loopMarks l) :
    TangleMovie.IsAssignedMap (Eq : D.Mark → D.Mark → Prop) n (some .isotopy) LinearMap.id := by
  have h0 : ∀ {R : D.Mark → D.Mark → Prop} {Q : D.Position → D.Position → Prop},
      TangleMovie.IsNullHomotopic R Q n
        ((LinearMap.id : D.Chain n →ₗ[ℚ] _) ∘ₗ LinearMap.id - LinearMap.id) :=
    ⟨0, 0, ⟨fun _ _ _ _ => by simp, fun _ _ _ _ _ _ _ => by simp⟩,
      fun _ _ _ _ _ _ _ h => by simp at h, fun _ => by simp,
      ⟨fun _ _ _ _ => by simp, fun _ _ _ _ _ _ _ => by simp⟩,
      fun _ _ _ _ _ _ _ h => by simp at h, fun _ => by simp⟩
  exact ⟨c.isInsideMap_id h fun _ _ => id, LinearMap.id, c.isInsideMap_id h fun _ _ => Eq.symm,
    h0, h0⟩

end Identity

variable {ι ι' : Type*} [Finite ι] [Finite ι'] {F G : Frame ε}

/-- **The class of a rest**: where a closed tangle rests, the identity of the inside, tensored with
that of the outside, has the class of the cobordism. -/
theorem exists_extends_id_of_isMovedBy {X Y : Σ P : Diagram.PD, P.Orientation} (hn : 0 < n)
    {K : Knot.Frame X} {K' : Knot.Frame Y} {E : Knot.LinkCobordism K.link K'.link}
    {M : PlacedMarks (framePlacement K) ι} {M' : PlacedMarks (framePlacement K') ι'}
    {c : ClosureDatum F.diagram G.diagram M.linkMarking}
    {c' : ClosureDatum F.diagram G.diagram M'.linkMarking} (hM : IsClosedMarks M c)
    (hM' : IsClosedMarks M' c') (h : IsMovedBy K K' E id) :
    ∃ g : M.linkMarking.Chain n →ₗ[ℚ] M'.linkMarking.Chain n,
      c.Extends c' LinearMap.id g ∧ HasClass g (linkClass hn E) := by
  obtain ⟨s, hk, hs, hm⟩ := exists_markedRest hM hM' h
  obtain ⟨g, hg⟩ := c.exists_extends c' (LinearMap.id : G.diagram.Chain n →ₗ[ℚ] _) fun _ _ => rfl
  refine ⟨g, hg, hasClass_of_isMadeBy hn hs (by rw [hk]; exact Knot.MoveKind.noConfusion) hm ?_⟩
  rw [hk]
  exact hg.isLocallyAssignedMap _ F.isPlaced.2.2.1 G.isPlaced.2.2.1 G.isPlaced.2.2.1
    (c.isAssignedMap_id G.isPlaced.2.2.1)
    ⟨hm.1, hm.2.1, fun r r' h => ⟨(hm.2.2.1 r r' h).1, (hm.2.2.1 r r' h).2.1⟩, hm.2.2.2.1,
      hm.2.2.2.2.1⟩ (hk ▸ hm.2.2.2.2.2.2.2)

end FurtherTheorems.TangleCobordism
