import Canon.Jacobi.LinkRelation
import Canon.Lemmas.Jacobi.EquivalentClass
import Canon.Lemmas.Links3.Proofs.Jacobi.TangleSpace

/-!
# Link relations

The proofs about finite type invariants impose on mixed Jacobi diagrams the link relations
`Canon.FiniteType.linkRelations`, for all legs and all colours. They span the same submodule as the
official relations `Jacobi.TangleDiagram.linkRelation`.

## Main definitions and results

* `Published3.Links.Jacobi.mixedClass`: the class of a combination of mixed diagrams before the link
  relations are imposed.
* `Published3.Links.Jacobi.map_linkRelations`: the agreement of the two submodules.
-/

noncomputable section

open Canon.FiniteType (Skeleton JacobiModule linkRelations)
open Canon.FiniteType.JacobiSpace (cls cls_of cls_rewire_swap)
open Canon.FiniteType.JacobiDiagram (recolour graft_recolour_update)
open SharedLemmasB.JacobiReading (dropLegless dropLegless_ofTangle)
open Jacobi (TangleDiagram TangleSpace BasedSpace mixedKinds)
open Jacobi.Diagram (vertexOf)

namespace Published3.Links.Jacobi

variable {R : Type*} [CommRing R] {X : Skeleton} {C : Type}

section IsListing

variable {D : Canon.FiniteType.JacobiDiagram X C} {T : TangleDiagram (Place X C)}
  {φ : Fin D.numVertices ≃ T.V} {g : Univalent D ≃ T.L} {r : Fin D.numVertices → Fin 3}

/-- A diagram with a univalent vertex in each component has the class of its numberings. -/
theorem IsListing.tangleEquiv_cls (h : IsListing D T.toSupport φ g r) :
    tangleEquiv R X C (cls R D) = TangleSpace.of R _ T := by
  refine (congrArg (toTangleSpace R X C) (dropClosed_mk D).symm).trans
    ((toTangleSpace_dropClosed _).trans ?_)
  refine (congrArg _ ((basedEquiv_mk D).trans (h.of_eq.trans ?_))).trans
    (dropLegless_ofTangle R Sum.isLeft (TangleSpace.of R _ T))
  exact (BasedSpace.ofTangle_of ..).symm

/-- The numberings of a diagram with a univalent vertex in each component have no closed
components. -/
theorem IsListing.hasNoClosedComponent (h : IsListing D T.toSupport φ g r) :
    D.HasNoClosedComponent := by
  intro w
  obtain ⟨v, rfl⟩ := φ.symm.surjective w
  obtain ⟨l, hl⟩ := T.linked_leg v
  refine ⟨g.symm l, reach_iff_linked.2 ?_⟩
  refine hl.map (E := graph D) _ (same_symm h.same).1 ?_ (.inl (v, 0)) (.inr l) rfl rfl
  rintro (⟨v, i⟩ | a) (⟨w, j⟩ | b) h <;> cases h <;> exact Relation.ReflTransGen.refl

end IsListing

variable (R X C)

/-- The class of a combination of mixed diagrams before the link relations are imposed. -/
def mixedClass :
    (Quot (TangleDiagram.EquivalentAt (mixedKinds (Sum.isLeft : X.Component → Bool) C)) →₀ R) →ₗ[R]
      TangleSpace R (starredKinds X C) :=
  Finsupp.linearCombination R (Quot.lift (TangleSpace.of R _) fun _ _ ⟨f, g, r, h, hl⟩ =>
    (TangleSpace.of_eq_of_turnMap f g r h fun s => by
      rcases s with x | y
      exacts [hl (.inl x), hl (.inr y)]).symm)

variable {R X C}

/-- A link relation of a numbered diagram is, up to sign, an official one. -/
theorem IsListing.mixedClass_linkRelation [DecidableEq C]
    {D : Canon.FiniteType.JacobiDiagram X C} {T : TangleDiagram (Place X C)}
    {φ : Fin D.numVertices ≃ T.V} {g : Univalent D ≃ T.L} {r : Fin D.numVertices → Fin 3}
    (h : IsListing D T.toSupport φ g r) {a : Fin D.numLegs} {y : C}
    {ℓ : {l : T.L // l ∈ T.legs (.inr y)}} (ha : g (.inr a) = ℓ.1) :
    mixedClass R X C (T.linkRelation R Sum.isLeft y ℓ) =
      -tangleEquiv R X C (∑ b : {b : Fin D.numLegs // b ≠ a ∧ D.colour b = y},
        cls R (D.graft a b b.2.1)) := by
  have hne (b : {b : Fin D.numLegs // b ≠ a ∧ D.colour b = y}) : g (.inr b.1) ≠ ℓ.1 :=
    fun h => b.2.1 (Sum.inr_injective (g.injective (h.trans ha.symm)))
  rw [TangleDiagram.linkRelation, map_sum, map_sum, ← Finset.sum_neg_distrib]
  refine (Fintype.sum_of_injective (fun b => ⟨g (.inr b.1), hne b⟩) (fun b c hbc => ?_) _ _
    (fun v hv => ?_) fun b => ?_).symm
  · exact Subtype.ext (Sum.inr_injective (g.injective (congrArg Subtype.val hbc)))
  · rw [if_neg, map_zero]
    refine fun hy => hv ?_
    obtain ⟨v, hva⟩ := v
    obtain ⟨b, rfl⟩ := g.surjective v
    have hb := h.mem_legs.1 hy
    rcases b with b | b
    · cases hb
    · exact ⟨⟨b, fun h => hva (h ▸ ha), Sum.inr_injective hb⟩, rfl⟩
  · obtain ⟨φ', g', r', h'⟩ := h.graft b.2.1 rfl ha (hne b)
    have hb : g (.inr b.1) ∈ T.legs (.inr y) := h.mem_legs.2 (congrArg Sum.inr b.2.2)
    rw [if_pos hb, ← map_neg, ← cls_rewire_swap _ _ (by decide : (0 : Fin 3) ≠ 1)]
    refine (IsListing.tangleEquiv_cls (T := T.fuse _ _ (hne b)) h').trans ?_
    rw [mixedClass, Finsupp.linearCombination_single, one_smul]

/-- The link relations of the proofs and the official ones span the same submodule. -/
theorem map_linkRelations [DecidableEq C] :
    (linkRelations R (X := X) (C := C)).map (tangleEquiv R X C).toLinearMap =
      Submodule.span R {v | ∃ (T : TangleDiagram (Place X C)) (y : C)
        (ℓ : {l : T.L // l ∈ T.legs (.inr y)}),
        v = mixedClass R X C (T.linkRelation R Sum.isLeft y ℓ)} := by
  rw [linkRelations, Submodule.map_span]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨_, ⟨D, a, y, h, hD, rfl⟩, rfl⟩
    let D' := D.recolour (Function.update D.colour a y)
    let a' : Fin D'.numLegs := a
    have hc : D'.colour a' = y := Function.update_self (β := fun _ => C) a y D.colour
    have hc' (b : Fin D.numLegs) (hb : b ≠ a) : D'.colour b = D.colour b :=
      Function.update_of_ne (β := fun _ => C) hb y D.colour
    let e : {b // b ≠ a' ∧ D'.colour b = y} ≃ {b // b ≠ a ∧ D.colour b = y} :=
      { toFun := fun b => ⟨b.1, b.2.1, (hc' b.1 b.2.1).symm.trans b.2.2⟩
        invFun := fun b => ⟨b.1, b.2.1, (hc' b.1 b.2.1).trans b.2.2⟩ }
    have ha : .inr a' ∈ (tangle D' hD).legs (.inr y) :=
      ((IsListing.self D').mem_legs (a := .inr a')).2 (congrArg Sum.inr hc)
    refine neg_mem_iff.1 (Submodule.subset_span ⟨tangle D' hD, y, ⟨.inr a', ha⟩, Eq.symm ?_⟩)
    refine ((IsListing.self D').mixedClass_linkRelation rfl).trans (congrArg (fun x => -x)
      (congrArg _ (Fintype.sum_equiv e _ _ fun b => ?_)))
    exact (congrArg _ (graft_recolour_update D a b.1 b.2.1 y)).trans (cls_of _)
  · rintro _ ⟨T, y, ℓ, rfl⟩
    obtain ⟨D, φ, g, h⟩ := exists_isListing T.toSupport 0
    obtain ⟨x | a, ha⟩ := g.surjective ℓ.1
    · cases h.mem_legs.1 (ha ▸ ℓ.2)
    have hD := h.hasNoClosedComponent
    rw [SetLike.mem_coe, h.mixedClass_linkRelation ha]
    refine neg_mem (Submodule.subset_span ⟨_, ⟨D, a, y, fun b => ?_, hD, rfl⟩, ?_⟩)
    · exact (D.hasNoClosedComponent_graft a b b.2.1).2 hD
    · exact congrArg _ (Finset.sum_congr rfl fun b _ => (cls_of _).symm)

end Published3.Links.Jacobi
