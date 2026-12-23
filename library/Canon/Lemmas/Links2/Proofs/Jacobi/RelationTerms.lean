import Canon.Lemmas.Links2.Proofs.Jacobi.Graft
import Canon.Lemmas.Links2.Proofs.Jacobi.Relators
import Canon.Lemmas.Links2.Proofs.Jacobi.Spaces
import Canon.Published2.JacobiRelation

/-!
# The terms of the relations between Jacobi diagrams

The proofs exchange or merge two neighbouring points of the skeleton of a numbered Jacobi diagram,
and attach the edge of a leg to the edge of another one. These are the official operations on
univalent vertices of a diagram with lists of legs, and the relations between the diagrams of a
class span the same combinations.

Such a class `P` has to contain all terms of a relation when it contains one of them, as the classes
of the proofs do. The official diagrams with lists of legs have no closed component. For classes of
diagrams with closed components, such as the class of all diagrams, the official relations are the
relators `JacobiDiagram.Relator`.

## Main statements

* `Published2.Links.Jacobi.exchangeLegs_swapPoints`: exchanging two neighbouring points.
* `Published2.Links.Jacobi.attachLeg_mergePoints`: merging two neighbouring points.
* `Published2.Links.Jacobi.attachLeg_graft`: attaching the edge of a leg to the edge of another one.
* `Published2.Links.Jacobi.mem_jacobiRelationSubmodule_iff`: the relations in a class of diagrams
  without closed components.
* `Published2.Links.Jacobi.mem_jacobiRelationSubmodule_iff_relator`: the relations in any class.
-/

noncomputable section

open Jacobi Canon.FiniteType Canon.FiniteType.JacobiDiagram

namespace Published2.Links.Jacobi

variable {X : Skeleton} {C : Type} {T : TangleDiagram (X.Component ⊕ C)} {D : JacobiDiagram X C}
  {x : X.Component} {l₁ l₂ : List T.L} {p q : T.L}

/-- **Exchanging two neighbouring points** of the skeleton, in the sense of the proofs, is the
official exchange of the places of two univalent vertices, if these follow each other on a component
of the skeleton: if `T` is the numbered diagram `D`, then the diagrams with the points exchanged are
the same. -/
theorem exchangeLegs_swapPoints (m : Matching T D) (hl : T.legs (.inl x) = l₁ ++ p :: q :: l₂) :
    Nonempty (Matching (JacobiRelation.exchangeLegs T p q)
      (D.swapPoints x l₁.length (m.lt_numPoints hl))) :=
  m.swapPoints hl

/-- **Merging two neighbouring points** of the skeleton, in the sense of the proofs, is the official
attaching of the edge at the second one to the edge at the first one. -/
theorem attachLeg_mergePoints (m : Matching T D) (hl : T.legs (.inl x) = l₁ ++ p :: q :: l₂)
    (hpq : p ≠ q) : Nonempty (Matching (JacobiRelation.attachLeg T p q hpq)
      (D.mergePoints x l₁.length (m.lt_numPoints hl))) :=
  m.mergePoints hl hpq

/-- **Attaching the edge of a leg `q` to the edge of another leg `p`**, in the sense of the proofs,
is the official operation with the other cyclic order at the new vertex, that is up to a sign, which
is the same for all terms of a link relation. -/
theorem attachLeg_graft (m : Matching T D) (hpq : p ≠ q) {a b : Fin D.numLegs}
    (ha : m.leg q = .inr a) (hb : m.leg p = .inr b) (hab : b ≠ a) :
    Nonempty (Matching ((JacobiRelation.attachLeg T p q hpq).swapSlots none 0 1)
      (D.graft a b hab)) :=
  m.graft hpq ha hb hab

section Class

variable {R : Type*} [CommRing R] {α : Type*} {S : Set (α →₀ R)} {P : α → Prop}

/-- If a class contains all terms of a relation when it contains one of them, then a combination of
relations with all terms in the class is one of relations with all terms in the class. -/
private theorem mem_span_of_forall
    (hP : ∀ s ∈ S, ∀ a ∈ s.support, ∀ b ∈ s.support, P a → P b) {r : α →₀ R}
    (hr : r ∈ Submodule.span R S) (h : ∀ a ∈ r.support, P a) :
    r ∈ Submodule.span R {s ∈ S | ∀ a ∈ s.support, P a} := by
  classical
  let F : (α →₀ R) →ₗ[R] α →₀ R := (Finsupp.supported R R {a | P a}).subtype ∘ₗ
    Finsupp.restrictDom R R {a | P a}
  have hF (s : α →₀ R) : F s = s.filter P := Finsupp.restrictDom_apply ..
  have key : Submodule.span R S ≤
      (Submodule.span R {s ∈ S | ∀ a ∈ s.support, P a}).comap F := by
    refine Submodule.span_le.2 fun s hs => ?_
    rw [SetLike.mem_coe, Submodule.mem_comap, hF]
    by_cases h : ∃ a ∈ s.support, P a
    · obtain ⟨a, ha, hPa⟩ := h
      have h' : ∀ b ∈ s.support, P b := fun b hb => hP s hs a ha b hb hPa
      rw [(Finsupp.filter_eq_self_iff _ _).2 fun b hb => h' b (Finsupp.mem_support_iff.2 hb)]
      exact Submodule.subset_span ⟨hs, h'⟩
    · rw [(Finsupp.filter_eq_zero_iff _ _).2 fun b hb => of_not_not fun hb' =>
        h ⟨b, Finsupp.mem_support_iff.2 hb', hb⟩]
      exact zero_mem _
  have := key hr
  rwa [Submodule.mem_comap, hF, (Finsupp.filter_eq_self_iff _ _).2 fun b hb =>
    h b (Finsupp.mem_support_iff.2 hb)] at this

end Class

variable (R : Type*) [CommRing R]

/-- If a class of numbered diagrams contains all terms of a relation when it contains one of them,
then the combinations of relations in the class are the combinations of members of the class that
are combinations of relations. -/
private theorem mem_jacobiRelationSubmodule_iff_mem_span {X : Skeleton} {C : Type*}
    {P : JacobiDiagram X C → Prop}
    (hP : ∀ s ∈ jacobiRelations R, ∀ D ∈ s.support, ∀ D' ∈ s.support, P D → P D')
    (r : {D // P D} →₀ R) : r ∈ jacobiRelationSubmodule R P ↔
      r.mapDomain Subtype.val ∈ Submodule.span R (jacobiRelations R) := by
  classical
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · have h : jacobiRelationSubmodule R P ≤ (Submodule.span R (jacobiRelations R)).comap
        (Finsupp.lmapDomain R R Subtype.val) := Submodule.span_le.2 fun s hs =>
      Submodule.subset_span hs
    exact h hr
  · have h : Submodule.span R {s ∈ jacobiRelations R | ∀ D ∈ s.support, P D} ≤
        (jacobiRelationSubmodule R P).map (Finsupp.lmapDomain R R Subtype.val) := by
      refine Submodule.span_le.2 fun s ⟨hs, hs'⟩ => ?_
      have e := Finsupp.mapDomain_comapDomain (Subtype.val : {D // P D} → _)
        Subtype.val_injective s fun D hD => ⟨⟨D, hs' D hD⟩, rfl⟩
      exact ⟨_, Submodule.subset_span (e.symm.subst (motive := (· ∈ jacobiRelations R)) hs), e⟩
    obtain ⟨r', hr', e⟩ := h (mem_span_of_forall hP hr fun D hD => by
      obtain ⟨D, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hD)
      exact D.2)
    exact Finsupp.mapDomain_injective Subtype.val_injective e ▸ hr'

/-- The diagrams without a closed component are a class that contains all terms of a relation when
it contains one of them. -/
theorem hasNoClosedComponent_of_mem_support {X : Skeleton} {C : Type*} {s : JacobiDiagram X C →₀ R}
    (hs : s ∈ jacobiRelations R) {D D' : JacobiDiagram X C} (hD : D ∈ s.support)
    (hD' : D' ∈ s.support) (h : D.HasNoClosedComponent) : D'.HasNoClosedComponent := by
  classical
  suffices h : ∃ E : JacobiDiagram X C, ∀ D ∈ s.support,
      (D.HasNoClosedComponent ↔ E.HasNoClosedComponent) by
    obtain ⟨E, hE⟩ := h
    rwa [hE D' hD', ← hE D hD]
  have hsub {a b : JacobiDiagram X C →₀ R} : (a - b).support ⊆ a.support ∪ b.support :=
    Finsupp.support_sub
  have hsg {E D : JacobiDiagram X C} (h : D ∈ (Finsupp.single E (1 : R)).support) : D = E :=
    Finset.mem_singleton.1 (Finsupp.support_single_subset h)
  rcases hs with ((⟨E, E', ⟨e⟩, rfl⟩ | ⟨E, w, rfl⟩) | ⟨E, u, i, w, j, huw, h, rfl⟩) |
    ⟨E, x, p, hp, rfl⟩ <;> refine ⟨E, fun D hD => ?_⟩
  · rcases Finset.mem_union.1 (hsub hD) with hD | hD <;> rw [hsg hD]
    exact e.hasNoClosedComponent_iff
  · rcases Finset.mem_union.1 (Finsupp.support_add hD) with hD | hD <;> rw [hsg hD]
    exact hasNoClosedComponent_flipVertex E w
  · rcases Finset.mem_union.1 (Finsupp.support_add hD) with hD | hD
    · rcases Finset.mem_union.1 (Finsupp.support_add hD) with hD | hD <;> rw [hsg hD]
      simpa using hasNoClosedComponent_ihxCycle_pow E huw h 1
    · rw [hsg hD, ← pow_two]
      exact hasNoClosedComponent_ihxCycle_pow E huw h 2
  · rcases Finset.mem_union.1 (Finsupp.support_add hD) with hD | hD
    · rcases Finset.mem_union.1 (hsub hD) with hD | hD <;> rw [hsg hD]
      exact hasNoClosedComponent_mergePoints E x p hp
    · rw [hsg hD]
      exact hasNoClosedComponent_swapPoints E x p hp

/-- **The relations between Jacobi diagrams without closed components.**  Let `P` be a class of
numbered diagrams and `Q` a class of official diagrams that contains those in `P`, and let both
contain all terms of a relation when they contain one of them. Then a combination of diagrams in `P`
is a combination of relations in `P`, in the sense of the proofs, exactly when it is a combination
of official relations in `Q`. -/
theorem mem_jacobiRelationSubmodule_iff {P : JacobiDiagram X C → Prop}
    {Q : TangleDiagram (X.Component ⊕ C) → Prop} (h : ∀ D, P D → D.HasNoClosedComponent)
    (hPQ : ∀ D hD, Q (toTangle D (h D hD)))
    (hP : ∀ s ∈ jacobiRelations R, ∀ D ∈ s.support, ∀ D' ∈ s.support, P D → P D')
    (hQ : ∀ s ∈ TangleSpace.relators R (kinds X C false), ∀ T ∈ s.support, ∀ T' ∈ s.support,
      Q T → Q T') (r : {D // P D} →₀ R) :
    r ∈ jacobiRelationSubmodule R P ↔
      r.mapDomain (fun D => toTangle D.1 (h D.1 D.2)) ∈
        JacobiRelation.relationsAmong R (kinds X C false) Q := by
  classical
  let f (D : {D // P D}) : {D : JacobiDiagram X C // D.HasNoClosedComponent} := ⟨D.1, h D.1 D.2⟩
  let r₀ := r.mapDomain f
  have e₀ : r.mapDomain Subtype.val = r₀.mapDomain Subtype.val :=
    Finsupp.mapDomain_comp (f := f) (g := Subtype.val)
  have e₁ : r.mapDomain (fun D => toTangle D.1 (h D.1 D.2)) =
      r₀.mapDomain fun D => toTangle D.1 D.2 :=
    Finsupp.mapDomain_comp (f := f) (g := fun D => toTangle D.1 D.2)
  have e : (tangleSpaceEquiv R X C).toLinearMap ∘ₗ JacobiModule.ofCombination =
      TangleSpace.mk R _ ∘ₗ Finsupp.lmapDomain R R fun D => toTangle D.1 D.2 := by
    refine Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_
    refine (tangleSpaceEquiv_mk R (matchingToTangle D.1 D.2) D.2).trans ?_
    exact congrArg (TangleSpace.mk R _) (Finsupp.mapDomain_single (f := fun D :
      {D : JacobiDiagram X C // D.HasNoClosedComponent} => toTangle D.1 D.2)).symm
  have e' : tangleSpaceEquiv R X C (JacobiModule.ofCombination r₀) =
      TangleSpace.mk R _ (r₀.mapDomain fun D => toTangle D.1 D.2) := LinearMap.congr_fun e r₀
  rw [mem_jacobiRelationSubmodule_iff_mem_span R hP, e₀,
    ← mem_jacobiRelationSubmodule_iff_mem_span R fun s hs D hD D' hD' =>
      hasNoClosedComponent_of_mem_support R hs hD hD']
  refine ((Submodule.Quotient.mk_eq_zero _).symm.trans
    (tangleSpaceEquiv R X C).map_eq_zero_iff.symm).trans ((Eq.congr_left e').trans ?_)
  refine (Submodule.Quotient.mk_eq_zero _).trans ⟨fun hr => ?_, fun hr => ?_⟩
  · refine mem_span_of_forall hQ (e₁ ▸ hr) fun T hT => ?_
    obtain ⟨D, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hT)
    exact hPQ D.1 D.2
  · exact e₁ ▸ Submodule.span_mono (fun _ h => h.1) hr

/-- **The relations between Jacobi diagrams of any class.**  Let `P` be a class of numbered
diagrams, possibly with closed components, that contains all terms of a relation when it contains
one of them. Then a combination of diagrams in `P` is a combination of relations in `P`, in the
sense of the proofs, exactly when it is a combination of the official relators
`JacobiDiagram.Relator`. -/
theorem mem_jacobiRelationSubmodule_iff_relator {X : TangleSkeleton} {C : Type*}
    {P : JacobiDiagram (JacobiDiagram.skeleton X) C → Prop}
    (hP : ∀ s ∈ jacobiRelations R, ∀ D ∈ s.support, ∀ D' ∈ s.support, P D → P D')
    (r : {D // P D} →₀ R) : r ∈ jacobiRelationSubmodule R P ↔
      r.mapDomain (fun D => JacobiDiagram.toOfficial D.1) ∈
        Submodule.span R {s | _root_.JacobiDiagram.Relator R true s} := by
  rw [mem_jacobiRelationSubmodule_iff_mem_span R hP, JacobiRelators.mem_span_jacobiRelations_iff,
    ← Finsupp.mapDomain_comp]
  rfl

end Published2.Links.Jacobi
