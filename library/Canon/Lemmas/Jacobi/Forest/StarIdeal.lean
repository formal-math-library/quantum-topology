/-
The diagrams with a cycle or with two legs on the extra strand in one component.
-/
import Canon.Lemmas.Jacobi.Forest.StrutCommutator

/-!
# The diagrams with two legs on the extra strand in one component

On the sites `S ⊕ Unit`, with the extra strand `* = Sum.inr ()`, the span `𝒦` of the classes of
the diagrams that have a cycle or a connected component with two legs on `*`
(`Jacobi.Forest.starPart`) absorbs the stacking product with any diagram placed before. For `m`
strands and `*`, the inverse of the symmetrization map of the strands respects `𝒦`, and it
carries the chords of a word from the strands to `*` to the same diagram with free legs, up to
`𝒦`.

## Main results

* `Jacobi.Forest.stack_mem_starPart_right`: `𝒦` is a left ideal for the stacking product.
* `Jacobi.Forest.starSymm_symm_mem_starPart`: the inverse of the symmetrization map of the
  strands respects `𝒦`.
* `Jacobi.Forest.starSymm_symm_topDiagram_sub_mem_starPart`: the inverse of the symmetrization
  map on the chords of a word.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram

namespace TangleDiagram

variable {S : Type}

/-- Two legs on the extra strand in one component of a diagram lie in one component of the
diagram placed after another one. -/
theorem HasDoubleStar.stack_right (D : TangleDiagram (S ⊕ Unit)) {E : TangleDiagram (S ⊕ Unit)}
    (h : E.HasDoubleStar) : (D.stack E).HasDoubleStar := by
  obtain ⟨a, b, hab, ha, hb, hlink⟩ := h
  exact ⟨Sum.inr a, Sum.inr b, fun e => hab (Sum.inr_injective e),
    List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩),
    List.mem_append_right _ (List.mem_map.mpr ⟨b, hb, rfl⟩), Diagram.Linked.sum_inr D.graph hlink⟩

/-- Every leg of the diagram lies in a connected component that has a leg on the extra strand
`*`. -/
def IsStarLinked (D : TangleDiagram (S ⊕ Unit)) : Prop :=
  ∀ l : D.L, ∃ l' ∈ D.legs (Sum.inr ()), D.graph.Linked (Sum.inr l) (Sum.inr l')

/-- The empty diagram has no leg, so each of its legs lies in a component with a leg on `*`. -/
theorem isStarLinked_empty : (empty (S ⊕ Unit)).IsStarLinked :=
  fun l => l.elim

/-- If every leg of each of two diagrams lies in a component with a leg on `*`, the same holds
for their stack. -/
theorem IsStarLinked.stack {D E : TangleDiagram (S ⊕ Unit)} (hD : D.IsStarLinked)
    (hE : E.IsStarLinked) : (D.stack E).IsStarLinked := by
  rintro (l | l)
  · obtain ⟨l', hl', hlink⟩ := hD l
    exact ⟨Sum.inl l', List.mem_append_left _ (List.mem_map.mpr ⟨l', hl', rfl⟩),
      Diagram.Linked.sum_inl E.graph hlink⟩
  · obtain ⟨l', hl', hlink⟩ := hE l
    exact ⟨Sum.inr l', List.mem_append_right _ (List.mem_map.mpr ⟨l', hl', rfl⟩),
      Diagram.Linked.sum_inr D.graph hlink⟩

/-- Merging two legs that do not lie on `*` keeps every leg in a component with a leg on `*`. -/
theorem IsStarLinked.fuse {D : TangleDiagram (S ⊕ Unit)} (hD : D.IsStarLinked) {p q : D.L}
    (hpq : p ≠ q) (hq : q ∉ D.legs (Sum.inr ())) : (D.fuse p q hpq).IsStarLinked := by
  rintro ⟨l, hl⟩
  obtain ⟨l', hl', hlink⟩ := hD l
  have hl'q : l' ≠ q := fun e => hq (e ▸ hl')
  refine ⟨⟨l', hl'q⟩, List.mem_filterMap.mpr ⟨l', hl', dif_pos hl'q⟩, ?_⟩
  have h1 := D.linked_fuse hpq hlink
  rwa [D.fuseVertex_inr_of_ne hl, D.fuseVertex_inr_of_ne hl'q] at h1

/-- Merging two legs off `*` of a diagram in which every leg lies in a component with a leg on
`*` gives a cycle or a component with two legs on `*`. -/
theorem IsStarLinked.hasCycle_or_hasDoubleStar_fuse {D : TangleDiagram (S ⊕ Unit)}
    (hD : D.IsStarLinked) {p q : D.L} (hpq : p ≠ q) (hq : q ∉ D.legs (Sum.inr ())) :
    (D.fuse p q hpq).graph.HasCycle ∨ (D.fuse p q hpq).HasDoubleStar := by
  obtain ⟨p', hp', hpl⟩ := hD p
  obtain ⟨q', hq', hql⟩ := hD q
  by_cases h : p' = q'
  · subst h
    exact Or.inl (D.hasCycle_fuse_of_linked hpq (hpl.trans hql.symm))
  · have hp'q : p' ≠ q := fun e => hq (e ▸ hp')
    have hq'q : q' ≠ q := fun e => hq (e ▸ hq')
    refine Or.inr ⟨⟨p', hp'q⟩, ⟨q', hq'q⟩, fun e => h (congrArg Subtype.val e),
      List.mem_filterMap.mpr ⟨p', hp', dif_pos hp'q⟩,
      List.mem_filterMap.mpr ⟨q', hq', dif_pos hq'q⟩, ?_⟩
    have h1 := D.linked_fuse hpq hpl
    have h2 := D.linked_fuse hpq hql
    have h3 := D.linked_fuseVertex_inr hpq
    rw [D.fuseVertex_inr_of_ne hp'q] at h1
    rw [D.fuseVertex_inr_of_ne hq'q] at h2
    exact h1.symm.trans (h3.trans h2)

end TangleDiagram

namespace Forest

section ideal

variable {k : Type*} [CommRing k] {S : Type} {κ : S ⊕ Unit → SiteKind}
  (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)

/-- The span of the diagrams with a cycle or a component with two legs on `*` absorbs the
stacking product on the left: it is a left ideal. -/
theorem stack_mem_starPart_right (y : TangleSpace k κ) {x : TangleSpace k κ}
    (hx : x ∈ starPart k κ) : TangleSpace.stack k κ hκ y x ∈ starPart k κ := by
  have key : starPart k κ ≤ (starPart k κ).comap (TangleSpace.stack k κ hκ y) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨E, hE, rfl⟩
    change TangleSpace.stack k κ hκ y (of k κ E) ∈ starPart k κ
    induction y using TangleSpace.induction_on with
    | h0 =>
      rw [map_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    | hof D =>
      rw [stack_of_of]
      exact of_mem_starPart κ
        (hE.imp (Diagram.HasCycle.sum_inr D.graph) (HasDoubleStar.stack_right D))
    | hadd a b ha hb =>
      rw [map_add, LinearMap.add_apply]
      exact Submodule.add_mem _ ha hb
    | hsmul r a ha =>
      rw [map_smul, LinearMap.smul_apply]
      exact Submodule.smul_mem _ r ha
  exact key hx

end ideal

section symm

variable {k : Type*} [Field k] [CharZero k] {m : ℕ}

/-- The inverse of the symmetrization map of the strands respects the span of the diagrams that
have a cycle or a component with two legs on `*`. -/
theorem starSymm_symm_mem_starPart {y : TangleSpace k (starKinds m)}
    (hy : y ∈ starPart k (starKinds m)) :
    (starSymm k m).symm y ∈ starPart k (starMixedKinds m) :=
  symmetrizationEquiv_symm_mem_starPart (nodup_map_inl_finRange m) (starKinds_of_mem_map_inl m)
    (starKinds_of_notMem_map_inl m) (starMixedKinds_ne_circledAsterisk m)
    (inr_notMem_map_inl_finRange m) hy

/-- Every leg of the diagram of the chords of a word from the strands to `*` lies in a component
with a leg on `*`. -/
theorem isStarLinked_topDiagram (w : List (Fin m)) : (topDiagram w).IsStarLinked := by
  induction w with
  | nil => exact isStarLinked_empty
  | cons i w ih =>
    refine IsStarLinked.stack (fun l => ⟨(1 : Fin 2), ?_, ?_⟩) ih
    · rw [strut_legs_inr]
      exact List.mem_singleton_self _
    · have h1 : (strut i).graph.Linked (Sum.inr (0 : Fin 2)) (Sum.inr (1 : Fin 2)) :=
        (strut i).graph.linked_pair (Sum.inr (0 : Fin 2))
      have hl : l = (0 : Fin 2) ∨ l = (1 : Fin 2) := by
        change Fin 2 at l
        fin_cases l
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hl with rfl | rfl
      · exact h1
      · exact Diagram.Linked.refl _ _

/-- The inverse of the symmetrization map of the strands carries a diagram in which every leg
lies in a component with a leg on `*` to the same diagram with free legs on the strands, up to
a combination of diagrams that have a cycle or a component with two legs on `*`. -/
theorem starSymm_symm_of_sub_mem_starPart {D : TangleDiagram (Fin m ⊕ Unit)}
    (hD : D.IsStarLinked) :
    (starSymm k m).symm (of k (starKinds m) D) - of k (starMixedKinds m) D
      ∈ starPart k (starMixedKinds m) := by
  have hoff : ∀ (E : TangleDiagram (Fin m ⊕ Unit)) (s : Fin m ⊕ Unit) (q : E.L),
      s ∈ (List.finRange m).map Sum.inl → q ∈ E.legs s → q ∉ E.legs (Sum.inr ()) := by
    intro E s q hs hq hq'
    exact E.legs_disjoint s (Sum.inr ())
      (fun e => inr_notMem_map_inl_finRange m (e ▸ hs)) hq hq'
  have h1 := symmetrizationEquiv_symm_of_sub_of_mem_fusionSpan (k := k)
    (l := (List.finRange m).map Sum.inl) (κ := starMixedKinds m) (κ' := starKinds m)
    (nodup_map_inl_finRange m) (starKinds_of_mem_map_inl m) (starKinds_of_notMem_map_inl m)
    (starMixedKinds_ne_circledAsterisk m) (P := IsStarLinked)
    (fun E s p q hpq hE hs _ hq => hE.fuse hpq (hoff E s q hs hq)) hD
  refine (Submodule.span_le.mpr ?_ :
    fusionSpan k (starMixedKinds m) ((List.finRange m).map Sum.inl) IsStarLinked ≤ _) h1
  rintro _ ⟨E, s, p, q, hpq, hE, hs, -, hq, rfl⟩
  exact of_mem_starPart _ (hE.hasCycle_or_hasDoubleStar_fuse hpq (hoff E s q hs hq))

/-- The inverse of the symmetrization map of the strands carries the chords of a word from the
strands to `*` to the same diagram with free legs on the strands, up to a combination of
diagrams that have a cycle or a component with two legs on `*`. -/
theorem starSymm_symm_topDiagram_sub_mem_starPart (w : List (Fin m)) :
    (starSymm k m).symm (of k (starKinds m) (topDiagram w))
        - of k (starMixedKinds m) (topDiagram w) ∈ starPart k (starMixedKinds m) :=
  starSymm_symm_of_sub_mem_starPart (isStarLinked_topDiagram w)

end symm

end Forest

end Jacobi

end
