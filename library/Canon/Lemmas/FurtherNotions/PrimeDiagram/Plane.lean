/-
Prime diagrams by closed curves in the plane.
-/
import Canon.Lemmas.FurtherNotions.PrimeDiagram.PairCurve
import Canon.Lemmas.FurtherNotions.PrimeDiagram.PieceCurve
import Canon.Lemmas.FurtherNotions.PrimeDiagram.Sides
import Canon.Lemmas.SingularHomology.KnotComplement

/-!
# Prime diagrams and closed curves in the plane

The code of a plane diagram is prime exactly when every smooth simple closed curve in the plane that
meets the diagram transversally in two points, neither of them a crossing, has no crossings on one
of its sides.  The diagram may be disconnected and may have components without crossings.

## Main results

* `FurtherNotions.PrimeDiagram.exists_disjoint_of_isPrime`: a closed curve, smooth or not, that meets a
  prime diagram in at most two points has no crossings on one of its sides.
* `FurtherNotions.PrimeDiagram.isPrime_iff_forall_curve`: the characterisation of prime codes.
-/

open Diagram Set

namespace FurtherNotions.PrimeDiagram

variable {n : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram n}

/-- Let the plane be mapped to a space, and let a subset that separates this space meet the image of
a prime diagram in at most two points, neither of them a crossing.  Then some component of the
complement of the subset contains no crossing. -/
theorem exists_disjoint_of_not_isPreconnected (h : P.Presents o D)
    (hP : P.numPieces ≤ 1 ∧ ∀ d d' : P.Dart, P.nextCorner.SameCycle d d' →
      P.nextCorner.SameCycle (P.edge d) (P.edge d') → d' = d)
    {X : Type*} [TopologicalSpace X] {φ : EuclideanSpace ℝ (Fin 2) → X} (hφ : Continuous φ)
    {J : Set X} (hJ : ¬ IsPreconnected Jᶜ) {p q : EuclideanSpace ℝ (Fin 2)}
    (hpq : ∀ i t, φ (D i t) ∈ J → D i t = p ∨ D i t = q) (hJc : ∀ c ∈ D.crossings, φ c ∉ J) :
    ∃ x ∉ J, Disjoint (connectedComponentIn Jᶜ x) (φ '' D.crossings) := by
  rcases D.crossings.eq_empty_or_nonempty with h0 | ⟨a, ha⟩
  · obtain ⟨x, hx⟩ : Jᶜ.Nonempty := nonempty_iff_ne_empty.2 fun e => hJ (e ▸ isPreconnected_empty)
    exact ⟨x, hx, by simp [h0]⟩
  · obtain ⟨x, hx, hxa⟩ : ∃ x ∈ Jᶜ, x ∉ connectedComponentIn Jᶜ (φ a) := by
      by_contra! hsub
      exact hJ ((connectedComponentIn_subset _ _).antisymm hsub ▸
        isPreconnected_connectedComponentIn)
    refine ⟨x, hx, disjoint_left.2 ?_⟩
    rintro _ hb ⟨b, hbc, rfl⟩
    have h1 := mem_connectedComponentIn_of_isPrime h hP hφ hpq hJc ha hbc
    exact hxa (connectedComponentIn_eq h1 ▸ connectedComponentIn_eq hb ▸
      mem_connectedComponentIn hx)

/-- **Closed curves that meet a prime diagram in two points**: a simple closed curve that meets a
prime diagram in at most two points, neither of them a crossing, has no crossings on one of its
sides. -/
theorem exists_disjoint_of_isPrime (h : P.Presents o D)
    (hP : P.numPieces ≤ 1 ∧ ∀ d d' : P.Dart, P.nextCorner.SameCycle d d' →
      P.nextCorner.SameCycle (P.edge d) (P.edge d') → d' = d)
    {γ : Circle → EuclideanSpace ℝ (Fin 2)} (hγ : Continuous γ) (hinj : Function.Injective γ)
    {p q : EuclideanSpace ℝ (Fin 2)} (hpq : (⋃ i, range (D i)) ∩ range γ ⊆ {p, q})
    (hc : Disjoint (range γ) D.crossings) :
    ∃ x ∉ range γ, Disjoint (connectedComponentIn (range γ)ᶜ x) D.crossings := by
  have hJ : ¬ IsPreconnected (range γ)ᶜ := fun h' => by
    set φ := Complex.orthonormalBasisOneI.repr.symm
    refine Jordan.not_isPreconnected_compl_range (φ.continuous.comp hγ) (φ.injective.comp hinj) ?_
    rw [range_comp, ← image_compl_eq φ.bijective]
    exact h'.image _ φ.continuous.continuousOn
  have := exists_disjoint_of_not_isPreconnected h hP continuous_id hJ
    (fun i t ht => hpq ⟨mem_iUnion.2 ⟨i, t, rfl⟩, ht⟩) fun c hc' h => hc.le_bot ⟨h, hc'⟩
  rwa [image_id] at this

/-- **Prime diagrams and closed curves.**  The code of a plane diagram is prime exactly when every
smooth simple closed curve that meets the diagram transversally in two points, neither of them a
crossing, has no crossings on one of its sides. -/
theorem isPrime_iff_forall_curve (h : P.Presents o D) :
    (P.numPieces ≤ 1 ∧ ∀ d d' : P.Dart, P.nextCorner.SameCycle d d' →
      P.nextCorner.SameCycle (P.edge d) (P.edge d') → d' = d) ↔
    ∀ C : PlaneDiagram 1, C.crossings = ∅ →
      ((⋃ i, range (D i)) ∩ range (C 0)).ncard = 2 →
      (∀ i s t, D i s = C 0 t → D i s ∉ D.crossings ∧
        LinearIndependent ℝ ![deriv (D i) s, deriv (C 0) t]) →
      ∃ x ∉ range (C 0), Disjoint (connectedComponentIn (range (C 0))ᶜ x) D.crossings := by
  refine ⟨fun hP C hC h2 ht => ?_, fun hall => ?_⟩
  · obtain ⟨γ, hinj, hγ⟩ := (C.periodic 0).exists_circle_map (C.contDiff 0).continuous
      fun s t hst => by_contra fun hne =>
        (hC ▸ ⟨0, 0, s, t, rfl, hst.symm, fun h => hne h.2⟩ : C 0 s ∈ (∅ : Set _)).elim
    obtain ⟨p, q, -, hpq⟩ := ncard_eq_two.1 h2
    rw [← hγ] at hpq ⊢
    refine exists_disjoint_of_isPrime h hP γ.continuous hinj hpq.subset (disjoint_left.2 ?_)
    rintro z hz hzc
    obtain ⟨t, rfl⟩ : z ∈ range (C 0) := hγ ▸ hz
    obtain ⟨i, -, s, -, hs, -, -⟩ := id hzc
    exact (ht i s t hs).1 (hs ▸ hzc)
  · obtain ⟨A⟩ := nonempty_arcs h
    have hreach : ∀ c c', Relation.ReflTransGen P.Adj c c' := fun c c' => by_contra fun hno => by
      obtain ⟨C, h1, h2, h3, h4⟩ := exists_curve_of_not_reachable A hno
      obtain ⟨x, hx, hd⟩ := hall C h1 h2 h3
      exact h4 x hx hd
    refine ⟨?_, fun d d' h1 h2 => by_contra fun hne => ?_⟩
    · rcases Nat.eq_zero_or_pos P.numCrossings with h0 | h0
      · exact (P.numPieces_eq_zero_iff.2 h0).trans_le zero_le_one
      · exact (P.numPieces_eq_one_of_reachable h0 hreach).le
    · obtain ⟨C, h1, h2, h3, h4⟩ := exists_curve_of_isArcPair A ⟨Ne.symm hne, h1, h2⟩ (hreach _)
      obtain ⟨x, hx, hd⟩ := hall C h1 h2 h3
      exact h4 x hx hd

end FurtherNotions.PrimeDiagram
