/-
Functions of numbered Jacobi diagrams that respect the relations.
-/
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Class

/-!
# Functions of numbered Jacobi diagrams that respect the relations

The relation IHX of the proofs has three terms in a symmetric form. For an edge that joins the first
slots of two trivalent vertices the other two terms are, up to the sign, the diagrams in which two
slots have exchanged their partners, as in the official relation.

## Main definitions

* `Published2.Links.Jacobi.lift`: the linear map out of the space of the proofs given by a function
  of diagrams that respects the official form of the relations.

## Main statements

* `Published2.Links.Jacobi.ihx_terms`: the two other terms of the relation IHX.
-/

noncomputable section

open Canon.FiniteType Canon.FiniteType.JacobiDiagram

namespace Published2.Links.Jacobi

variable {X : Skeleton} {C : Type*} {M : Type*} {F : JacobiDiagram X C → M}

/-- The square of the cycle of three elements. -/
theorem swap_mul_swap_mul_self {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) : Equiv.swap a b * Equiv.swap b c * (Equiv.swap a b * Equiv.swap b c) =
      Equiv.swap a b * Equiv.swap a c := by
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  grind

/-- A permutation of the ends that keeps the edges can be left out of a rewiring. -/
theorem rewire_mul (D : JacobiDiagram X C) (g : Equiv.Perm D.Ends) {s : Equiv.Perm D.Ends}
    (h : ∀ a, s (D.mate a) = D.mate (s a)) : D.rewire (g * s) = D.rewire g := by
  refine ext_of_mate rfl (funext fun a => congrArg g ?_)
  refine (h (s.symm (g.symm a))).trans ?_
  rw [Equiv.apply_symm_apply]

/-- Exchanging the second slots of two vertices joined at their first slots is exchanging their
last slots and the two vertices. -/
theorem apply_rewire_swap_one (hiso : ∀ D D', D.Iso D' → F D = F D') (D : JacobiDiagram X C)
    {u w : Fin D.numVertices} (h : D.mate (vertexEnd u 0) = vertexEnd w 0) :
    F (D.rewire (Equiv.swap (vertexEnd u 1) (vertexEnd w 1))) =
      F (D.rewire (Equiv.swap (vertexEnd u 2) (vertexEnd w 2))) := by
  have h₀ : ∀ a, Equiv.swap (vertexEnd u 0) (vertexEnd w 0) (D.mate a) =
      D.mate (Equiv.swap (vertexEnd u 0) (vertexEnd w 0) a) := fun a => by
    rw [← h, Equiv.swap_apply_def, Equiv.swap_apply_def]
    have := D.mate_mate
    grind
  have hP : D.vertexPerm (Equiv.swap u w) (fun _ => 0) *
      Equiv.swap (vertexEnd u 2) (vertexEnd w 2) =
        Equiv.swap (vertexEnd u 1) (vertexEnd w 1) *
          Equiv.swap (vertexEnd u 0) (vertexEnd w 0) := by
    refine Equiv.ext fun a => ?_
    rcases a with ⟨v, i⟩ | a
    · by_cases hu : v = u
      · subst hu; fin_cases i <;> simp [Equiv.swap_apply_def]
      by_cases hw : v = w
      · subst hw; fin_cases i <;> simp [Equiv.swap_apply_def]
      simp [Equiv.swap_apply_def, hu, hw]
    · simp [Equiv.swap_apply_def]
  refine Eq.trans ?_ (hiso _ _ (isoRewireVertexPerm (D.rewire (Equiv.swap (vertexEnd u 2)
    (vertexEnd w 2))) (Equiv.swap u w) fun _ => 0)).symm
  exact congrArg F ((rewire_mul D _ h₀).symm.trans (congrArg D.rewire hP).symm)

variable [AddCommGroup M]

/-- The terms of IHX at an edge between first slots, up to signs: two exchanges of partners. -/
theorem ihx_terms (hiso : ∀ D D', D.Iso D' → F D = F D')
    (hflip : ∀ D w, F (D.flipVertex w) = -F D) (D : JacobiDiagram X C) {u w : Fin D.numVertices}
    (huw : u ≠ w) (h : D.mate (vertexEnd u 0) = vertexEnd w 0) :
    F (D.rewire (D.ihxCycle u 0 w 0)) =
        -F (D.rewire (Equiv.swap (vertexEnd u 2) (vertexEnd w 1))) ∧
      F (D.rewire (D.ihxCycle u 0 w 0 * D.ihxCycle u 0 w 0)) =
        -F (D.rewire (Equiv.swap (vertexEnd u 2) (vertexEnd w 2))) := by
  refine ⟨hflip (D.rewire _) u, ?_⟩
  rw [← apply_rewire_swap_one hiso D h, ← hflip (D.rewire _) u]
  exact congrArg (fun g => F (D.rewire g))
    (swap_mul_swap_mul_self (by simp) (by simp [huw]) (by simp [huw]))

/-- A function of diagrams that respects isomorphisms and AS respects IHX if it does so at the edges
between first slots. -/
theorem ihx_of_zero (hiso : ∀ D D', D.Iso D' → F D = F D')
    (hflip : ∀ D w, F (D.flipVertex w) = -F D)
    (h₀ : ∀ (D : JacobiDiagram X C) (u w : Fin D.numVertices), u ≠ w →
      D.mate (vertexEnd u 0) = vertexEnd w 0 →
      F D = F (D.rewire (Equiv.swap (vertexEnd u 2) (vertexEnd w 1))) +
        F (D.rewire (Equiv.swap (vertexEnd u 2) (vertexEnd w 2))))
    (D : JacobiDiagram X C) (u : Fin D.numVertices) (i : Fin 3) (w : Fin D.numVertices) (j : Fin 3)
    (huw : u ≠ w) (h : D.mate (vertexEnd u i) = vertexEnd w j) :
    F D + F (D.rewire (D.ihxCycle u i w j)) +
      F (D.rewire (D.ihxCycle u i w j * D.ihxCycle u i w j)) = 0 := by
  let r : Fin D.numVertices → Fin 3 := fun v => if v = u then -i else if v = w then -j else 0
  let P := D.vertexPerm 1 r
  have hr : ∀ (E : JacobiDiagram X C) (r : Fin E.numVertices → Fin 3),
      F (E.rewire (E.vertexPerm 1 r)) = F E := fun E r =>
    (hiso _ _ (isoRewireVertexPerm E 1 r)).symm
  have hu : ∀ k, P (vertexEnd u k) = vertexEnd u (k - i) := fun k => by
    simp [P, r, sub_eq_add_neg]
  have hw : ∀ k, P (vertexEnd w k) = vertexEnd w (k - j) := fun k => by
    simp [P, r, huw.symm, sub_eq_add_neg]
  have hP : ∀ a b, P * Equiv.swap a b = Equiv.swap (P a) (P b) * P := fun a b => by
    rw [Equiv.mul_swap_eq_swap_mul]
  have hc : P * D.ihxCycle u i w j = D.ihxCycle u 0 w 0 * P := by
    rw [ihxCycle, ihxCycle, ← mul_assoc, hP, mul_assoc, hP, hu, hu, hw, mul_assoc]
    simp
  let G := D.rewire P
  have hG : G.mate (vertexEnd u 0) = vertexEnd w 0 := by
    have := rewire_mate D P (vertexEnd u i)
    rwa [hu, sub_self, h, hw, sub_self] at this
  have h₁ := ihx_terms hiso hflip G huw hG
  have e₁ : F (D.rewire (D.ihxCycle u i w j)) = F (G.rewire (G.ihxCycle u 0 w 0)) :=
    (hr (D.rewire _) r).symm.trans (congrArg (fun g => F (D.rewire g)) hc)
  have hc' : P * (D.ihxCycle u i w j * D.ihxCycle u i w j) =
      D.ihxCycle u 0 w 0 * D.ihxCycle u 0 w 0 * P := by
    rw [← mul_assoc, hc, mul_assoc, hc, mul_assoc]
  have e₂ : F (D.rewire (D.ihxCycle u i w j * D.ihxCycle u i w j)) =
      F (G.rewire (G.ihxCycle u 0 w 0 * G.ihxCycle u 0 w 0)) :=
    (hr (D.rewire _) r).symm.trans (congrArg (fun g => F (D.rewire g)) hc')
  rw [e₁, e₂, h₁.1, h₁.2, ← hr D r, h₀ G u w huw hG]
  abel

variable {R : Type*} [CommRing R] [Module R M]

variable (R) in
/-- A linear map on the space of diagrams is given by a function of all numbered diagrams that
respects isomorphisms, AS, IHX at the edges between first slots, and STU. -/
def lift (F : JacobiDiagram X C → M) (hiso : ∀ D D', D.Iso D' → F D = F D')
    (hflip : ∀ D w, F (D.flipVertex w) = -F D)
    (h₀ : ∀ (D : JacobiDiagram X C) (u w : Fin D.numVertices), u ≠ w →
      D.mate (vertexEnd u 0) = vertexEnd w 0 →
      F D = F (D.rewire (Equiv.swap (vertexEnd u 2) (vertexEnd w 1))) +
        F (D.rewire (Equiv.swap (vertexEnd u 2) (vertexEnd w 2))))
    (hstu : ∀ (D : JacobiDiagram X C) x p hp,
      F (D.mergePoints x p hp) = F D - F (D.swapPoints x p hp)) :
    StarredSpace R X C →ₗ[R] M :=
  JacobiModule.lift (fun D => F D.1) fun r hr =>
    (Finsupp.linearCombination_mapDomain (v' := F) R Subtype.val r).symm.trans <| by
      rcases hr with ((⟨D, D', ⟨e⟩, hr⟩ | ⟨D, w, hr⟩) | ⟨D, u, i, w, j, huw, h, hr⟩) |
          ⟨D, x, p, hp, hr⟩ <;>
        rw [hr] <;> simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul]
      · rw [hiso D D' e, sub_self]
      · rw [hflip, add_neg_cancel]
      · exact ihx_of_zero hiso hflip h₀ D u i w j huw h
      · rw [hstu]
        abel

@[simp]
theorem lift_mk (F : JacobiDiagram X C → M) (hiso hflip h₀ hstu) (D : JacobiDiagram X C)
    (h : D.HasNoClosedComponent) : lift R F hiso hflip h₀ hstu (JacobiModule.mk D h) = F D :=
  JacobiModule.lift_mk _ _ D h

end Published2.Links.Jacobi
