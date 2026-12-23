import Canon.Lemmas.Jacobi.ConvInverse
import Canon.Lemmas.Jacobi.Connected

/-!
# The convolution inverse of a functional on connected diagrams

A connected diagram is primitive for the coproduct of the space of closed diagrams: its only
parts are the diagram itself and the empty diagram. So the inverse of a functional `W` for the
convolution product takes on it the value `- W`.
-/

noncomputable section

namespace Jacobi

open TangleDiagram

variable {R : Type*} [CommRing R]

/-- A colouring of the vertices and legs that is constant along the edges is constant along
chains of edges. -/
private theorem eq_of_isNodeColoring_of_linked {S : Type} {D : TangleDiagram S} {ι : Type*}
    {c : D.V ⊕ D.L → ι} (hc : D.IsNodeColoring c) {a b : D.V ⊕ D.L} (h : D.graph.Linked a b) :
    c a = c b := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    obtain ⟨x, hx, hxc⟩ := hbc
    rw [ih, ← hx, ← hxc, hc x]

/-- The part of a diagram cut out by a condition that holds for all vertices and legs is
identified with the diagram. -/
private theorem iso_restrict_of_forall {S : Type} {κ : S → SiteKind} (D : TangleDiagram S)
    (P : D.V ⊕ D.L → Prop) [DecidablePred P] (hP : D.IsPart P) (h : ∀ a, P a) :
    Iso κ (D.restrict P hP) D := by
  refine Iso.of_pair (D := D.restrict P hP) (E := D)
    (Equiv.subtypeUnivEquiv fun v => h (Sum.inl v))
    (Equiv.subtypeUnivEquiv fun l => h (Sum.inr l)) (fun x => ?_) (fun s => ?_)
  · have e : ∀ y, halfEdgeEquiv (Equiv.subtypeUnivEquiv fun v => h (Sum.inl v))
        (Equiv.subtypeUnivEquiv fun l => h (Sum.inr l)) y = D.partIncl P y := by
      rintro (⟨v, i⟩ | l) <;> rfl
    exact (congrArg D.graph.pair (e x)).trans
      ((D.partIncl_restrictGraph_pair P hP x).symm.trans (e _).symm)
  · refine SiteKind.SameLegs.of_eq _ ?_
    have key : ∀ ls : List D.L, ls = List.map (Equiv.subtypeUnivEquiv fun l => h (Sum.inr l))
        (ls.filterMap fun l =>
          if h' : P (Sum.inr l) then some (⟨l, h'⟩ : {l : D.L // P (Sum.inr l)}) else none) := by
      intro ls
      induction ls with
      | nil => rfl
      | cons l ls ih =>
        rw [List.filterMap_cons, dif_pos (h (Sum.inr l)), List.map_cons, ← ih]
        rfl
    exact key (D.legs s)

/-- On a connected diagram, which is primitive for the coproduct, the inverse of `W` for the
convolution product takes the value `- W`. -/
theorem convInverse_of_connected (W : ClosedSpace R →ₗ[R] R)
    (hW : ∀ D : TangleDiagram Unit, Fintype.card D.V + Fintype.card D.L = 0 →
      W (TangleSpace.of R _ D) = 1)
    (D : TangleDiagram Unit) (hD : D.graph.Connected) :
    convInverse W (TangleSpace.of R _ D) = - W (TangleSpace.of R _ D) := by
  obtain ⟨hne, hlink⟩ := hD
  have hpos : 0 < Fintype.card (D.V ⊕ D.L) := Fintype.card_pos_iff.mpr hne
  have hcard : Fintype.card D.V + Fintype.card D.L ≠ 0 := by
    rw [Fintype.card_sum] at hpos
    omega
  -- one colour: the only part is the diagram
  have h1 : partSum (augSub W) 1 D = augSub W D := by
    unfold partSum
    rw [Fintype.sum_unique]
    have hc : D.IsNodeColoring (default : D.V ⊕ D.L → Fin 1) := fun x => Subsingleton.elim _ _
    rw [dif_pos hc, Fintype.prod_unique]
    exact (augSub_iso W _ D (iso_restrict_of_forall D _ (hc.isPart _)
      fun a => Subsingleton.elim _ _)).symm
  -- no colour, or at least two: there is no colouring, or a colour is not used
  have h0 : ∀ k, k ≠ 1 → partSum (augSub W) k D = 0 := by
    intro k hk
    unfold partSum
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : D.IsNodeColoring c
    · rw [dif_pos hc]
      obtain ⟨a⟩ := hne
      have hk2 : 2 ≤ k := by
        have := (c a).2
        omega
      obtain ⟨i, hi⟩ : ∃ i : Fin k, i ≠ c a := by
        by_cases h0 : (c a).1 = 0
        · exact ⟨⟨1, by omega⟩, fun h => by
            have := congrArg Fin.val h
            simp only at this
            omega⟩
        · exact ⟨⟨0, by omega⟩, fun h => h0 (congrArg Fin.val h).symm⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hV : IsEmpty (D.part c hc i).V :=
        ⟨fun v => hi (v.2.symm.trans (eq_of_isNodeColoring_of_linked hc (hlink _ a)))⟩
      have hL : IsEmpty (D.part c hc i).L :=
        ⟨fun l => hi (l.2.symm.trans (eq_of_isNodeColoring_of_linked hc (hlink _ a)))⟩
      have hz : Fintype.card (D.part c hc i).V + Fintype.card (D.part c hc i).L = 0 := by
        rw [Fintype.card_eq_zero_iff.mpr hV, Fintype.card_eq_zero_iff.mpr hL]
      unfold augSub
      rw [if_pos hz, hW _ hz, sub_self]
    · rw [dif_neg hc]
  rw [convInverse_of]
  unfold partSeries
  rw [Finset.sum_eq_single 1 (fun k _ hk => h0 k hk)
    (fun h => absurd (Finset.mem_range.mpr (by omega)) h), h1]
  unfold augSub
  rw [if_neg hcard, zero_sub]

end Jacobi
