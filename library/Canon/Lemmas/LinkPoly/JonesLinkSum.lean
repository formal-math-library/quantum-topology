/-
The Jones polynomial of a sum of two link diagrams.
-/
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Diagram.ConnectSumCounts
import Canon.Lemmas.Diagram.LinkSum
import Canon.Lemmas.FurtherTheory.SplitCode
import Canon.LinkPoly.Jones

/-!
# The Jones polynomial of a sum of link diagrams

A sum of two link diagrams along one component of each has a code whose states have one circle less
than their parts in the two summands: a connected sum of codes of the summands, or, if the common
component has no crossings in one of them, the two codes side by side with one loop less.  So its
Jones polynomial is the product of those of the summands.

## Main results

* `LinkPoly.jonesAt_eq_mul_of_numCircles`: the state sums.
* `Diagram.PlaneDiagram.IsLinkSum.exists_presents_split`: the code in the second case.
* `Diagram.PlaneDiagram.IsLinkSum.exists_presents_jones_eq`: the Jones polynomial of a sum.
-/

namespace LinkPoly

open Diagram

/-- **The Jones polynomial of a sum.**  Let the crossings of the oriented code `Q` be those of `P₁`
and those of `P₂`, with their signs, and let every state of `Q` have one circle less than its two
parts together.  Then the Jones polynomial of `Q` is the product of those of `P₁` and `P₂`. -/
theorem jonesAt_eq_mul_of_numCircles {R : Type*} [CommRing R] (x : Rˣ) {P₁ P₂ Q : PD}
    {o₁ : P₁.Orientation} {o₂ : P₂.Orientation} {q : Q.Orientation}
    (κ : P₁.Crossing ⊕ P₂.Crossing ≃ Q.Crossing)
    (h₁ : ∀ c, Q.sign q (κ (.inl c)) = P₁.sign o₁ c)
    (h₂ : ∀ c, Q.sign q (κ (.inr c)) = P₂.sign o₂ c)
    (hc : ∀ s : Q.State, Q.numCircles s + 1 =
      P₁.numCircles (fun c => s (κ (.inl c))) + P₂.numCircles fun c => s (κ (.inr c)))
    (n₁ : 0 < P₁.numComponentsB) (n₂ : 0 < P₂.numComponentsB) :
    jonesAt x Q q = jonesAt x P₁ o₁ * jonesAt x P₂ o₂ := by
  have hcard : ∀ p : Q.Crossing → Prop, ∀ [DecidablePred p],
      (Finset.univ.filter p).card = (Finset.univ.filter fun c => p (κ (.inl c))).card +
        (Finset.univ.filter fun c => p (κ (.inr c))).card := by
    intro p _
    simp only [Finset.card_filter]
    rw [← κ.sum_comp, Fintype.sum_sum_type]
  have hn : Q.numCrossings = P₁.numCrossings + P₂.numCrossings := by
    simpa [PD.Crossing] using (Fintype.card_congr κ).symm
  let E : P₁.State × P₂.State ≃ Q.State :=
    (Equiv.sumArrowEquivProdArrow P₁.Crossing P₂.Crossing Bool).symm.trans
      (κ.arrowCongr (Equiv.refl Bool))
  have hE : ∀ s c, E s (κ c) = Sum.elim s.1 s.2 c := fun s c =>
    congrArg (Sum.elim s.1 s.2) (κ.symm_apply_apply c)
  have hE₁ : ∀ s, (fun c => E s (κ (.inl c))) = s.1 := fun s => funext fun c => hE s _
  have hE₂ : ∀ s, (fun c => E s (κ (.inr c))) = s.2 := fun s => funext fun c => hE s _
  have key : ∀ s : P₁.State × P₂.State, Q.numCircles (E s) - 1 =
      (P₁.numCircles s.1 - 1) + (P₂.numCircles s.2 - 1) := fun s => by
    have h := hc (E s)
    rw [hE₁, hE₂] at h
    have := P₁.one_le_numCircles n₁ s.1
    have := P₂.one_le_numCircles n₂ s.2
    omega
  have hs : ∑ s : Q.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
      (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (Q.numCircles s - 1) =
      (∑ s : P₁.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
        (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (P₁.numCircles s - 1)) *
      ∑ s : P₂.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
        (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (P₂.numCircles s - 1) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product', ← E.sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hcard, key, pow_add, pow_add]
    simp only [hE, Sum.elim_inl, Sum.elim_inr]
    ring
  have h0 : (-1 : R) ^ Q.numCrossings = (-1) ^ P₁.numCrossings * (-1) ^ P₂.numCrossings := by
    rw [hn, pow_add]
  unfold jonesAt
  rw [hs, h0, hcard, hcard]
  simp only [h₁, h₂, mul_add, pow_add]
  ring

end LinkPoly

namespace Diagram

open FurtherTheory.Sawollek

variable {n n₁ n₂ : ℕ} {D₁ : PlaneDiagram n₁} {D₂ : PlaneDiagram n₂} {D : PlaneDiagram n}
  {e₁ : Fin n₁ ↪ Fin n} {e₂ : Fin n₂ ↪ Fin n} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {P₁ P₂ : PD} {o₁ : P₁.Orientation} {o₂ : P₂.Orientation}

namespace PD

variable (P₁ P₂) in
/-- Two codes side by side, with no arc between them and with `l` loops. -/
abbrev sideBySide (l : ℕ) : PD := { splitCode P₁ P₂ with loops := l }

/-- The circles of a state of two codes side by side are those of its two parts, up to the loops. -/
theorem numCircles_sideBySide {l : ℕ} (s : (sideBySide P₁ P₂ l).State) :
    (sideBySide P₁ P₂ l).numCircles s + (P₁.loops + P₂.loops) =
      P₁.numCircles (fun c => s (inlCrossing c)) + P₂.numCircles (fun c => s (inrCrossing c)) +
        l := by
  have hl : ∀ d, (sideBySide P₁ P₂ l).smooth s (inlDart d) =
      inlDart (P₁.smooth (fun c => s (inlCrossing c)) d) := fun d => by
    show (if (splitCode P₁ P₂).isOver (inlDart d) = s (inlCrossing d.1) then _ else _) =
      inlDart (if P₁.isOver d = s (inlCrossing d.1) then _ else _)
    rw [isOver_inlDart]
    split_ifs <;> rfl
  have hr : ∀ d, (sideBySide P₁ P₂ l).smooth s (inrDart d) =
      inrDart (P₂.smooth (fun c => s (inrCrossing c)) d) := fun d => by
    show (if (splitCode P₁ P₂).isOver (inrDart d) = s (inrCrossing d.1) then _ else _) =
      inrDart (if P₂.isOver d = s (inrCrossing d.1) then _ else _)
    rw [isOver_inrDart]
    split_ifs <;> rfl
  have e : numCycles ((sideBySide P₁ P₂ l).smoothPerm s * (sideBySide P₁ P₂ l).edgePerm) =
      numCycles (P₁.smoothPerm (fun c => s (inlCrossing c)) * P₁.edgePerm) +
        numCycles (P₂.smoothPerm (fun c => s (inrCrossing c)) * P₂.edgePerm) := by
    rw [← numCycles_sumCongr]
    refine (numCycles_eq_of_conj (sumDart P₁ P₂) _ _ ?_).symm
    rintro (d | d)
    · exact (congrArg ((sideBySide P₁ P₂ l).smooth s) (edge_inlDart d)).trans (hl _)
    · exact (congrArg ((sideBySide P₁ P₂ l).smooth s) (edge_inrDart d)).trans (hr _)
  have h0 := (sideBySide P₁ P₂ l).numCycles_smoothPerm_mul s
  have h1 := P₁.numCycles_smoothPerm_mul fun c => s (inlCrossing c)
  have h2 := P₂.numCycles_smoothPerm_mul fun c => s (inrCrossing c)
  have h3 : (sideBySide P₁ P₂ l).loops = l := rfl
  omega

/-- The sign of a crossing is read off its overcrossing strand and the directions of two darts. -/
theorem sign_eq_of_out_eq {P Q : PD} {o : P.Orientation} {q : Q.Orientation} {c : P.Crossing}
    {x : Q.Crossing} (h0 : q.out (x, 0) = o.out (c, 0)) (h1 : q.out (x, 1) = o.out (c, 1))
    (h : Q.oddOver x = P.oddOver c) : Q.sign q x = P.sign o c := by
  rw [PD.sign, PD.sign, h0, h1, h]

end PD

namespace PlaneDiagram.IsLinkSum

open PD

/-- If one of the two common components has no crossings, the codes of the two summands side by
side, with one loop less, are a code of the sum. -/
theorem exists_presents_split (h : IsLinkSum D₁ D₂ D e₁ e₂ i₁ i₂)
    (h₁ : P₁.Presents o₁ D₁) (h₂ : P₂.Presents o₂ D₂)
    (hc : ¬ ((∃ t, D₁ i₁ t ∈ D₁.crossings) ∧ ∃ t, D₂ i₂ t ∈ D₂.crossings)) :
    ∃ (l : ℕ) (q : (sideBySide P₁ P₂ l).Orientation),
      l + 1 = P₁.loops + P₂.loops ∧
      (∀ d, q.out (inlDart d) = o₁.out d) ∧ (∀ d, q.out (inrDart d) = o₂.out d) ∧
      (sideBySide P₁ P₂ l).Presents q D := by
  obtain ⟨comp₁, par₁, m₁⟩ := h₁
  obtain ⟨comp₂, par₂, m₂⟩ := h₂
  let Q : PD := sideBySide P₁ P₂ (Nat.card {k // ∀ t, D k t ∉ D.crossings})
  let q : Q.Orientation :=
    { out := fun d => Sum.elim o₁.out o₂.out ((PD.sumDart P₁ P₂).symm d)
      out_edge := fun d => by
        obtain ⟨e, rfl⟩ | ⟨e, rfl⟩ := exists_inlDart_or_inrDart d
        · rw [show Q.edge (inlDart e) = inlDart (P₁.edge e) from edge_inlDart e]
          simp only [elim_inlDart, PD.Orientation.out_edge]
        · rw [show Q.edge (inrDart e) = inrDart (P₂.edge e) from edge_inrDart e]
          simp only [elim_inrDart, PD.Orientation.out_edge]
      out_opp := fun d => by
        obtain ⟨e, rfl⟩ | ⟨e, rfl⟩ := exists_inlDart_or_inrDart d
        · rw [show Q.opp (inlDart e) = inlDart (P₁.opp e) from rfl]
          simp only [elim_inlDart, PD.Orientation.out_opp]
        · rw [show Q.opp (inrDart e) = inrDart (P₂.opp e) from rfl]
          simp only [elim_inrDart, PD.Orientation.out_opp]
      loopDir := fun _ => false }
  refine ⟨_, q, ?_, elim_inlDart _ _, elim_inrDart _ _,
    presents_of_followsAtCrossings h.left h.right h.crossings_eq h.disjoint m₁ m₂ finSumFinEquiv
      (fun c => isOver_inlDart (c, 1)) (fun c => isOver_inrDart (c, 1))
      (fun c i => elim_inlDart _ _ (c, i)) (fun c i => elim_inrDart _ _ (c, i)) _ rfl ?_ rfl⟩
  · rw [m₁.loops_eq, m₂.loops_eq, h.card_free.2 hc]
  · rintro (d | d) hd
    · refine ⟨.inl (P₁.edge d), edge_inlDart d, m₁.exists_arc_of_imp e₁ hd fun t ht => ?_⟩
      rcases h.mem_iff.1 ht with ⟨c, hc', hct⟩ | ⟨c, hc', hct⟩
      · exact e₁.injective hc' ▸ hct
      · obtain ⟨h1, rfl⟩ := (h.apply_eq_iff _ _).1 hc'.symm
        exact absurd ⟨⟨_, h1 ▸ m₁.mem_crossings d⟩, t, hct⟩ hc
    · refine ⟨.inr (P₂.edge d), edge_inrDart d, m₂.exists_arc_of_imp e₂ hd fun t ht => ?_⟩
      rcases h.mem_iff.1 ht with ⟨c, hc', hct⟩ | ⟨c, hc', hct⟩
      · obtain ⟨rfl, h1⟩ := (h.apply_eq_iff _ _).1 hc'
        exact absurd ⟨⟨t, hct⟩, _, h1 ▸ m₂.mem_crossings d⟩ hc
      · exact e₂.injective hc' ▸ hct

/-- **The Jones polynomial of a sum of diagrams.**  A sum of two diagrams has a code whose Jones
polynomial is the product of those of codes of the summands. -/
theorem exists_presents_jones_eq (h : IsLinkSum D₁ D₂ D e₁ e₂ i₁ i₂)
    (h₁ : P₁.Presents o₁ D₁) (h₂ : P₂.Presents o₂ D₂) :
    ∃ (Q : PD) (q : Q.Orientation), Q.Presents q D ∧
      LinkPoly.jones Q q = LinkPoly.jones P₁ o₁ * LinkPoly.jones P₂ o₂ := by
  have c₁ : 0 < P₁.numComponentsB := h₁.numComponents_eq ▸ i₁.pos
  have c₂ : 0 < P₂.numComponentsB := h₂.numComponents_eq ▸ i₂.pos
  by_cases hc : (∃ t, D₁ i₁ t ∈ D₁.crossings) ∧ ∃ t, D₂ i₂ t ∈ D₂.crossings
  · obtain ⟨a, b, ha, hb, hQ⟩ := h.exists_presents_connectSum h₁ h₂ hc.1 hc.2
    exact ⟨_, _, hQ, LinkPoly.jonesAt_eq_mul_of_numCircles _ finSumFinEquiv
      (fun c => sign_eq_of_out_eq (Orientation.connectSum_out_sumInl (c, 0))
        (Orientation.connectSum_out_sumInl (c, 1)) (connectSum_oddOver_castAdd c))
      (fun c => sign_eq_of_out_eq (Orientation.connectSum_out_sumInr (c, 0))
        (Orientation.connectSum_out_sumInr (c, 1)) (connectSum_oddOver_natAdd c))
      numCircles_connectSum_add_one c₁ c₂⟩
  · obtain ⟨l, q, hl, hq₁, hq₂, hQ⟩ := h.exists_presents_split h₁ h₂ hc
    refine ⟨_, q, hQ, LinkPoly.jonesAt_eq_mul_of_numCircles _ finSumFinEquiv
      (fun c => sign_eq_of_out_eq (hq₁ (c, 0)) (hq₁ (c, 1)) (isOver_inlDart (c, 1)))
      (fun c => sign_eq_of_out_eq (hq₂ (c, 0)) (hq₂ (c, 1)) (isOver_inrDart (c, 1)))
      (fun s => ?_) c₁ c₂⟩
    have := PD.numCircles_sideBySide s
    refine Nat.add_right_cancel (m := l) ?_
    rw [add_assoc, add_comm 1, hl]
    exact this

end PlaneDiagram.IsLinkSum

end Diagram
