import Canon.Lemmas.Jacobi.GaussianParts.Matchings
import Canon.Lemmas.Jacobi.GlueLegCount

/-!
# Gluing graphs whose legs lie on vertices

When every leg of a graph lies on a trivalent vertex no circle arises in a gluing, the glued
graph again has its legs on vertices, and gluing in two stages is gluing at once.

## Main results

* `Jacobi.Diagram.LegsOnVertices.glueProper`, `glueLoops_eq_zero`, `glue`.
* `Jacobi.GaussianParts.closeUp_joinPairs`: gluing in two stages.
-/

noncomputable section

namespace Jacobi

namespace Diagram

variable {V L : Type*} [DecidableEq V] [DecidableEq L] [Fintype L] [Finite V] {G : Diagram V L}
  {m : L → L}

/-- No circle arises when the legs lie on vertices. -/
theorem LegsOnVertices.glueProper (hG : G.LegsOnVertices) (hm : ∀ l, m (m l) = l) :
    G.GlueProper m :=
  (G.glueProper_iff_reach hm).mpr fun l => by
    obtain ⟨q, hq⟩ := hG (m l)
    refine ⟨Sum.inl q, rfl, (reach_legMap G m _).trans ?_⟩
    rw [legMap_inr, ← hq]
    exact reach_pair G m _

/-- The number of circles is zero when the legs lie on vertices. -/
theorem LegsOnVertices.glueLoops_eq_zero (hG : G.LegsOnVertices) (hm : ∀ l, m (m l) = l) :
    G.glueLoops m = 0 := by
  rw [glueLoops, Finset.filter_false_of_mem fun l _ hl => hl (hG.glueProper hm l),
    Finset.image_empty, Finset.card_empty]

/-- The glued graph has its legs on vertices. -/
theorem LegsOnVertices.glue (hG : G.LegsOnVertices) (hm : ∀ l, m (m l) = l)
    (h : G.GlueValid m) : (G.glue m h).LegsOnVertices := fun x => by
  obtain ⟨q, hq⟩ := hG x.1
  refine ⟨q, glueIncl_injective m ?_⟩
  rw [glueIncl_glue_pair]
  refine G.glueEnd_eq_of_reach hm (congrArg Sum.inr x.2) rfl Sum.inl_ne_inr ?_
  change G.Reach m (Sum.inr x.1) (Sum.inl q)
  rw [← hq]
  exact reach_pair G m _

end Diagram

/-- The contraction of a graph with its legs on vertices is the glued graph. -/
theorem Space.contract_cls_of_legsOnVertices {R : Type*} [CommRing R] {V L : Type*} [Fintype V]
    [DecidableEq V] [Fintype L] [DecidableEq L] {G : Diagram V L} (hG : G.LegsOnVertices)
    {m : L → L} (hm : ∀ l, m (m l) = l) :
    Space.contract R 0 m hm (G.cls R) = (G.glue m (G.glueValid_of_involutive hm)).cls R := by
  rw [Space.contract_cls, hG.glueLoops_eq_zero hm, pow_zero, one_smul]

namespace GaussianParts

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- A pairing followed by a pairing of the legs that it leaves free. -/
def joinPairs (m₁ : LegPairs L) (m₂ : LegPairs {l : L // m₁.1 l = l}) : LegPairs L :=
  ⟨fun l => if h : m₁.1 l = l then (m₂.1 ⟨l, h⟩).1 else m₁.1 l, fun l => by
    by_cases h : m₁.1 l = l
    · simp [h, (m₂.1 ⟨l, h⟩).2, m₂.2]
    · have h' : ¬ m₁.1 (m₁.1 l) = m₁.1 l := by rw [m₁.2]; exact fun e => h e.symm
      simp only [dif_neg h]
      rw [dif_neg h', m₁.2]⟩

omit [Fintype L] in
/-- On a leg free in the first pairing the joined pairing is the second one. -/
theorem joinPairs_of_fixed (m₁ : LegPairs L) (m₂ : LegPairs {l : L // m₁.1 l = l})
    (x : {l : L // m₁.1 l = l}) : (joinPairs m₁ m₂).1 x.1 = (m₂.1 x).1 :=
  dif_pos x.2

omit [Fintype L] in
/-- On a leg moved by the first pairing the joined pairing is the first one. -/
theorem joinPairs_of_ne (m₁ : LegPairs L) (m₂ : LegPairs {l : L // m₁.1 l = l}) {l : L}
    (h : m₁.1 l ≠ l) : (joinPairs m₁ m₂).1 l = m₁.1 l :=
  dif_neg h

/-- **Gluing in two stages is gluing at once**, for a graph with its legs on vertices. -/
theorem closeUp_joinPairs {R : Type*} [CommRing R] {V : Type*} [Fintype V] [DecidableEq V]
    {G : Diagram V L} (hG : G.LegsOnVertices) (m₁ : LegPairs L)
    (m₂ : LegPairs {l : L // m₁.1 l = l}) :
    closeUp (joinPairs m₁ m₂) (G.cls R) =
      closeUp m₂ (Space.contract R 0 m₁.1 m₁.2 (G.cls R)) := by
  rw [Space.contract_cls_of_legsOnVertices hG m₁.2]
  set G₁ := G.glue m₁.1 (G.glueValid_of_involutive m₁.2) with hG₁
  by_cases hne : ∀ x, m₂.1 x ≠ x
  swap
  · obtain ⟨x, hx⟩ := not_forall_not.mp hne
    rw [closeUp_of_fixed m₂ hx, closeUp_of_fixed (joinPairs m₁ m₂) (l := x.1)
      (by rw [joinPairs_of_fixed, hx])]
    rfl
  have hi₂ : IsEmpty {x // m₂.1 x = x} := ⟨fun x => hne x.1 x.2⟩
  have hi : IsEmpty {l : L // (joinPairs m₁ m₂).1 l = l} := ⟨fun l => by
    by_cases h : m₁.1 l.1 = l.1
    · exact hne ⟨l.1, h⟩ (Subtype.ext
        ((joinPairs_of_fixed m₁ m₂ ⟨l.1, h⟩).symm.trans l.2))
    · exact h ((joinPairs_of_ne m₁ m₂ h).symm.trans l.2)⟩
  rw [closeUp_of_ne, closeUp_of_ne, Space.contract_cls_of_legsOnVertices hG (joinPairs m₁ m₂).2,
    Space.contract_cls_of_legsOnVertices (hG.glue m₁.2 _) m₂.2]
  set e : HalfEdge V {x // m₂.1 x = x} ≃ HalfEdge V {l : L // (joinPairs m₁ m₂).1 l = l} :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.equivOfIsEmpty _ _) with he
  have hmap : G.glue (joinPairs m₁ m₂).1 (G.glueValid_of_involutive (joinPairs m₁ m₂).2) =
      (G₁.glue m₂.1 (G₁.glueValid_of_involutive m₂.2)).map e := by
    refine G.glue_eq_map_of_reach (joinPairs m₁ m₂).2 _ _ e fun a => ?_
    have hincl : ∀ b : HalfEdge V {x // m₂.1 x = x},
        Diagram.glueIncl (joinPairs m₁ m₂).1 (e b) =
          Diagram.glueIncl m₁.1 (Diagram.glueIncl m₂.1 b) := by
      rintro (q | x)
      · rfl
      · exact isEmptyElim x
    rw [hincl, hincl, Diagram.glueIncl_glue_pair]
    refine Diagram.reach_two_stage G G₁ (m₂ := m₁.1) (m' := m₂.1) ?_ (Diagram.glueIncl m₁.1)
      (fun b => Diagram.glueIncl_glue_pair _ _ _) ?_ (Diagram.reach_glueEnd G₁ m₂.1 _)
    · intro l
      by_cases h : m₁.1 l = l
      · exact Or.inl h
      · exact Or.inr (joinPairs_of_ne m₁ m₂ h).symm
    · rintro (q | x)
      · rfl
      · exact congrArg Sum.inr (joinPairs_of_fixed m₁ m₂ x).symm
  rw [hmap]
  have hrel : ∀ {A : Type _} [DecidableEq A] [IsEmpty A] (D : Diagram V A),
      Space.relabelLegs R (Equiv.equivOfIsEmpty A Empty) (D.cls R) =
        (D.relabelLegs (Equiv.equivOfIsEmpty A Empty)).cls R := fun D =>
    Space.relabelLegs_cls R _ D
  rw [hrel, hrel]
  refine congrArg (fun D : Diagram V Empty => D.cls R) ?_
  rw [Diagram.relabelLegs, Diagram.relabelLegs, Diagram.map_map]
  refine congrArg (fun f => (G₁.glue m₂.1 _).map f) ?_
  ext b
  rcases b with q | x
  · rfl
  · exact isEmptyElim x

end GaussianParts

end Jacobi

end
