/-
The edges of the cube of resolutions described by common circles and degrees.
-/
import Canon.Lemmas.Khovanov.CubeGauge
import Canon.Lemmas.Khovanov.EdgeSigns
import Canon.Lemmas.Khovanov.PlanarWeightedCube

/-!
# The edges of the cube of resolutions by circles and degrees

On a planar diagram an entry of an edge map of the Khovanov cube is `1` or `0`, and it is `1`
exactly when the circles common to the two states keep their labels and the degree is kept.  The
circles common to the two states are those away from the crossing that changes.  The signs that
count, for any ordering of the crossings, the 1-smoothings at the bigger crossings differ from
the standard signs by signs of the states.

## Main results

* `FurtherTheory.commonCircle_iff`: the circles common to two neighbouring states.
* `FurtherTheory.edgeIncidence_eq_ite`: the edge maps by common circles and degrees.
* `FurtherTheory.exists_gauge_orderSign`: change of the ordering of the crossings.
-/

namespace FurtherTheory

open Diagram KhovanovB KhovanovB.CubeCommutes

variable {X A B : Type*}

/-- When a state changes at a crossing, a circle stays as it is, as a set of arcs, exactly when it
passes through neither of the two arcs at the crossing. -/
theorem commonCircle_iff {f : X → A} {g : X → B} {p q : X} (h : MergeOrSplit f g p q) (z : X) :
    (∀ z', f z' = f z ↔ g z' = g z) ↔ f z ≠ f p ∧ f z ≠ f q := by
  rcases h with h | h
  · constructor
    · intro hz
      have hg : f z = f p ∨ f z = f q → g z = g p := (h.coarse_eq_iff z).2
      exact ⟨fun e => h.1 (e.symm.trans ((hz q).2 ((hg (Or.inl e)).trans h.2.1).symm).symm),
        fun e => h.1 (((hz p).2 (hg (Or.inr e)).symm).trans e)⟩
    · intro ⟨hp, hq⟩ z'
      rw [h.2.2 z' z]
      exact ⟨Or.inl, fun h' => h'.resolve_right fun ⟨_, h''⟩ => h''.elim hp hq⟩
  · constructor
    · intro hz
      have key : f z ≠ f p := fun e =>
        h.1 (((hz p).1 e.symm).trans ((hz q).1 (h.2.1.symm.trans e.symm)).symm)
      exact ⟨key, fun e => key (e.trans h.2.1.symm)⟩
    · intro ⟨hp, _⟩ z'
      rw [h.2.2 z' z]
      exact ⟨fun h' => h'.resolve_right fun ⟨_, h''⟩ => hp ((h.coarse_eq_iff z).2 h''), Or.inl⟩

open Classical in
/-- On a planar diagram an entry of an edge map is `1` exactly when the two states differ at the
crossing alone, the common circles keep their labels and the degree is kept; otherwise it is
`0`. -/
theorem edgeIncidence_eq_ite {D : PD} (hD : D.IsPlanar) (c : D.Crossing) (x y : EnhancedState D) :
    edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff D c x y =
      if (x.state c = false ∧ y.state = Function.update x.state c true) ∧
          (∀ z : D.Edge, (∀ z', D.circleOf x.state z' = D.circleOf x.state z ↔
              D.circleOf y.state z' = D.circleOf y.state z) →
            y.label (D.circleOf y.state z) = x.label (D.circleOf x.state z)) ∧
          y.qDegree = x.qDegree
      then 1 else 0 := by
  unfold edgeIncidence
  by_cases hs : x.state c = false ∧ y.state = Function.update x.state c true
  · have hms := mergeOrSplit_planar hD x.state y.state c hs.1 hs.2
    by_cases hlab : ∀ z : D.Edge, D.circleOf x.state z ≠ D.circleOf x.state (D.edgeOf (c, 0)) →
        D.circleOf x.state z ≠ D.circleOf x.state (D.edgeOf (c, 2)) →
        y.label (D.circleOf y.state z) = x.label (D.circleOf x.state z)
    · rw [if_pos ⟨hs.1, hs.2, (label_condition_iff c x.state y.state x.label y.label).2 hlab⟩]
      have hcommon : ∀ z : D.Edge, (∀ z', D.circleOf x.state z' = D.circleOf x.state z ↔
            D.circleOf y.state z' = D.circleOf y.state z) →
          y.label (D.circleOf y.state z) = x.label (D.circleOf x.state z) := fun z hz =>
        hlab z ((commonCircle_iff hms z).1 hz).1 ((commonCircle_iff hms z).1 hz).2
      simp only [eq_true hs, eq_true hcommon, true_and, qDegree_eq_cube]
      by_cases hpq : D.circleOf x.state (D.edgeOf (c, 0)) = D.circleOf x.state (D.edgeOf (c, 2))
      · have h' : D.dartCircle x.state (c, 0) = D.dartCircle x.state (c, 2) ∧
            D.dartCircle y.state (c, 0) ≠ D.dartCircle y.state (c, 2) :=
          ⟨hpq, (hms.split hpq).1⟩
        rw [if_neg fun h => h.1 h'.1, if_pos h']
        have e := CircleWeight.qDegree_of_split (circ := D.circleOf)
          (x := EnhancedState.equivSigma D x) (y := EnhancedState.equivSigma D y)
          (D.circleOf_surjective _) (D.circleOf_surjective _) hs.1 hs.2 (hms.split hpq) hlab
        revert e
        generalize CubeDegree.qDegree (EnhancedState.equivSigma D y) = u
        generalize CubeDegree.qDegree (EnhancedState.equivSigma D x) = v
        show _ + CircleWeight.labelSign (x.label (D.dartCircle x.state (c, 0))) =
          _ + CircleWeight.labelSign (y.label (D.dartCircle y.state (c, 0))) +
            CircleWeight.labelSign (y.label (D.dartCircle y.state (c, 2))) + 1 → _
        cases x.label (D.dartCircle x.state (c, 0)) <;>
          cases y.label (D.dartCircle y.state (c, 0)) <;>
          cases y.label (D.dartCircle y.state (c, 2)) <;> intro e <;>
          norm_num [CircleWeight.labelSign] at e <;> simp [KhovanovB.comulCoeff] <;> omega
      · have h' : D.dartCircle x.state (c, 0) ≠ D.dartCircle x.state (c, 2) ∧
            D.dartCircle y.state (c, 0) = D.dartCircle y.state (c, 2) :=
          ⟨hpq, (hms.merge hpq).2.1⟩
        rw [if_pos h']
        have e := CircleWeight.qDegree_of_merge (circ := D.circleOf)
          (x := EnhancedState.equivSigma D x) (y := EnhancedState.equivSigma D y)
          (D.circleOf_surjective _) (D.circleOf_surjective _) hs.1 hs.2 (hms.merge hpq) hlab
        revert e
        generalize CubeDegree.qDegree (EnhancedState.equivSigma D y) = u
        generalize CubeDegree.qDegree (EnhancedState.equivSigma D x) = v
        show _ + CircleWeight.labelSign (x.label (D.dartCircle x.state (c, 0))) +
            CircleWeight.labelSign (x.label (D.dartCircle x.state (c, 2))) =
          _ + CircleWeight.labelSign (y.label (D.dartCircle y.state (c, 0))) + 1 → _
        cases x.label (D.dartCircle x.state (c, 0)) <;>
          cases x.label (D.dartCircle x.state (c, 2)) <;>
          cases y.label (D.dartCircle y.state (c, 0)) <;> intro e <;>
          norm_num [CircleWeight.labelSign] at e <;> simp [KhovanovB.mulCoeff] <;> omega
    · rw [if_neg fun h => hlab ((label_condition_iff c x.state y.state x.label y.label).1 h.2.2),
        if_neg fun h => hlab fun z hp hq => h.2.1 z ((commonCircle_iff hms z).2 ⟨hp, hq⟩)]
  · rw [if_neg fun h => hs ⟨h.1, h.2.1⟩, if_neg fun h => hs h.1]

/-- For every ordering `π` of the crossings, the signs that count the 1-smoothed crossings bigger
than the one that changes differ from the standard signs by signs `η` of the states. -/
theorem exists_gauge_orderSign {n : ℕ} (π : Fin n ≃ Fin n) :
    ∃ η : (Fin n → Bool) → ℤ, (∀ s, η s * η s = 1) ∧ ∀ s c, s c = false →
      (-1 : ℤ) ^ (Finset.univ.filter fun k => π c < π k ∧ s k = true).card =
        η s * CubeCommutes.edgeSign s c * η (Function.update s c true) := by
  have e : ∀ (s : Fin n → Bool) c,
      (Finset.univ.filter fun k => π c < π k ∧ s k = true).card =
        (Finset.univ.filter fun i => π c < i ∧ (s ∘ π.symm) i = true).card := fun s c =>
    Finset.card_equiv π fun i => by simp
  refine CubeGauge.exists_gauge _ (fun s c => ?_) fun s c c' hne hc hc' => ?_
  · rw [e]
    exact afterSign_mul_self _ _
  · simp only [e, Function.update_comp_equiv, Equiv.symm_symm]
    exact afterSign_antisymm _ (π.injective.ne hne) (by simpa using hc) (by simpa using hc')

end FurtherTheory
