/-
Twist-reduced diagrams: relabelling, and the two-edge loops of alternating ones.
-/
import Canon.Diagram.TwistReduced
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.PrimeAlternating

/-!
# Twist-reduced diagrams

## Main results

* `FurtherTheory.isTwistEquivalent_of_sameTwistRegion`: crossings of one twist region are twist
  equivalent.
* `FurtherTheory.IsTwistReduced.twoEdgeLoopsInTwistRegions`: in a twist-reduced alternating diagram
  every two-edge loop of the all-`A` state graph lies in one twist region.
-/

namespace FurtherTheory

open Diagram

variable {D D' : PD}

/-- Twist equivalence is symmetric. -/
theorem IsTwistEquivalent.symm {c c' : D.Crossing} (h : IsTwistEquivalent D c c') :
    IsTwistEquivalent D c' c := by
  obtain ⟨i, j, h₁, h₂⟩ := h
  exact ⟨j, i, h₁.symm, h₂.symm⟩

/-- The regions on both sides of a bigon touch both of its crossings. -/
theorem exists_bigon_sides {c c' : D.Crossing} (h : D.BoundBigon c c') :
    ∃ i j : ZMod 4, D.nextCorner (c, i) = (c', j) ∧ D.nextCorner (c', j) = (c, i) ∧
      D.nextCorner.SameCycle (c, i + 1) (c', j - 1) ∧
        D.nextCorner.SameCycle (c, i - 1) (c', j + 1) := by
  obtain ⟨⟨x, i⟩, rfl, rfl, h⟩ := h
  have hstep : ∀ d, D.nextCorner.SameCycle d (D.nextCorner d) := fun d =>
    Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
  have he : ∀ {d d' : D.Dart}, D.nextCorner d = d' → D.edge d = (d'.1, d'.2 - 1) := by
    rintro d _ rfl
    rw [PD.nextCorner_apply]
    exact Prod.ext rfl (add_sub_cancel_right _ _).symm
  refine ⟨i, _, rfl, h, ?_, ?_⟩
  · have := hstep (D.edge (x, i))
    rw [PD.nextCorner_edge, he rfl] at this
    exact this.symm
  · have := hstep (D.edge (D.nextCorner (x, i)))
    rwa [PD.nextCorner_edge, he h] at this

/-- **Crossings of one twist region are twist equivalent.** -/
theorem isTwistEquivalent_of_sameTwistRegion {c c' : D.Crossing} (h : D.SameTwistRegion c c') :
    IsTwistEquivalent D c c' := by
  have hsymm : Std.Symm D.BoundBigon := ⟨by
    rintro c c' ⟨d, rfl, rfl, h⟩
    exact ⟨_, rfl, by rw [h], by rw [h]⟩⟩
  have hgen : Relation.ReflTransGen D.BoundBigon c c' := by
    induction h with
    | rel _ _ h => exact .single h
    | refl => exact .refl
    | symm _ _ _ ih => exact (Relation.ReflTransGen.stdSymm).symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have e : ∀ i : ZMod 4, i + 1 + 2 = i - 1 ∧ i - 1 + 2 = i + 1 ∧ i + 2 + 2 = i := by decide
  clear h
  induction hgen with
  | refl => exact ⟨0, 0, .refl _ _, .refl _ _⟩
  | @tail x y _ hxy ih =>
    obtain ⟨i, j, h₁, h₂⟩ := ih
    obtain ⟨m, m', n₁, n₂, s₁, s₂⟩ := exists_bigon_sides hxy
    have hdir : IsTwistEquivalent D x y :=
      ⟨m + 1, m' - 1, s₁, by rwa [(e m).1, (e m').2.1]⟩
    have hbig : ∀ d, D.nextCorner.SameCycle d (x, m) → d = (x, m) ∨ d = (y, m') := fun d hd => by
      obtain ⟨k, -, rfl⟩ := hd.symm.exists_pow_eq'
      clear hd
      induction k with
      | zero => exact .inl rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with ih | ih <;> rw [ih]
        exacts [.inr n₁, .inl n₂]
    have hin : ∀ i, D.nextCorner.SameCycle (c, i) (x, m) → IsTwistEquivalent D c y := fun i hi => by
      rcases hbig _ hi with h | h
      · rwa [(Prod.mk.inj h).1]
      · rw [(Prod.mk.inj h).1]
        exact ⟨0, 0, .refl _ _, .refl _ _⟩
    rcases (by decide : ∀ m j : ZMod 4, j = m ∨ j = m + 1 ∨ j = m + 2 ∨ j = m - 1) m j with
      rfl | rfl | rfl | rfl
    · exact hin i h₁
    · exact ⟨i, m' - 1, h₁.trans s₁, h₂.trans (by rwa [(e m).1, (e m').2.1])⟩
    · exact hin (i + 2) (by rwa [(e m).2.2] at h₂)
    · exact ⟨i, m' + 1, h₁.trans s₂, h₂.trans (by rwa [(e m).2.1, (e m').1])⟩

/-- A diagram is twist reduced if twist-equivalent crossings lie in one twist region. -/
theorem isTwistReduced_iff :
    IsTwistReduced D ↔ ∀ c c', IsTwistEquivalent D c c' → D.SameTwistRegion c c' :=
  ⟨fun h c c' => (h c c').1, fun h c c' => ⟨h c c', isTwistEquivalent_of_sameTwistRegion⟩⟩

/-- In an alternating diagram, crossings whose edges of the all-`A` state graph have the same ends
are twist equivalent, by a curve through the corners that the all-`A` smoothing closes off. -/
theorem exists_sameCycle_of_isLink (h : D.IsAlternating) {c c' : D.Crossing}
    {u v : D.Circle fun _ => false} (hc : (D.stateGraph fun _ => false).IsLink c u v)
    (hc' : (D.stateGraph fun _ => false).IsLink c' u v) :
    ∃ i j : ZMod 4, D.isOver (c, i) = true ∧ D.nextCorner.SameCycle (c, i) (c', j) ∧
      D.nextCorner.SameCycle (c, i + 2) (c', j + 2) := by
  have hover : ∀ c : D.Crossing, ∃ i, D.isOver (c, i) = true ∧ D.isOver (c, i + 2) = true := by
    intro c
    have key : ∀ b : Bool, ∃ i : ZMod 4, (decide (i = 1 ∨ i = 3) == b) = true ∧
        (decide (i + 2 = 1 ∨ i + 2 = 3) == b) = true := by decide
    simpa only [D.isOver_eq] using key (D.oddOver c)
  obtain ⟨i, hi, hi'⟩ := hover c
  obtain ⟨j, hj, hj'⟩ := hover c'
  have e : s(D.dartCircle (fun _ => false) (c, i), D.dartCircle (fun _ => false) (c, i + 2)) =
      s(D.dartCircle (fun _ => false) (c', j), D.dartCircle (fun _ => false) (c', j + 2)) := by
    rw [PD.sym2_dartCircle_opp, PD.sym2_dartCircle_opp]
    exact (Eq.symm hc).trans hc'
  have key := fun {d d'} => h.sameCycle_of_dartCircle_eq (k := true) (d := d) (d' := d')
  rcases Sym2.eq_iff.1 e with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · exact ⟨i, j, hi, key hi hj e₁, key hi' hj' e₂⟩
  · exact ⟨i, j + 2, hi, key hi hj' e₁, by
      rw [(by decide : ∀ j : ZMod 4, j + 2 + 2 = j) j]
      exact key hi' hj e₂⟩

/-- **In a twist-reduced alternating diagram** every two-edge loop of the all-`A` state graph lies
in one twist region. -/
theorem IsTwistReduced.twoEdgeLoopsInTwistRegions (ht : IsTwistReduced D) (h : D.IsAlternating) :
    D.TwoEdgeLoopsInTwistRegions := fun c c' _ _ hc hc' => by
  obtain ⟨i, j, -, h₁, h₂⟩ := exists_sameCycle_of_isLink h hc hc'
  exact (ht c c').1 ⟨i, j, h₁, h₂⟩

end FurtherTheory
