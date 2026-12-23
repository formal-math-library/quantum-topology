import Canon.Bridge.Proofs.Knot.TwistCode
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Lemmas.Diagram.PresentsTurnOver
import Canon.Lemmas.Knot.CassonGordon.TwistDiagram
import Canon.Lemmas.Knot.DiagramUnique
import Canon.Lemmas.Knot.Sphere

/-!
# The twist knots as the edge of two plumbed bands

The twist knot with a clasp and `n` full twists is described by its diagram with two bands of half
twists, as the double twist knot `J(-2, 2 n)`, and it is the edge of an explicit surface in space:
two plumbed bands with `-1` and `n` full twists. The two descriptions give the same knots. Turned
over, the diagram is the same diagram run through backwards, so the knot is isotopic to its
reverse, and the two descriptions agree for every direction of the knot.

## Main results

* `Published.Links.TwistedKnot.isotopicB_reverse`: the edge of the bands is isotopic to its reverse.
* `Published.Links.TwistedKnot.isDoubleTwist_iff`: the knots `J(-2, 2 n)` are the knots isotopic to
  the edge of the bands.
-/

open scoped Manifold
open Metric Knot

namespace Published.Links.TwistedKnot

/-- The passages of a twist knot through its crossings can be numbered backwards so that every
passage keeps its partner and the sign of its crossing, and the upper passages become the lower
ones. -/
theorem exists_backwards (n : ℤ) :
    ∃ σ : Fin (TwistSlot.count n) → Fin (TwistSlot.count n), Function.Involutive σ ∧
      (∀ i j : Fin (TwistSlot.count n), j.val = TwistSlot.partner n i.val →
        (σ j).val = TwistSlot.partner n (σ i).val) ∧
      (∀ i, TwistSlot.isOver n (σ i).val = !TwistSlot.isOver n i.val) ∧
      (∀ i, TwistSlot.isPositive n (σ i).val = TwistSlot.isPositive n i.val) ∧
      ∀ i j : Fin (TwistSlot.count n),
        (j.val = i.val + 1 ∨ (i.val + 1 = TwistSlot.count n ∧ j.val = 0)) →
        (σ i).val = (σ j).val + 1 ∨ ((σ j).val + 1 = TwistSlot.count n ∧ (σ i).val = 0) := by
  have hc : TwistSlot.count n = 2 * TwistSlot.band n + 4 := rfl
  refine ⟨fun i => ⟨if i.val < 2 then 1 - i.val else TwistSlot.count n + 1 - i.val, ?_⟩,
    fun i => Fin.ext ?_, fun i j h => ?_, fun i => ?_, fun i => ?_, fun i j h => ?_⟩
  · have := i.isLt
    split_ifs <;> omega
  · have := i.isLt
    dsimp only
    split_ifs <;> omega
  · have := i.isLt
    have := j.isLt
    simp only [TwistSlot.partner] at h ⊢
    split_ifs at h ⊢ <;> omega
  · have hi := i.isLt
    by_cases h : i.val < 2
    · obtain h0 | h0 : i.val = 0 ∨ i.val = 1 := by omega
      all_goals simp [TwistSlot.isOver, h0]
    have e : Even (TwistSlot.count n + 1 - i.val) ↔ ¬ Even i.val := by
      simp only [Nat.even_iff]
      omega
    have key : ∀ a b : Bool, ((!a) != b) = !(a != b) := by decide
    simp only [if_neg h, TwistSlot.isOver, e, decide_not, key]
    split_ifs <;> first
      | omega
      | rfl
      | (rw [← decide_not, decide_eq_decide]; omega)
  · have := i.isLt
    simp only [TwistSlot.isPositive]
    split_ifs <;> first | rfl | omega
  · have := i.isLt
    have := j.isLt
    dsimp only
    split_ifs <;> omega

/-- The edge of the two plumbed bands is isotopic to its reverse. -/
theorem isotopicB_reverse (n : ℤ) :
    (TwistModel.twistedKnot n).IsotopicB (TwistModel.twistedKnot n).reverse := by
  obtain ⟨P, o, slot, -, hopp, hpartner, hover, hsign, hinj, hsurj, hedge, hloops, hcr⟩ :=
    exists_slots_doubleTwistDiagram n
  obtain ⟨σ, hσ, h1, h2, h3, h4⟩ := exists_backwards n
  have h := TwistModel.isDiagramOf_twistedKnot hopp hpartner hover hsign hinj hsurj hedge hloops hcr
  have hneg : (-1 : ZMod 4) = 3 := by decide
  have hs3 : ∀ c, slot (c, 3) = slot (c, 1) := fun c => hopp (c, 1)
  let o' : P.turnOver.Orientation :=
    ⟨fun d => !o.turnOver.out d, fun d => by rw [o.turnOver.out_edge],
      fun d => by rw [o.turnOver.out_opp], o.loopDir⟩
  have h' : P.turnOver.IsDiagramOf o' (TwistModel.twistedKnot n) := by
    refine TwistModel.isDiagramOf_twistedKnot (slot := fun d => σ (slot (d.1, -d.2)))
      (fun d => congrArg σ ?_) (fun c => ?_) (fun c => ?_) (fun c => ?_) (fun c c' => ?_)
      (fun i => ?_) (fun d hd => ?_) hloops hcr
    · have key : ∀ i : ZMod 4, -(i + 2) = -i + 2 := by decide
      exact (congrArg (fun i => slot (d.1, i)) (key d.2)).trans (hopp (d.1, -d.2))
    · refine h1 _ _ ?_
      rw [neg_zero, hneg, hs3]
      exact hpartner c
    · rw [h2, hneg, hs3, ← hover c]
      show (!P.isOver (c, -1)) = !P.isOver (c, 1)
      rw [hneg, P.isOver_eq c 3, P.isOver_eq c 1]
      rfl
    · have key : ∀ a b x y : Bool, (a == b) = (x == y) → ((!a) == !!b) = ((!x) == y) := by decide
      rw [h2, h3, neg_zero]
      show ((!o.out (c, -0)) == !o.out (c, -1)) = _
      rw [hneg, neg_zero, show o.out (c, 3) = !o.out (c, 1) from o.out_opp (c, 1)]
      exact key _ _ _ _ (hsign c)
    · rw [neg_zero, hneg, hs3, hσ.injective.eq_iff, hσ.injective.eq_iff]
      exact hinj c c'
    · obtain ⟨c, hc⟩ := hsurj (σ i)
      refine ⟨c, hc.imp (fun h => ?_) fun h => ?_⟩
      · rw [neg_zero, h, hσ]
      · rw [hneg, hs3, h, hσ]
    · have hd' : o.out (P.edge (d.1, -d.2)) = true := by
        rw [o.out_edge]
        exact hd
      have := h4 _ _ (hedge _ hd')
      rw [P.edge_edge] at this
      show (σ (slot ((P.edge (d.1, -d.2)).1, - -(P.edge (d.1, -d.2)).2))).val = _ ∨ _ ∧
        (σ (slot ((P.edge (d.1, -d.2)).1, - -(P.edge (d.1, -d.2)).2))).val = 0
      rwa [neg_neg]
  exact Link.equivalent_iff_isotopic_of_one.1 (h'.equivalent (h.turnOver.reverse fun d => rfl))

/-- **`Knot.TwistModel.twistedKnot` agrees with `Knot.IsDoubleTwist`.** The twist knots with a
clasp and `n` full twists, that is, the double twist knots `J(-2, 2 n)`, are the knots of the
3-sphere that are isotopic to the edge of two plumbed bands with `-1` and `n` full twists. -/
theorem isDoubleTwist_iff (n : ℤ)
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsDoubleTwist (-2) (2 * n) K ↔ K.IsotopicB (TwistModel.twistedKnot n).toSphere := by
  obtain ⟨P, o, slot, hiso, hopp, hpartner, hover, hsign, hinj, hsurj, hedge, hloops, hcr⟩ :=
    exists_slots_doubleTwistDiagram n
  have hJ := TwistModel.isDiagramOf_twistedKnot hopp hpartner hover hsign hinj hsurj hedge
    hloops hcr
  constructor
  · rintro ⟨o₀, L, hKL, D, hD, hDL⟩
    obtain ⟨o', hD'⟩ := Diagram.PD.Presents.of_iso hD hiso
    have hK : P.IsDiagramOfSphere o' K := ⟨L, hKL, D, hD', hDL⟩
    rcases hK.isotopicB_or_reverse hJ.toSphere with h | h
    · exact h
    · rw [← Link.toSphere_reverse] at h
      exact h.trans (isotopicB_reverse n).symm.toSphere
  · intro h
    obtain ⟨D, hD, hDL⟩ := hJ
    obtain ⟨o', hD'⟩ := Diagram.PD.Presents.of_iso hD hiso.symm
    exact ⟨o', _, h, D, hD', hDL⟩

end Published.Links.TwistedKnot
