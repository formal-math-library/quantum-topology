/-
The arrows across an arc of a Gauss diagram of a plane diagram balance.
-/
import Canon.Lemmas.Diagram.PlanarCrossings
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.GaussDiagram.StateSum

/-!
# The arrows across an arrow of a Gauss diagram of a plane diagram balance

A crossing of a closed plane curve cuts the curve into two lobes, each of which is a closed
curve.  The two lobes cross each other as often from the left as from the right, since the
intersection number of two closed curves in the plane vanishes.  For a Gauss diagram of a plane
diagram this says: let `S` be the arc of a circle from one end of an arrow `a` to its other end;
then the signs of the other arrows that point into `S` add up to the same number as the signs of
those that point out of `S` (`Diagram.PlaneDiagram.HasGaussDiagram.sum_sign_arc`).  Unlike Gauss's
parity condition, this condition sees the signs and the directions of the arrows.

The proof works on a code of the diagram, which is planar:

* `Diagram.PD.IsPlanar.card_arc_cross`: on a planar oriented code let `A` be a set of darts along
  which a strand leaves a crossing, which forms a walk from a crossing back to the same crossing.
  Away from that crossing, the crossings at which the walk meets the rest of the code from the
  right are as many as those at which it meets it from the left.  The walk is a one-cycle of the
  map, hence the coboundary of a function on the faces
  (`CombinatorialMapB.exists_face_potential`), and the sum of its crossings with the rest of the
  code telescopes.
* `Diagram.PD.IsPlanar.sum_sign_arc`: the same for the passages of the Gauss code of the code,
  with the local writhes.
* `GaussDiagramB.sum_sign_arc_of_equiv`: the same for a Gauss diagram whose arrows are the
  crossings of the code.
-/

open CombinatorialMapB Reidemeister

open scoped Manifold

namespace Diagram

namespace PD

variable {P : PD}

/-- A sum over the darts along which a strand leaves a crossing does not change when every dart is
replaced by the dart along which the strand leaves the next crossing. -/
theorem sum_out_step (o : P.Orientation) (F : P.Dart → ℚ) :
    ∑ d, (if o.out d = true then F (P.opp (P.edge d)) else 0) =
      ∑ d, (if o.out d = true then F d else 0) := by
  rw [← Equiv.sum_comp (P.oppPerm * P.edgePerm) fun d => if o.out d = true then F d else 0]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h : o.out (P.opp (P.edge d)) = o.out d := by
    rw [o.out_opp, o.out_edge, Bool.not_not]
  show _ = if o.out (P.opp (P.edge d)) = true then F (P.opp (P.edge d)) else 0
  rw [h]

/-- Let `A` be a set of darts along which a strand leaves a crossing that forms a walk from the
dart `x` to the dart `y`: a dart lies in `A` exactly if the next dart of its strand is `y`, or
lies in `A` and is not `x`.  Then a sum over `A` changes by `F y - F x` when every dart is
replaced by the next dart of its strand. -/
theorem sum_arc_step (o : P.Orientation) (A : P.Dart → Prop) [DecidablePred A]
    (hA : ∀ d, A d → o.out d = true) {x y : P.Dart} (hx : A x) (hy : ¬ A y)
    (hyo : o.out y = true)
    (hstep : ∀ d, o.out d = true →
      (A d ↔ (A (P.opp (P.edge d)) ∧ P.opp (P.edge d) ≠ x) ∨ P.opp (P.edge d) = y))
    (F : P.Dart → ℚ) :
    ∑ d, (if A d then F (P.opp (P.edge d)) else 0) =
      ∑ d, (if A d then F d else 0) - F x + F y := by
  classical
  have h1 : ∀ d, (if A d then F (P.opp (P.edge d)) else 0) =
      (fun d' => if o.out d' = true ∧ ((A d' ∧ d' ≠ x) ∨ d' = y) then F d' else 0)
        ((P.oppPerm * P.edgePerm) d) := by
    intro d
    show _ = if o.out (P.opp (P.edge d)) = true ∧
        ((A (P.opp (P.edge d)) ∧ P.opp (P.edge d) ≠ x) ∨ P.opp (P.edge d) = y) then
          F (P.opp (P.edge d)) else 0
    have hW : o.out (P.opp (P.edge d)) = o.out d := by
      rw [o.out_opp, o.out_edge, Bool.not_not]
    by_cases hd : o.out d = true
    · by_cases hAd : A d
      · rw [if_pos hAd, if_pos ⟨hW.trans hd, (hstep d hd).1 hAd⟩]
      · rw [if_neg hAd, if_neg fun h => hAd ((hstep d hd).2 h.2)]
    · rw [if_neg fun h => hd (hA d h), if_neg fun h => hd (hW ▸ h.1)]
  rw [Finset.sum_congr rfl fun d _ => h1 d,
    Equiv.sum_comp (P.oppPerm * P.edgePerm)
      fun d' => if o.out d' = true ∧ ((A d' ∧ d' ≠ x) ∨ d' = y) then F d' else 0]
  have h2 : ∀ d, (if o.out d = true ∧ ((A d ∧ d ≠ x) ∨ d = y) then F d else 0) =
      (if A d then F d else 0) - (if d = x then F x else 0) + (if d = y then F y else 0) := by
    intro d
    by_cases hdx : d = x
    · subst hdx
      have hne : d ≠ y := fun h => hy (h ▸ hx)
      simp [hx, hne]
    · by_cases hdy : d = y
      · subst hdy
        simp [hy, hyo, hdx]
      · by_cases hAd : A d
        · simp [hAd, hA d hAd, hdx, hdy]
        · simp [hAd, hdx, hdy]
  rw [Finset.sum_congr rfl fun d _ => h2 d, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq' Finset.univ x fun _ => F x, Finset.sum_ite_eq' Finset.univ y fun _ => F y]
  simp

/-- The two darts along which the strands leave a crossing are the only such darts at that
crossing. -/
theorem eq_or_eq_of_out (o : P.Orientation) {x y d : P.Dart} (hxo : o.out x = true)
    (hyo : o.out y = true) (hxy : y = P.rot x ∨ x = P.rot y) (hd : o.out d = true)
    (hdx : d.1 = x.1) : d = x ∨ d = y := by
  have key : ∀ f : ZMod 4 → Bool, (∀ i, f (i + 2) = !f i) → ∀ i j k : ZMod 4,
      f j = true → f k = true → f i = true → (k = j + 1 ∨ j = k + 1) → i = j ∨ i = k := by
    decide
  obtain ⟨c, j⟩ := x
  obtain ⟨c', k⟩ := y
  obtain ⟨c'', i⟩ := d
  obtain rfl : c'' = c := hdx
  have hc : c' = c'' ∧ (k = j + 1 ∨ j = k + 1) := by
    rcases hxy with h | h
    · exact ⟨congrArg Prod.fst h, Or.inl (congrArg Prod.snd h)⟩
    · exact ⟨(congrArg Prod.fst h).symm, Or.inr (congrArg Prod.snd h)⟩
  obtain ⟨rfl, hjk⟩ := hc
  rcases key (fun i => o.out (c', i)) (fun i => o.out_opp (c', i)) i j k hxo hyo hd hjk with h | h
  · exact Or.inl (Prod.ext rfl h)
  · exact Or.inr (Prod.ext rfl h)

/-- **A closed walk on a planar code crosses the rest of the code equally often in both
directions.**  On a planar oriented code let `A` be a set of darts along which a strand leaves a
crossing, and let `x` in `A` and `y` outside `A` be the two such darts at one crossing.  Suppose
that `A` is a walk from `x` to `y`: a dart lies in `A` exactly if the next dart of its strand is
`y`, or lies in `A` and is not `x`.  Then, away from the crossing of `x`, the crossings at which
the two departing darts are a dart outside `A` followed counterclockwise by a dart of `A` are as
many as those at which they are a dart of `A` followed by a dart outside `A`. -/
theorem IsPlanar.card_arc_cross (h : P.IsPlanar) (o : P.Orientation) (A : P.Dart → Prop)
    [DecidablePred A] (hA : ∀ d, A d → o.out d = true) {x y : P.Dart} (hx : A x) (hy : ¬ A y)
    (hyo : o.out y = true) (hxy : y = P.rot x ∨ x = P.rot y)
    (hstep : ∀ d, o.out d = true →
      (A d ↔ (A (P.opp (P.edge d)) ∧ P.opp (P.edge d) ≠ x) ∨ P.opp (P.edge d) = y)) :
    (Finset.univ.filter fun d : P.Dart =>
        d.1 ≠ x.1 ∧ o.out d = true ∧ o.out (P.rot d) = true ∧ ¬ A d ∧ A (P.rot d)).card =
      (Finset.univ.filter fun d : P.Dart =>
        d.1 ≠ x.1 ∧ o.out d = true ∧ o.out (P.rot d) = true ∧ A d ∧ ¬ A (P.rot d)).card := by
  classical
  have hxo : o.out x = true := hA x hx
  have hyx : y.1 = x.1 := by
    rcases hxy with h' | h'
    · exact (show y.1 = (P.rot x).1 from congrArg Prod.fst h')
    · exact (show x.1 = (P.rot y).1 from congrArg Prod.fst h').symm
  have hout_xy : ∀ d : P.Dart, o.out d = true → d.1 = x.1 → d = x ∨ d = y :=
    fun d hd hdx => eq_or_eq_of_out o hxo hyo hxy hd hdx
  -- the walk as a chain: `1` on its darts, `-1` on the other ends of their arcs
  let z : P.Dart → ℚ := fun d => (if A d then 1 else 0) - (if A (P.edge d) then 1 else 0)
  have hz_edge : ∀ d, z (P.edgePerm d) = -z d := by
    intro d
    show ((if A (P.edge d) then (1 : ℚ) else 0) - (if A (P.edge (P.edge d)) then 1 else 0)) =
      -((if A d then 1 else 0) - (if A (P.edge d) then 1 else 0))
    rw [P.edge_edge]
    ring
  -- the chain is a cycle: the walk arrives at every crossing as often as it leaves it
  have hcycle : ∀ u : P.Dart → ℚ, (∀ d, u (P.rotPerm d) = u d) → ∑ d, u d * z d = 0 := by
    intro u hu
    have hu' : ∀ d, u (P.opp d) = u d := fun d => by
      rw [← P.rot_rot]
      exact (hu (P.rot d)).trans (hu d)
    have e1 : ∀ d, u d * z d = (if A d then u d else 0) - (if A (P.edge d) then u d else 0) := by
      intro d
      show u d * ((if A d then (1 : ℚ) else 0) - (if A (P.edge d) then 1 else 0)) = _
      split_ifs <;> ring
    have e2 : ∑ d, (if A (P.edge d) then u d else 0) =
        ∑ d, (if A d then u (P.opp (P.edge d)) else 0) := by
      rw [← Equiv.sum_comp P.edgePerm fun d => if A d then u (P.opp (P.edge d)) else 0]
      refine Finset.sum_congr rfl fun d _ => ?_
      show _ = if A (P.edge d) then u (P.opp (P.edge (P.edge d))) else 0
      rw [P.edge_edge, hu']
    have hu_xy : u x = u y := by
      rcases hxy with h' | h'
      · rw [h']
        exact (hu x).symm
      · rw [h']
        exact hu y
    rw [Finset.sum_congr rfl fun d _ => e1 d, Finset.sum_sub_distrib, e2,
      sum_arc_step o A hA hx hy hyo hstep u, hu_xy]
    ring
  -- on a planar code the cycle is the coboundary of a function on the faces
  obtain ⟨g, hg, hzg⟩ := exists_face_potential (K := ℚ) P.rotPerm P.edgePerm P.edge_edge
    P.edge_ne h.numOrbits_add z hz_edge hcycle
  have hgr : ∀ d, g (P.rot d) = g (P.edge d) := by
    intro d
    have h' := hg (P.edge d)
    rw [show P.edgePerm (P.edge d) = d from P.edge_edge d] at h'
    exact h'
  have hzr : ∀ d, z d = g d - g (P.rot d) := fun d => by
    rw [hgr]
    exact hzg d
  -- the crossings of the walk with the darts outside it telescope
  have hpt : ∀ d, z (P.rot d) = g (P.opp (P.opp (P.edge d))) - g (P.opp d) := by
    intro d
    rw [hzr, P.rot_rot, P.opp_opp, hgr]
  have hsum : ∑ d, (if o.out d = true ∧ ¬ A d then z (P.rot d) else 0) =
      g (P.opp x) - g (P.opp y) := by
    have e : ∀ d, (if o.out d = true ∧ ¬ A d then z (P.rot d) else 0) =
        ((if o.out d = true then g (P.opp (P.opp (P.edge d))) else 0) -
          (if A d then g (P.opp (P.opp (P.edge d))) else 0)) -
        ((if o.out d = true then g (P.opp d) else 0) - (if A d then g (P.opp d) else 0)) := by
      intro d
      rw [hpt]
      by_cases hd : o.out d = true
      · by_cases hAd : A d
        · simp [hd, hAd]
        · simp [hd, hAd]
      · have hAd : ¬ A d := fun h' => hd (hA d h')
        simp [hd, hAd]
    have s1 := sum_out_step o fun d => g (P.opp d)
    have s2 := sum_arc_step o A hA hx hy hyo hstep fun d => g (P.opp d)
    beta_reduce at s1 s2
    rw [Finset.sum_congr rfl fun d _ => e d, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, s1, s2]
    ring
  -- the term of the dart `y`
  have hy_term : g (P.opp x) - g (P.opp y) = z (P.rot y) := by
    rcases hxy with h' | h'
    · rw [h']
      simp only [hzr, ← P.rot_rot]
    · have h1 : z (P.rot y) = 1 := by
        have ha : A (P.rot y) := h' ▸ hx
        have hb : ¬ A (P.edge (P.rot y)) := fun hc => by
          have h2 := hA _ hc
          rw [o.out_edge, hA _ ha] at h2
          exact absurd h2 (by decide)
        show ((if A (P.rot y) then (1 : ℚ) else 0) - (if A (P.edge (P.rot y)) then 1 else 0)) = 1
        rw [if_pos ha, if_neg hb, sub_zero]
      have h2 : z (P.opp y) = -1 := by
        have ha : ¬ A (P.opp y) := fun hc => by
          have h3 := hA _ hc
          rw [o.out_opp, hyo] at h3
          exact absurd h3 (by decide)
        have hb : A (P.edge (P.opp y)) := by
          have h3 : o.out (P.edge (P.opp y)) = true := by
            rw [o.out_edge, o.out_opp, hyo]
            rfl
          refine (hstep _ h3).2 (Or.inr ?_)
          rw [P.edge_edge, P.opp_opp]
        show ((if A (P.opp y) then (1 : ℚ) else 0) - (if A (P.edge (P.opp y)) then 1 else 0)) = -1
        rw [if_neg ha, if_pos hb, zero_sub]
      have h3 := hzr (P.opp y)
      rw [h2] at h3
      rw [h1, h']
      simp only [← P.rot_rot] at h3 ⊢
      linarith
  have htot : ∑ d, (if o.out d = true ∧ ¬ A d ∧ d ≠ y then z (P.rot d) else 0) = 0 := by
    have e : ∀ d, (if o.out d = true ∧ ¬ A d ∧ d ≠ y then z (P.rot d) else 0) =
        (if o.out d = true ∧ ¬ A d then z (P.rot d) else 0) -
          (if d = y then z (P.rot y) else 0) := by
      intro d
      by_cases hdy : d = y
      · subst hdy
        simp [hyo, hy]
      · simp [hdy]
    rw [Finset.sum_congr rfl fun d _ => e d, Finset.sum_sub_distrib, hsum, hy_term,
      Finset.sum_ite_eq' Finset.univ y fun _ => z (P.rot y)]
    simp
  -- the two kinds of crossings of the walk with the rest
  have ht : ∀ d, (if o.out d = true ∧ ¬ A d ∧ d ≠ y then z (P.rot d) else 0) =
      (if d.1 ≠ x.1 ∧ o.out d = true ∧ o.out (P.rot d) = true ∧ ¬ A d ∧ A (P.rot d) then
        (1 : ℚ) else 0) -
      (if o.out d = true ∧ ¬ A d ∧ d ≠ y ∧ A (P.edge (P.rot d)) then (1 : ℚ) else 0) := by
    intro d
    by_cases hc : o.out d = true ∧ ¬ A d ∧ d ≠ y
    · obtain ⟨hd, hAd, hdy⟩ := hc
      have hdx : d.1 ≠ x.1 := fun h' => by
        rcases hout_xy d hd h' with rfl | rfl
        · exact hAd hx
        · exact hdy rfl
      rw [if_pos ⟨hd, hAd, hdy⟩]
      show ((if A (P.rot d) then (1 : ℚ) else 0) - (if A (P.edge (P.rot d)) then 1 else 0)) = _
      by_cases h1 : A (P.rot d)
      · have h2 : ¬ A (P.edge (P.rot d)) := fun h' => by
          have h3 := hA _ h'
          rw [o.out_edge, hA _ h1] at h3
          exact absurd h3 (by decide)
        simp [hd, hAd, hdy, hdx, h1, h2, hA _ h1]
      · simp [hd, hAd, hdy, h1]
    · rw [if_neg hc, if_neg fun h' => hc ⟨h'.2.1, h'.2.2.2.1, fun hdy => h'.1 (hdy ▸ hyx)⟩,
        if_neg fun h' => hc ⟨h'.1, h'.2.1, h'.2.2.1⟩, sub_zero]
  have hsecond : ∑ d, (if o.out d = true ∧ ¬ A d ∧ d ≠ y ∧ A (P.edge (P.rot d)) then
        (1 : ℚ) else 0) =
      ∑ d, (if d.1 ≠ x.1 ∧ o.out d = true ∧ o.out (P.rot d) = true ∧ A d ∧ ¬ A (P.rot d) then
        (1 : ℚ) else 0) := by
    rw [← Equiv.sum_comp P.rotPerm fun d =>
      if o.out d = true ∧ ¬ A d ∧ d ≠ y ∧ A (P.edge (P.rot d)) then (1 : ℚ) else 0]
    refine Finset.sum_congr rfl fun d _ => ?_
    show (if o.out (P.rot d) = true ∧ ¬ A (P.rot d) ∧ P.rot d ≠ y ∧
      A (P.edge (P.rot (P.rot d))) then (1 : ℚ) else 0) = _
    rw [P.rot_rot]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have h5 : o.out d = true := by
        have h' := hA _ h4
        rw [o.out_edge, o.out_opp, Bool.not_not] at h'
        exact h'
      have h6 := (hstep (P.edge (P.opp d)) (hA _ h4)).1 h4
      rw [P.edge_edge, P.opp_opp] at h6
      rcases h6 with ⟨h7, h8⟩ | h7
      · refine ⟨fun hc => ?_, h5, h1, h7, h2⟩
        rcases hout_xy d h5 hc with h9 | h9
        · exact h8 h9
        · exact hy (h9 ▸ h7)
      · rcases hout_xy (P.rot d) h1 ((congrArg Prod.fst h7).trans hyx) with h9 | h9
        · exact absurd hx (h9 ▸ h2)
        · exact absurd h9 h3
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h3, h5, fun hc => h1 ((congrArg Prod.fst hc).trans hyx), ?_⟩
      have h6 : o.out (P.edge (P.opp d)) = true := by
        rw [o.out_edge, o.out_opp, h2]
        rfl
      refine (hstep _ h6).2 (Or.inl ?_)
      rw [P.edge_edge, P.opp_opp]
      exact ⟨h4, fun hc => h1 (congrArg Prod.fst hc)⟩
  rw [Finset.sum_congr rfl fun d _ => ht d, Finset.sum_sub_distrib, hsecond, Finset.sum_boole,
    Finset.sum_boole, sub_eq_zero] at htot
  exact_mod_cast htot

/-- The passage of a dart is the passage of the opposite dart of its crossing. -/
theorem pdPassage_opp (d : P.Dart) : pdPassage P (P.opp d) = pdPassage P d := by
  have key : ∀ i : ZMod 4, decide (i + 2 = 1 ∨ i + 2 = 3) = decide (i = 1 ∨ i = 3) := by decide
  obtain ⟨c, i⟩ := d
  refine Prod.ext rfl ?_
  show P.isOver (c, i + 2) = P.isOver (c, i)
  rw [P.isOver_eq, P.isOver_eq, key]

/-- **The passages of a closed walk on a planar code balance.**  On a planar oriented code let
`S` be a set of passages that forms a walk from the passage `(c, b)` to the other passage of the
crossing `c`: a passage lies in `S` exactly if its successor is `(c, !b)`, or lies in `S` and is
not `(c, b)`.  Then the local writhes of the crossings other than `c` whose upper passage lies in
`S` and whose lower passage does not have the same sum as those of the crossings whose lower
passage lies in `S` and whose upper passage does not. -/
theorem IsPlanar.sum_sign_arc (h : P.IsPlanar) (o : P.Orientation)
    (S : P.Crossing × Bool → Prop) [DecidablePred S] (c : P.Crossing) (b : Bool)
    (hcb : S (c, b)) (hcb' : ¬ S (c, !b))
    (hstep : ∀ q, S q ↔ (S ((gaussOfPD P o).nxt q) ∧ (gaussOfPD P o).nxt q ≠ (c, b)) ∨
      (gaussOfPD P o).nxt q = (c, !b)) :
    ∑ c' ∈ Finset.univ.filter (fun c' => c' ≠ c ∧ S (c', true) ∧ ¬ S (c', false)),
        P.sign o c' =
      ∑ c' ∈ Finset.univ.filter (fun c' => c' ≠ c ∧ S (c', false) ∧ ¬ S (c', true)),
        P.sign o c' := by
  classical
  let A : P.Dart → Prop := fun d => o.out d = true ∧ S (pdPassage P d)
  have hA : ∀ d, A d → o.out d = true := fun d hd => hd.1
  obtain ⟨x, hxo, hpx⟩ : ∃ x, o.out x = true ∧ pdPassage P x = (c, b) :=
    ⟨_, out_pdOutDart P o _, pdPassage_pdOutDart P o _⟩
  obtain ⟨y, hyo, hpy⟩ : ∃ y, o.out y = true ∧ pdPassage P y = (c, !b) :=
    ⟨_, out_pdOutDart P o _, pdPassage_pdOutDart P o _⟩
  have hinj : ∀ d d' : P.Dart, o.out d = true → o.out d' = true →
      pdPassage P d = pdPassage P d' → d = d' := by
    intro d d' hd hd' h'
    rw [← pdOutDart_pdPassage P o d hd, ← pdOutDart_pdPassage P o d' hd', h']
  have hx : A x := ⟨hxo, by rw [hpx]; exact hcb⟩
  have hy : ¬ A y := fun h' => hcb' (by have h2 := h'.2; rwa [hpy] at h2)
  have hx1 : x.1 = c := congrArg Prod.fst hpx
  have hy1 : y.1 = c := congrArg Prod.fst hpy
  have hxy : y = P.rot x ∨ x = P.rot y := by
    have key : ∀ f : ZMod 4 → Bool, (∀ i, f (i + 1) = !f i) → ∀ i j : ZMod 4, f j = !f i →
        j = i + 1 ∨ i = j + 1 := by decide
    have hxb : P.isOver (c, x.2) = b := by
      have h' : P.isOver x = b := congrArg Prod.snd hpx
      rwa [show x = (c, x.2) from Prod.ext hx1 rfl] at h'
    have hyb : P.isOver (c, y.2) = !b := by
      have h' : P.isOver y = !b := congrArg Prod.snd hpy
      rwa [show y = (c, y.2) from Prod.ext hy1 rfl] at h'
    rcases key (fun i => P.isOver (c, i)) (P.isOver_rot c) x.2 y.2 (by rw [hyb, hxb]) with h' | h'
    · exact Or.inl (Prod.ext (hy1.trans hx1.symm) h')
    · exact Or.inr (Prod.ext (hx1.trans hy1.symm) h')
  have hstepA : ∀ d, o.out d = true →
      (A d ↔ (A (P.opp (P.edge d)) ∧ P.opp (P.edge d) ≠ x) ∨ P.opp (P.edge d) = y) := by
    intro d hd
    have hW : o.out (P.opp (P.edge d)) = true := by
      rw [o.out_opp, o.out_edge, hd]
      rfl
    have hp : (gaussOfPD P o).nxt (pdPassage P d) = pdPassage P (P.opp (P.edge d)) := by
      rw [gaussOfPD_nxt_pdPassage P o d hd, pdPassage_opp]
    have h1 := hstep (pdPassage P d)
    rw [hp] at h1
    have hex : pdPassage P (P.opp (P.edge d)) = (c, b) ↔ P.opp (P.edge d) = x :=
      ⟨fun h' => hinj _ _ hW hxo (h'.trans hpx.symm), fun h' => h' ▸ hpx⟩
    have hey : pdPassage P (P.opp (P.edge d)) = (c, !b) ↔ P.opp (P.edge d) = y :=
      ⟨fun h' => hinj _ _ hW hyo (h'.trans hpy.symm), fun h' => h' ▸ hpy⟩
    constructor
    · rintro ⟨-, hS⟩
      rcases h1.1 hS with ⟨h2, h3⟩ | h2
      · exact Or.inl ⟨⟨hW, h2⟩, fun h' => h3 (hex.2 h')⟩
      · exact Or.inr (hey.1 h2)
    · rintro (⟨⟨-, h2⟩, h3⟩ | h2)
      · exact ⟨hd, h1.2 (Or.inl ⟨h2, fun h' => h3 (hex.1 h')⟩)⟩
      · exact ⟨hd, h1.2 (Or.inr (hey.2 h2))⟩
  have hcard := h.card_arc_cross o A hA hx hy hyo hxy hstepA
  rw [Finset.sum_filter, Finset.sum_filter, P.sum_eq_sum_out_rot o, P.sum_eq_sum_out_rot o,
    ← sub_eq_zero, ← Finset.sum_sub_distrib]
  have hpoint : ∀ d ∈ Finset.univ.filter fun d : P.Dart =>
      o.out d = true ∧ o.out (P.rot d) = true,
      ((if d.1 ≠ c ∧ S (d.1, true) ∧ ¬ S (d.1, false) then P.sign o d.1 else 0) -
        (if d.1 ≠ c ∧ S (d.1, false) ∧ ¬ S (d.1, true) then P.sign o d.1 else 0)) =
      (if d.1 ≠ x.1 ∧ A d ∧ ¬ A (P.rot d) then (1 : ℤ) else 0) -
        (if d.1 ≠ x.1 ∧ ¬ A d ∧ A (P.rot d) then (1 : ℤ) else 0) := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    rw [P.sign_eq_of_out o hd.1 hd.2, hx1]
    have hp' : pdPassage P (P.rot d) = (d.1, !P.isOver d) :=
      Prod.ext rfl (P.isOver_rot d.1 d.2)
    have eA : A d ↔ S (d.1, P.isOver d) := ⟨fun h' => h'.2, fun h' => ⟨hd.1, h'⟩⟩
    have eA' : A (P.rot d) ↔ S (d.1, !P.isOver d) :=
      ⟨fun h' => by have h2 := h'.2; rwa [hp'] at h2, fun h' => ⟨hd.2, by rw [hp']; exact h'⟩⟩
    simp only [eA, eA']
    cases P.isOver d <;> by_cases h1 : S (d.1, true) <;> by_cases h2 : S (d.1, false) <;>
      by_cases h3 : d.1 = c <;> simp [h1, h2, h3]
  rw [Finset.sum_congr rfl hpoint, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole,
    Finset.filter_filter, Finset.filter_filter, sub_eq_zero]
  have e1 : (Finset.univ.filter fun d : P.Dart =>
      (o.out d = true ∧ o.out (P.rot d) = true) ∧ d.1 ≠ x.1 ∧ A d ∧ ¬ A (P.rot d)) =
      Finset.univ.filter fun d : P.Dart =>
        d.1 ≠ x.1 ∧ o.out d = true ∧ o.out (P.rot d) = true ∧ A d ∧ ¬ A (P.rot d) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have e2 : (Finset.univ.filter fun d : P.Dart =>
      (o.out d = true ∧ o.out (P.rot d) = true) ∧ d.1 ≠ x.1 ∧ ¬ A d ∧ A (P.rot d)) =
      Finset.univ.filter fun d : P.Dart =>
        d.1 ≠ x.1 ∧ o.out d = true ∧ o.out (P.rot d) = true ∧ ¬ A d ∧ A (P.rot d) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [e1, e2, hcard]

end PD

end Diagram

namespace GaussDiagramB

open Diagram Reidemeister

variable {n : ℕ} {P : PD} {o : P.Orientation} {G : GaussDiagramB n}
  {e : P.Crossing ≃ Fin G.arrows}

/-- **The arrows across an arc balance, for a Gauss diagram and a planar code.**  Let the arrows
of the Gauss diagram `G` be the crossings of the planar oriented code `(P, o)`, with the same
signs and the same successor of every passage.  Let `S` be a set of arrow ends that forms an arc
from the end `(a, b)` of an arrow `a` to its other end: an end lies in `S` exactly if its
successor is `(a, !b)`, or lies in `S` and is not `(a, b)`.  Then the signs of the arrows other
than `a` whose head lies in `S` and whose tail does not have the same sum as the signs of those
whose tail lies in `S` and whose head does not. -/
theorem sum_sign_arc_of_equiv (hP : P.IsPlanar)
    (hsgn : ∀ c, G.sign (e c) = 1 ↔ (gaussOfPD P o).sgn c = true)
    (hnxt : ∀ q : P.Crossing × Bool, G.next (e q.1, !q.2) =
      (e ((gaussOfPD P o).nxt q).1, !((gaussOfPD P o).nxt q).2))
    (S : Fin G.arrows × Bool → Prop) [DecidablePred S] (a : Fin G.arrows) (b : Bool)
    (ha : S (a, b)) (ha' : ¬ S (a, !b))
    (hstep : ∀ x, S x ↔ (S (G.next x) ∧ G.next x ≠ (a, b)) ∨ G.next x = (a, !b)) :
    ∑ a' ∈ Finset.univ.filter (fun a' => a' ≠ a ∧ S (head a') ∧ ¬ S (tail a')),
        (G.sign a' : ℤ) =
      ∑ a' ∈ Finset.univ.filter (fun a' => a' ≠ a ∧ S (tail a') ∧ ¬ S (head a')),
        (G.sign a' : ℤ) := by
  classical
  have hsign : ∀ c, P.sign o c = (G.sign (e c) : ℤ) := by
    intro c
    have h1 := hsgn c
    rw [gaussOfPD_sgn] at h1
    unfold PD.sign
    rcases Int.units_eq_one_or (G.sign (e c)) with h2 | h2
    · rw [if_pos (h1.1 h2), h2]
      rfl
    · have h3 : ¬ ((o.out (c, 0) == o.out (c, 1)) != P.oddOver c) = true := fun h3 => by
        have h4 := h1.2 h3
        rw [h2] at h4
        exact absurd h4 (by decide)
      rw [if_neg h3, h2]
      rfl
  have e1 : ∀ (q : P.Crossing × Bool) (b' : Bool),
      (e q.1, !q.2) = (a, b') ↔ q = (e.symm a, !b') := by
    rintro ⟨c', b''⟩ b'
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h2, h3⟩
      exact ⟨by rw [← h2, e.symm_apply_apply], by rw [← h3, Bool.not_not]⟩
    · rintro ⟨h2, h3⟩
      exact ⟨by rw [h2, e.apply_symm_apply], by rw [h3, Bool.not_not]⟩
  have key := hP.sum_sign_arc o (fun q => S (e q.1, !q.2)) (e.symm a) (!b)
    (by simpa using ha) (by simpa using ha') (by
      intro q
      have h1 := hstep (e q.1, !q.2)
      rw [hnxt q] at h1
      simp only [ne_eq, e1] at h1
      exact h1)
  rw [Finset.sum_filter, Finset.sum_filter] at key ⊢
  rw [← Equiv.sum_comp e, ← Equiv.sum_comp e]
  simp only [hsign] at key
  have e2 : ∀ c', e c' ≠ a ↔ c' ≠ e.symm a := fun c' => by
    rw [ne_eq, ne_eq, e.eq_symm_apply]
  simp only [e2]
  exact key.symm

end GaussDiagramB

namespace Diagram.PlaneDiagram

open GaussDiagramB Reidemeister

/-- **The arrows across an arc balance.**  In a Gauss diagram of a plane diagram let `S` be a set
of arrow ends that forms an arc of a circle from the end `(a, b)` of an arrow `a` to its other
end: an end lies in `S` exactly if its successor is `(a, !b)`, or lies in `S` and is not
`(a, b)`.  Then the signs of the arrows other than `a` that point into `S` from outside add up to
the same number as the signs of those that point out of `S`: the two lobes into which the crossing
of `a` cuts its curve cross each other as often from the left as from the right. -/
theorem HasGaussDiagram.sum_sign_arc {n : ℕ} {D : PlaneDiagram n} {G : GaussDiagramB n}
    (hG : D.HasGaussDiagram G) (S : Fin G.arrows × Bool → Prop) [DecidablePred S]
    (a : Fin G.arrows) (b : Bool) (ha : S (a, b)) (ha' : ¬ S (a, !b))
    (hstep : ∀ x, S x ↔ (S (G.next x) ∧ G.next x ≠ (a, b)) ∨ G.next x = (a, !b)) :
    ∑ a' ∈ Finset.univ.filter (fun a' => a' ≠ a ∧ S (head a') ∧ ¬ S (tail a')),
        (G.sign a' : ℤ) =
      ∑ a' ∈ Finset.univ.filter (fun a' => a' ≠ a ∧ S (tail a') ∧ ¬ S (head a')),
        (G.sign a' : ℤ) := by
  obtain ⟨L, hD⟩ := D.exists_isProjectionOf
  obtain ⟨P, o, hP⟩ := PD.exists_presents D
  have hpl := hP.isPlanar
  obtain ⟨comp, par, hm⟩ := hP
  have h₁ := gaussReadOff_of_isMarking hm hD
  obtain ⟨pt, h₂⟩ := exists_gaussReadOff hG hD
  obtain ⟨e, -, he_sgn, he_nxt, -⟩ := h₁.exists_equiv (fun i => L.periodic i) h₂
  refine sum_sign_arc_of_equiv (o := o) (e := e) hpl (fun c => ?_) (fun q => ?_) S a b ha ha' hstep
  · have h3 := he_sgn c
    rw [← h3]
    simp
  · have h3 := he_nxt q
    simp only [otherEnd] at h3
    have h4 := congrArg otherEnd h3
    simp only [otherEnd, Bool.not_not] at h4
    exact h4

end Diagram.PlaneDiagram
