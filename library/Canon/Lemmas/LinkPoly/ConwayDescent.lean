/-
The state sum of the Conway polynomial is the value of the descent: the Conway polynomial of a
planar code satisfies Conway's relations.
-/
import Canon.LinkPoly.SymmetrizedAlexander
import Canon.Lemmas.LinkPoly.AscendingSkein
import Canon.Lemmas.LinkPoly.ConwayAnchor
import Canon.Lemmas.LinkPoly.DescentConway
import Canon.Lemmas.LinkPoly.HomflyExistence
import Canon.Lemmas.LinkPoly.HomflyUnique
import Canon.Lemmas.LinkPoly.SkeinModels
import Canon.Lemmas.Diagram.ReducibleFace
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Diagram.MoveComponents

/-!
# The state sum `LinkPoly.conway` is Conway's polynomial

The polynomial `LinkPoly.conway` of an oriented diagram is defined by a state sum over the sets of
crossings whose smoothing is a single closed curve, ascending from a starting arc.  This file
proves that on planar codes it is the polynomial that Conway's relations characterise: it is
the value of the descent `LinkPoly.Descent.homflyValue` at `a = 1`, `δ = 0`, which is invariant
under Reidemeister moves, is `1` on the round circle and satisfies `∇(L₊) - ∇(L₋) = z ∇(L₀)`.

The proof compares two computations.  The value of the descent is computed from a marking of the
diagram by changing the bad crossings one after the other.  The state sum from an arc `b` obeys
the same rule at every crossing (`LinkPoly.conway.stateSum_skein`), and for a diagram without bad
crossings, from the first arc of the last component, only the empty state is ascending
(`LinkPoly.conway.stateSum_of_badSet_eq_empty`).  As every arc is the first arc of the last
component for a suitable marking, the state sum does not depend on the arc.

## Main results

* `LinkPoly.conway.stateSum_eq_homflyValue`: the state sum from any arc is the value of the
  descent.
* `LinkPoly.eval₂_conway_eq_homflyValue`, `LinkPoly.eval₂_conway_eq`: the value of the Conway
  polynomial at `z` is the value of the descent, and the value of every function with the
  relations of the HOMFLY-PT polynomial for the parameters `1` and `z`, `z` regular.
* `LinkPoly.isHomflyPT_conway`, `LinkPoly.isHomflyPT_symmetrizedAlexander`: the Conway polynomial
  and the symmetrised Alexander polynomial satisfy Conway's relations.
-/

namespace LinkPoly

namespace conway

open Diagram Descent

variable {R : Type*} [CommRing R]

/-! ### Planar codes with one crossing -/

/-- In a planar code with one crossing every arc joins two darts that the smoothing respecting
the orientation joins as well. -/
theorem edge_eq_smooth_of_numCrossings_eq_one {D : PD} (o : D.Orientation) (hD : D.IsPlanar)
    (hn : D.numCrossings = 1) (c : D.Crossing) (z : D.Dart) :
    D.edge z = D.smooth (fun _ => D.orientedState o c) z := by
  have hc : ∀ d : D.Dart, d.1 = c := fun d => Fin.ext (by have := d.1.2; have := c.2; omega)
  obtain ⟨d, hd⟩ := hD.exists_curl_of_faceNext_fst_eq (c, 0) ((hc _).trans (hc _).symm)
  -- the other dart with the direction of `z`
  obtain ⟨z', hz', hzz', hout⟩ : ∃ z' : D.Dart, z'.1 = z.1 ∧ z ≠ z' ∧ o.out z' = o.out z := by
    have h1 : o.out (D.opp (D.rot z)) = !o.out (D.rot z) := o.out_opp _
    have hne : ∀ i : ZMod 4, i ≠ i + 1 ∧ i ≠ i + 1 + 2 := by decide
    by_cases h : o.out (D.rot z) = o.out z
    · exact ⟨D.rot z, rfl, fun h' => (hne z.2).1 (congrArg Prod.snd h'), h⟩
    · refine ⟨D.opp (D.rot z), rfl, fun h' => (hne z.2).2 (congrArg Prod.snd h'), ?_⟩
      rw [h1]
      cases h2 : o.out (D.rot z) <;> cases h3 : o.out z <;> simp [h2, h3] at h ⊢
  rw [smooth_orientedState_eq_opp o c (hc z) (hc z') hzz' hout]
  -- the arc at `z` ends at a dart with the other direction
  have h2 : o.out (D.edge z) = o.out (D.opp z) := by rw [o.out_edge, o.out_opp]
  rcases eq_or_eq_of_out_eq o (z := D.opp z) (z' := D.opp z') (w := D.edge z) hz'
    ((hc _).trans (hc _).symm) (fun h => hzz' (by rw [← D.opp_opp z, h, D.opp_opp]))
    (by rw [o.out_opp, o.out_opp, hout]) h2 with h | h
  · -- an arc between opposite darts leaves no curl
    exfalso
    have h' : D.edge (D.opp z) = z := by rw [← h, D.edge_edge]
    obtain ⟨c₁, i⟩ := z
    obtain ⟨c₂, j⟩ := d
    obtain rfl : c₁ = c := hc (c₁, i)
    obtain rfl : c₂ = c₁ := hc (c₂, j)
    have hk : ∀ i k : ZMod 4, k = i ∨ k = i + 1 ∨ k = i + 2 ∨ k = i + 3 := by decide
    have hne : ∀ i : ZMod 4, i + 1 ≠ i + 2 ∧ i + 2 + 1 ≠ i ∧ i + 1 ≠ i ∧ i + 3 ≠ i + 2 ∧
        i + 3 + 1 = i := by decide
    rcases hk i j with rfl | rfl | rfl | rfl
    · exact (hne j).1 (congrArg Prod.snd (hd.symm.trans h))
    · have e1 : D.edge (c₂, i + 2) = (c₂, i + 1) := by
        have h11 : ∀ i : ZMod 4, i + 1 + 1 = i + 2 := by decide
        have := congrArg D.edge hd
        rw [D.edge_edge, show D.rot (c₂, i + 1) = (c₂, i + 2) from
          congrArg (Prod.mk c₂) (h11 i)] at this
        exact this.symm
      exact (hne i).2.2.1 (congrArg Prod.snd (e1.symm.trans h'))
    · exact (hne i).2.1 (congrArg Prod.snd (hd.symm.trans h'))
    · have e1 : D.edge (c₂, i + 3) = (c₂, i) := by
        rw [hd]
        exact congrArg (Prod.mk c₂) (hne i).2.2.2.2
      have e2 : D.edge (c₂, i) = (c₂, i + 3) := by rw [← e1, D.edge_edge]
      exact (hne i).2.2.2.1 (congrArg Prod.snd (e2.symm.trans h))
  · exact h

/-- The smoothing that respects the orientation turns a planar code with one crossing into two
circles. -/
theorem resolveLoops_of_numCrossings_eq_one {D : PD} (o : D.Orientation) (hD : D.IsPlanar)
    (hn : D.numCrossings = 1) (c : D.Crossing) : D.resolveLoops c (D.orientedState o c) = 2 := by
  unfold PD.resolveLoops
  rw [if_pos (edge_eq_smooth_of_numCrossings_eq_one o hD hn c _),
    if_pos (edge_eq_smooth_of_numCrossings_eq_one o hD hn c _),
    if_neg fun h => h.2.2 (edge_eq_smooth_of_numCrossings_eq_one o hD hn c _)]

/-! ### The polynomial is the state sum from the starting arc -/

/-- The walk of the Conway polynomial starts at a dart at which an arc leaves a crossing. -/
theorem out_start (D : PD) (o : D.Orientation) (h : 0 < D.numCrossings) :
    o.out (start D o h) = true := by
  unfold start
  by_cases h0 : o.out (⟨0, h⟩, 0) = true
  · rw [if_pos h0]; exact h0
  · rw [if_neg h0]
    have := o.out_opp (⟨0, h⟩, 0)
    rw [Bool.not_eq_true] at h0
    rw [h0] at this
    exact this

/-- The value at `z` of the Conway polynomial of an oriented diagram with a crossing and without
circles without crossings is the state sum from the starting arc. -/
theorem eval₂_conway (z : R) (D : PD) (o : D.Orientation) (h : 0 < D.numCrossings)
    (hl : D.loops = 0) :
    Polynomial.eval₂ (Int.castRingHom R) z (conway D o) = stateSum z ⟨D, o⟩ (start D o h) := by
  classical
  unfold conway stateSum
  rw [Polynomial.eval₂_finsetSum]
  have hc : ∀ S : Finset D.Crossing, Contributes D o S ↔ IsAscending D o S (start D o h) :=
    fun S => by
      unfold Contributes
      rw [dif_pos h]
      exact ⟨fun hS => hS.2, fun hS => ⟨hl, hS⟩⟩
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset D.Crossing)),
      S.card ∈ Finset.Iic D.numCrossings := fun S _ => by
    rw [Finset.mem_Iic]
    exact (Finset.card_le_univ S).trans (by simp [PD.Crossing])
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval₂_monomial]
  unfold coeff
  rw [eq_intCast, Int.cast_sum, Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_filter]
  refine Finset.sum_subset_zero_on_sdiff (fun S _ => Finset.mem_univ S) ?_ ?_
  · intro S hS
    rw [Finset.mem_sdiff, Finset.mem_powersetCard_univ] at hS
    rw [if_neg hS.2]
  · intro S hS
    rw [Finset.mem_powersetCard_univ] at hS
    rw [if_pos hS]
    by_cases hS' : IsAscending D o S (start D o h)
    · rw [if_pos ((hc S).mpr hS'), if_pos hS', hS]
    · rw [if_neg (fun h' => hS' ((hc S).mp h')), if_neg hS']

/-- The Conway polynomial of a diagram with a crossing and a circle without crossings is zero. -/
theorem conway_of_loops_pos (D : PD) (o : D.Orientation) (h : 0 < D.numCrossings)
    (hl : 0 < D.loops) : conway D o = 0 := by
  unfold conway
  refine Finset.sum_eq_zero fun k _ => ?_
  have : coeff D o k = 0 := by
    unfold coeff
    refine Finset.sum_eq_zero fun S hS => ?_
    rw [Finset.mem_filter] at hS
    have h1 := hS.2
    unfold Contributes at h1
    rw [dif_pos h] at h1
    omega
  rw [this, Polynomial.monomial_zero_right]

/-- The Conway polynomial of a diagram without crossings is `1` for a single circle and for the
empty diagram, and `0` otherwise. -/
theorem conway_of_numCrossings_eq_zero (D : PD) (o : D.Orientation) (h : D.numCrossings = 0) :
    conway D o = if D.loops ≤ 1 then 1 else 0 := by
  unfold conway
  rw [h]
  have h1 : Finset.Iic 0 = ({0} : Finset ℕ) := rfl
  rw [h1, Finset.sum_singleton]
  have h2 : coeff D o 0 = if D.loops ≤ 1 then 1 else 0 := by
    unfold coeff
    have hc : Contributes D o ∅ ↔ D.loops ≤ 1 := by
      unfold Contributes
      rw [dif_neg (by omega)]
    rw [Finset.powersetCard_zero, Finset.sum_filter, Finset.sum_singleton, Finset.prod_empty]
    by_cases hl : D.loops ≤ 1
    · rw [if_pos (hc.mpr hl), if_pos hl]
    · rw [if_neg (fun h' => hl (hc.mp h')), if_neg hl]
  rw [h2]
  split_ifs
  · rfl
  · exact Polynomial.monomial_zero_right 0

/-! ### The state sum is the value of the descent -/

/-- The state sum from the first arc of the last component of a marked planar code is the value
of the descent: induction on the number of bad crossings, for the codes with `n` crossings, given
the statement for all arcs of the codes with fewer crossings. -/
theorem stateSum_eq_homflyValue_aux (z : R) (n : ℕ)
    (ih : ∀ Y : Σ D : PD, D.Orientation, Y.1.IsPlanar → 0 < Y.1.numCrossings →
      Y.1.numCrossings < n → Y.1.loops = 0 → ∀ b : Y.1.Dart, Y.2.out b = true →
      stateSum z Y b = homflyValue 1 z 0 Y) :
    ∀ (k : ℕ) (X : Σ D : PD, D.Orientation) (t : X.1.Dart → ℕ) (b : X.1.Dart),
      (badSet X t).card = k → X.1.IsPlanar → X.1.numCrossings = n → 0 < n → X.1.loops = 0 →
      IsMarking X t → X.2.out b = true →
      (∀ j, (nextPass X.1).SameCycle (X.1.edge b) j → t (X.1.edge b) ≤ t j) →
      (∀ j, ¬ (nextPass X.1).SameCycle (X.1.edge b) j → t j < t (X.1.edge b)) →
      stateSum z X b = homflyValue 1 z 0 X := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
    intro X t b hk hX hn hn0 hl ht hb hfirst hlast
    by_cases h : (badSet X t).Nonempty
    · obtain ⟨c, hc⟩ := h
      have hcb := mem_badSet.mp hc
      have hsw : stateSum z (switched X c) b = homflyValue 1 z 0 (switched X c) :=
        ihk _ (hk ▸ card_badSet_switched hcb) (switched X c) t b rfl (isPlanar_switched hX c)
          hn hn0 hl (isMarking_switched ht c) hb hfirst hlast
      rw [homflyValue_skein z X hX c, ← hsw]
      have hns := numCrossings_smoothed_add_one X c
      have hls : (smoothed X c).1.loops = X.1.loops + X.1.resolveLoops _ _ := rfl
      by_cases h1 : X.1.numCrossings = 1
      · rw [← stateSum_switched_of_numCrossings_eq_one z X hX c b hb h1]
        have h0 : (smoothed X c).1.numCrossings = 0 := by omega
        have h2 := resolveLoops_of_numCrossings_eq_one X.2 hX h1 c
        rw [homflyValue_of_numCrossings_eq_zero 1 z 0 _ h0,
          PD.numComponents_of_numCrossings_eq_zero _ h0, hls, h2, hl]
        simp
      · obtain ⟨b₀, hb₀, e⟩ := stateSum_skein z X hX c b hb hl (by omega)
        rw [e]
        by_cases h2 : (smoothed X c).1.loops = 0
        · rw [if_pos h2, ih (smoothed X c) (IsPlanar.smoothed hX c) (by omega) (by omega) h2 b₀ hb₀]
        · rw [if_neg h2, homflyValue_of_loops_pos z (smoothed X c) (IsPlanar.smoothed hX c)
            (by omega) (by omega)]
    · rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [stateSum_of_badSet_eq_empty z X t ht h b hb hfirst (fun j _ hj => hlast j hj) hl,
        homflyValue_of_badSet_eq_empty z X hX (by omega) t ht h]

/-- The state sum from any arc of a planar code with `n` crossings is the value of the descent:
induction on `n`. -/
theorem stateSum_eq_homflyValue_of_numCrossings_eq (z : R) :
    ∀ (n : ℕ) (X : Σ D : PD, D.Orientation), X.1.IsPlanar → X.1.numCrossings = n → 0 < n →
      X.1.loops = 0 → ∀ b : X.1.Dart, X.2.out b = true →
      stateSum z X b = homflyValue 1 z 0 X := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X hX hn hn0 hl b hb
    obtain ⟨t, ht, hfirst, hlast⟩ := exists_isMarking_of_point X (X.1.edge b)
    exact stateSum_eq_homflyValue_aux z n
      (fun Y hY hY0 hYn hYl b' hb' => ih Y.1.numCrossings hYn Y hY rfl hY0 hYl b' hb')
      _ X t b rfl hX hn hn0 hl ht hb hfirst hlast

/-- **The state sum is the value of the descent**: for a planar code without circles without
crossings, the sum over the states that are ascending from an arc is, whatever the arc, the
value of the descent at `a = 1`, `δ = 0`. -/
theorem stateSum_eq_homflyValue (z : R) (X : Σ D : PD, D.Orientation) (hX : X.1.IsPlanar)
    (hl : X.1.loops = 0) (b : X.1.Dart) (hb : X.2.out b = true) :
    stateSum z X b = homflyValue 1 z 0 X :=
  stateSum_eq_homflyValue_of_numCrossings_eq z _ X hX rfl (Nat.pos_of_ne_zero fun h => by
    have := b.1.isLt
    omega) hl b hb

/-- **The state sum does not depend on the arc**: for a planar code without circles without
crossings, the sums over the states that are ascending from two arcs are equal. -/
theorem stateSum_eq_stateSum (z : R) (X : Σ D : PD, D.Orientation) (hX : X.1.IsPlanar)
    (hl : X.1.loops = 0) (b b' : X.1.Dart) (hb : X.2.out b = true) (hb' : X.2.out b' = true) :
    stateSum z X b = stateSum z X b' :=
  (stateSum_eq_homflyValue z X hX hl b hb).trans (stateSum_eq_homflyValue z X hX hl b' hb').symm

end conway

open Diagram Descent

/-- **The state sum `LinkPoly.conway` is Conway's polynomial.**  The value at `z` of the Conway
polynomial of a planar code other than the empty one is the value of the descent at `a = 1`,
`δ = 0`, which satisfies the relations of the HOMFLY-PT polynomial with the parameters `1` and
`z`: it is an invariant of oriented link diagrams, it is `1` on the round circle, and
`∇(L₊) - ∇(L₋) = z ∇(L₀)`. -/
theorem eval₂_conway_eq_homflyValue {R : Type*} [CommRing R] (z : R) (D : PD) (o : D.Orientation)
    (hD : D.IsPlanar) (hne : 0 < D.numCrossings + D.loops) :
    Polynomial.eval₂ (Int.castRingHom R) z (conway D o) = homflyValue 1 z 0 ⟨D, o⟩ := by
  by_cases h0 : D.numCrossings = 0
  · rw [conway.conway_of_numCrossings_eq_zero D o h0,
      homflyValue_of_numCrossings_eq_zero 1 z 0 ⟨D, o⟩ h0,
      PD.numComponents_of_numCrossings_eq_zero D h0]
    by_cases h1 : D.loops = 1
    · rw [if_pos h1.le, h1]; simp
    · rw [if_neg (by omega), zero_pow (by omega)]; simp
  · have hn : 0 < D.numCrossings := by omega
    by_cases hl : D.loops = 0
    · rw [conway.eval₂_conway z D o hn hl]
      exact conway.stateSum_eq_homflyValue z ⟨D, o⟩ hD hl _ (conway.out_start D o hn)
    · rw [conway.conway_of_loops_pos D o hn (by omega),
        conway.homflyValue_of_loops_pos z ⟨D, o⟩ hD hn (Nat.pos_of_ne_zero hl)]
      simp

/-- The value at `z` of the Conway polynomial of a planar code other than the empty one is the
value of every function with the relations of the HOMFLY-PT polynomial for the parameters `1`
and `z`, when `z` is regular. -/
theorem eval₂_conway_eq {R : Type*} [CommRing R] {z : R} (hz : IsLeftRegular z)
    {P : (Σ D : PD, D.Orientation) → R} (hP : IsHomflyPT 1 z P) (D : PD) (o : D.Orientation)
    (hD : D.IsPlanar) (hne : 0 < D.numCrossings + D.loops) :
    Polynomial.eval₂ (Int.castRingHom R) z (conway D o) = P ⟨D, o⟩ := by
  rw [eval₂_conway_eq_homflyValue z D o hD hne]
  exact (isHomflyPT_homflyValue 1 z 0 (by simp)).eq_of_isPlanar hz hP D o hD hne

/-- The Conway polynomial of a planar code other than the empty one is the value of the descent
over the polynomials at `a = 1`, `z = X`, `δ = 0`. -/
theorem conway_eq_homflyValue (D : PD) (o : D.Orientation) (hD : D.IsPlanar)
    (hne : 0 < D.numCrossings + D.loops) :
    conway D o = homflyValue (1 : (Polynomial ℤ)ˣ) Polynomial.X 0 ⟨D, o⟩ := by
  rw [← eval₂_conway_eq_homflyValue Polynomial.X D o hD hne]
  have h : Int.castRingHom (Polynomial ℤ) = Polynomial.C := RingHom.ext_int _ _
  rw [h, Polynomial.eval₂_C_X]

/-- **The Conway polynomial satisfies Conway's relations**: the state sum `LinkPoly.conway` takes
the same value on planar codes that differ by a relabelling or a Reidemeister move, it is `1` on
the round circle, and `∇(L₊) - ∇(L₋) = z ∇(L₀)` for every skein triple of planar codes. -/
theorem isHomflyPT_conway :
    IsHomflyPT (1 : (Polynomial ℤ)ˣ) Polynomial.X (fun X => conway X.1 X.2) where
  invariant X Y _ _ h := by
    have hX := X.1.isPlanar
    have hY := Y.1.isPlanar
    have hV := isHomflyPT_homflyValue (1 : (Polynomial ℤ)ˣ) Polynomial.X 0 (by simp)
    have hc : X.1.numComponentsB = Y.1.numComponentsB := by
      rcases h with h | ⟨τ, ⟨h, -⟩ | ⟨h, -⟩⟩
      · exact h.iso.numComponents_eq
      · exact h.numComponents_eq
      · exact h.numComponents_eq.symm
    have hX0 := X.1.numComponents_eq_zero_iff
    have hY0 := Y.1.numComponents_eq_zero_iff
    by_cases h0 : X.1.numComponentsB = 0
    · have hX1 := hX0.mp h0
      have hY1 := hY0.mp (hc ▸ h0)
      show conway X.1 X.2 = conway Y.1 Y.2
      rw [conway.conway_of_numCrossings_eq_zero _ _ hX1.1,
        conway.conway_of_numCrossings_eq_zero _ _ hY1.1, hX1.2, hY1.2]
    · have hX1 : 0 < X.1.numCrossings + X.1.loops := by
        by_contra hcon
        exact h0 (hX0.mpr ⟨by omega, by omega⟩)
      have hY1 : 0 < Y.1.numCrossings + Y.1.loops := by
        by_contra hcon
        exact h0 (hc ▸ hY0.mpr ⟨by omega, by omega⟩)
      show conway X.1 X.2 = conway Y.1 Y.2
      rw [conway_eq_homflyValue X.1 X.2 hX hX1, conway_eq_homflyValue Y.1 Y.2 hY hY1]
      exact hV.invariant X Y Fact.out Fact.out h
  unknot X h0 hl := by
    show conway X.1 X.2 = 1
    rw [conway.conway_of_numCrossings_eq_zero _ _ h0, if_pos hl.le]
  skein := by
    intro Dp Dm D0 _ hT
    have hP := Dp.1.isPlanar
    have hV := (isHomflyPT_homflyValue (1 : (Polynomial ℤ)ˣ) Polynomial.X 0
      (by simp)).skein Dp Dm D0 Fact.out hT
    obtain ⟨c, -, hM, o', -, hZ⟩ := hT
    have hp : 0 < Dp.1.numCrossings + Dp.1.loops := by have := c.2; omega
    have e1 := conway_eq_homflyValue Dp.1 Dp.2 hP hp
    have e2 : conway Dm.1 Dm.2 = homflyValue (1 : (Polynomial ℤ)ˣ) Polynomial.X 0 Dm := by
      subst hM
      exact conway_eq_homflyValue _ _ ((Dp.1.crossingChange_isPlanar_iff c).mpr hP) hp
    have e3 : conway D0.1 D0.2 = homflyValue (1 : (Polynomial ℤ)ˣ) Polynomial.X 0 D0 := by
      subst hZ
      refine conway_eq_homflyValue _ _ (hP.resolve c _) ?_
      show 0 < Dp.1.numCrossings - 1 + (Dp.1.loops + Dp.1.resolveLoops c _)
      by_cases h1 : Dp.1.numCrossings = 1
      · have := Dp.1.resolveLoops_pos_of_numCrossings_eq_one h1 c (Dp.1.orientedState Dp.2 c)
        omega
      · have := c.2
        omega
    show ((1 : (Polynomial ℤ)ˣ) : Polynomial ℤ) * conway Dp.1 Dp.2 -
      (((1 : (Polynomial ℤ)ˣ)⁻¹ : (Polynomial ℤ)ˣ) : Polynomial ℤ) * conway Dm.1 Dm.2 =
      Polynomial.X * conway D0.1 D0.2
    rw [e1, e2, e3]
    exact hV

open LaurentPolynomial in
/-- **The symmetrised Alexander polynomial satisfies Conway's relations** in the variable
`T = t ^ (1 / 2)`: it is an invariant of oriented link diagrams, it is `1` on the round circle,
and `Δ(L₊) - Δ(L₋) = (t ^ (1 / 2) - t ^ (-1 / 2)) Δ(L₀)`. -/
theorem isHomflyPT_symmetrizedAlexander :
    IsHomflyPT (1 : (ℤ[T;T⁻¹])ˣ) (T 1 - T (-1)) (fun X => symmetrizedAlexander X.1 X.2) := by
  have h := isHomflyPT_conway.map
    (Polynomial.aeval (R := ℤ) (T 1 - T (-1) : ℤ[T;T⁻¹])).toRingHom
  rw [map_one] at h
  have hX : (Polynomial.aeval (R := ℤ) (T 1 - T (-1) : ℤ[T;T⁻¹])).toRingHom
      Polynomial.X = T 1 - T (-1) := Polynomial.aeval_X _
  rw [hX] at h
  exact h

open LaurentPolynomial in
/-- The value of the symmetrised Alexander polynomial at `T = u` is the value of the Conway
polynomial at `z = u - u⁻¹`. -/
theorem eval₂_symmetrizedAlexander {K : Type*} [CommRing K] (u : Kˣ) (D : PD)
    (o : D.Orientation) :
    eval₂ (Int.castRingHom K) u (symmetrizedAlexander D o) =
      Polynomial.eval₂ (Int.castRingHom K) ((u : K) - ((u⁻¹ : Kˣ) : K)) (conway D o) := by
  unfold symmetrizedAlexander
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
  have h1 : (eval₂ (Int.castRingHom K) u).comp (algebraMap ℤ ℤ[T;T⁻¹]) = Int.castRingHom K :=
    RingHom.ext_int _ _
  rw [h1, map_sub, eval₂_T, eval₂_T, zpow_one, zpow_neg_one]

end LinkPoly
