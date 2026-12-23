/-
The bracket of a tangle inside a link diagram, and what it says about the Jones polynomial.
-/
import Canon.Lemmas.LinkPoly.CableKnot
import Canon.Lemmas.LinkPoly.DiagramPart
import Canon.Lemmas.LinkPoly.JonesExactValues
import Canon.Lemmas.Tangle.MatchingPlanar
import Canon.Lemmas.Tangle.ResolveSemantics
import Canon.TemperleyLieb.Compose
import Mathlib.RingTheory.Ideal.Span

/-!
# The bracket of a tangle inside a link diagram

A disc cuts a tangle `T` out of a link diagram `D`.  For each choice of the smoothings inside the
disc, the rest of `D` sees only the pairs of end points that the curves inside join.  So the Jones
state sum of `D` is a linear combination of the coefficients of the bracket of `T`, and if `D` is a
diagram of a knot with Jones polynomial `1`, these coefficients generate the unit ideal.

The bracket is `TangleB.PD.bracket`, with values in `ℤ[q, q⁻¹]`.  For `q = -A ^ 2` the bracket in
the variable `A` is `A ^ n` times it, where `n` is the number of crossings.

## Main definitions and results

* `RefinedNotions.IsSubtangle`: a tangle diagram is the part of a link diagram inside a disc.
* `RefinedNotions.IsSubtangle.span_range_bracket_eq_top`: the coefficients of the bracket of a tangle
  in a diagram with Jones polynomial `1` generate the unit ideal.
* `RefinedNotions.IsSubtangle.isCoprime_bracket`: the same for the two coefficients of a tangle with
  four ends.
* `RefinedNotions.IsSubtangle.jones_ne_one`: to exclude a tangle, a ring homomorphism that kills its
  coefficients is enough.
-/

namespace RefinedNotions

namespace EndMatching

open TemperleyLiebB

/-- Joining ends in the way in which the bracket of a tangle does it. -/
theorem foldl_joinStep {X : Type*} [DecidableEq X] (ps : List (X × X)) {σ M : X → X} {A : Set X}
    (n : ℕ) (hσ : IsPairing σ A) (hps : Joinable A ps) (hM : ∀ z ∉ A, M z = σ z) :
    (ps.foldl joinStep (σ, n)).2 = n + closed M ps ∧
      ∀ z ∉ A ∪ pairPoints ps, (ps.foldl joinStep (σ, n)).1 z = glueAll M ps z := by
  induction ps generalizing σ M A n with
  | nil => exact ⟨rfl, fun z hz => (hM z fun h => hz (Or.inl h)).symm⟩
  | cons p r ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hps
    obtain ⟨e1, e2⟩ := ih (M := glue M p.1 p.2) (if σ p.1 = p.2 then n + 1 else n)
      (isPairing_splice hσ h1 h2 h3) h4 fun z hz => by
        simp only [Set.mem_insert_iff, not_or] at hz
        have := hσ.1
        simp only [glue, splice, hM _ h1, hM _ h2, hM _ hz.2.2]
        grind
    refine ⟨?_, fun z hz => ?_⟩
    · show (r.foldl joinStep (splice σ p.1 p.2, _)).2 = _
      rw [e1, closed, hM _ h1]
      split_ifs <;> omega
    · refine e2 z fun h => hz ?_
      simp only [pairPoints, Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff,
        exists_eq_or_imp] at h ⊢
      grind

open Diagram

/-- The pairs of darts that the two smoothings of a crossing join, beginning with any dart. -/
theorem isPick_smooth (D : PD) (k : D.Crossing → ZMod 4) :
    IsPick fun c b => [((c, k c), D.smooth (fun _ => b) (c, k c)),
      ((c, k c + 2), D.smooth (fun _ => b) (c, k c + 2))] := by
  refine ⟨fun c b p hp => ?_, fun c b => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  · have key : ∀ k : ZMod 4, [k, k + 1, k + 2, k + 2 + 1].Perm [0, 1, 2, 3] ∧
        [k, k - 1, k + 2, k + 2 - 1].Perm [0, 1, 2, 3] := by decide
    have h2 : D.isOver (c, k c + 2) = D.isOver (c, k c) := by
      rw [show k c + 2 = k c + 1 + 1 by ring, D.isOver_rot, D.isOver_rot, Bool.not_not]
    obtain ⟨h, h'⟩ := key (k c)
    simp only [endsOf, List.flatMap_cons, List.flatMap_nil, PD.smooth, h2]
    split_ifs
    · exact h.map (Prod.mk c)
    · exact h'.map (Prod.mk c)

end EndMatching

open Diagram EndMatching LaurentPolynomial LinkPoly StateSweep TemperleyLiebB

/-- The tangle diagram `T` is the part of the link diagram `D` inside a disc: `φ` places the ends of
strands at the crossings of `T` among those of `D`, in their order around each crossing.  An arc of
`T` that ends at an end point is the beginning of an arc of `D`, which leads to a crossing outside
the disc or back into it.  Every strand of `T` has a crossing. -/
structure IsSubtangle {a b : ℕ} (T : TangleB.PD a b) (D : PD)
    (φ : T.Crossing × ZMod 4 → D.Dart) : Prop where
  /-- Different ends have different places. -/
  injective : Function.Injective φ
  /-- The order around a crossing is kept. -/
  rot : ∀ c i, φ (c, i + 1) = D.rot (φ (c, i))
  /-- The strands in front are the same. -/
  isOver : ∀ x, D.isOver (φ x) = T.isOver x
  /-- An arc of the tangle between two crossings is an arc of the diagram. -/
  edge : ∀ x y, T.edge (.inl x) = .inl y → D.edge (φ x) = φ y
  /-- Each end point is joined to a crossing of the tangle. -/
  exists_edge : ∀ p, ∃ x, T.edge (.inr p) = .inl x
  /-- The tangle has no closed curve without crossings. -/
  loops : T.loops = 0

/-- The circles and the matching of a resolution of a tangle diagram, by joining ends. -/
theorem numCircles_eq_closed {a b : ℕ} (T : TangleB.PD a b) (s : T.State) :
    T.numCircles s = T.loops + closed T.edge (T.joins s) ∧
      ∀ p, glueAll T.edge (T.joins s) (.inr p) = .inr (T.partner s p) := by
  have h := foldl_joinStep (T.joins s) T.loops (A := ∅)
    ⟨T.edge_edge, fun w => ⟨fun h => (T.edge_ne w h).elim, fun h => h.elim⟩⟩
    (T.toRaw.joinable_joins s) fun _ _ => rfl
  rw [Set.empty_union, show pairPoints (T.joins s) = _ from T.toRaw.pairPoints_joins s] at h
  exact ⟨h.1, fun p => (h.2 (.inr p) fun ⟨x, hx⟩ => by cases hx).symm.trans
    (T.toRaw.resolve_inr s p)⟩

/-- The pairs of ends at the crossings of a tangle diagram that a resolution joins. -/
def joinsAt {a b : ℕ} (T : TangleB.PD a b) (s : T.State) :
    List ((T.Crossing × ZMod 4) × (T.Crossing × ZMod 4)) :=
  (List.finRange T.numCrossings).flatMap fun c =>
    [((c, 0), T.smooth s (c, 0)), ((c, 2), T.smooth s (c, 2))]

/-- A resolution joins each end at a crossing once. -/
theorem renamed_joinsAt {a b : ℕ} (T : TangleB.PD a b) (s : T.State) :
    renamed .inl (joinsAt T s) = T.joins s ∧ (endsOf (joinsAt T s)).Nodup ∧
      ∀ x, x ∈ endsOf (joinsAt T s) := by
  have hnd : ∀ (ps : List (T.Dart × T.Dart)) {A : Set T.Dart}, Joinable A ps →
      (endsOf ps).Nodup ∧ ∀ x ∈ endsOf ps, x ∉ A := fun ps => by
    induction ps with
    | nil => exact fun _ => ⟨List.nodup_nil, by simp [endsOf]⟩
    | cons p r ih =>
      rintro A ⟨h1, h2, h3, h4⟩
      obtain ⟨h5, h6⟩ := ih h4
      have hends : endsOf (p :: r) = p.1 :: p.2 :: endsOf r := rfl
      simp only [Set.mem_insert_iff, not_or] at h6
      rw [hends]
      refine ⟨?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, not_or]
        exact ⟨⟨h3, fun h => (h6 _ h).1 rfl⟩, fun h => (h6 _ h).2.1 rfl, h5⟩
      · simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨h1, h2, fun x hx => (h6 x hx).2.2⟩
  have hps : renamed .inl (joinsAt T s) = T.joins s := by
    simp [renamed, joinsAt, TangleB.PD.joins, List.map_flatMap]
  have hends : endsOf (T.joins s) = (endsOf (joinsAt T s)).map .inl := by
    simp [← hps, renamed, endsOf, List.flatMap_map, List.map_flatMap]
  refine ⟨hps, ?_, fun x => ?_⟩
  · exact List.Nodup.of_map Sum.inl (hends ▸ (hnd _ (T.toRaw.joinable_joins s)).1)
  · have hx : Sum.inl x ∈ pairPoints (T.joins s) :=
      (T.toRaw.pairPoints_joins s).symm.subset ⟨x, rfl⟩
    obtain ⟨p, hp, h⟩ := hx
    have : Sum.inl x ∈ endsOf (T.joins s) :=
      List.mem_flatMap.2 ⟨p, hp, by rcases h with h | h <;> simp [h]⟩
    rw [hends] at this
    obtain ⟨y, hy, hyx⟩ := List.mem_map.1 this
    exact Sum.inl_injective hyx ▸ hy

namespace IsSubtangle

variable {a b : ℕ} {T : TangleB.PD a b} {D : PD} {φ : T.Crossing × ZMod 4 → D.Dart}

/-- The places of the ends at one crossing. -/
theorem apply_add (h : IsSubtangle T D φ) (c : T.Crossing) (i k : ZMod 4) :
    φ (c, i + k) = ((φ (c, i)).1, (φ (c, i)).2 + k) := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective k
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, ← add_assoc, h.rot, ih, PD.rot, add_assoc]

/-- Ends at different crossings have places at different crossings. -/
theorem fst_eq (h : IsSubtangle T D φ) {x y : T.Crossing × ZMod 4} (hxy : (φ x).1 = (φ y).1) :
    x.1 = y.1 := by
  have h1 := h.apply_add x.1 x.2 ((φ y).2 - (φ x).2)
  rw [add_sub_cancel, hxy] at h1
  have h2 : (x.1, x.2 + ((φ y).2 - (φ x).2)) = y := h.injective h1
  rw [← h2]

/-- The smoothings of the tangle are smoothings of the diagram. -/
theorem smooth (h : IsSubtangle T D φ) (s : T.State) (x : T.Crossing × ZMod 4) :
    D.smooth (fun _ => s x.1) (φ x) = φ (T.smooth s x) := by
  simp only [PD.smooth, TangleB.PD.smooth, h.isOver, sub_eq_add_neg]
  split_ifs <;> exact (h.apply_add _ _ _).symm

/-- An arc between crossings of the tangle stays when an arc through an end point is cut open. -/
theorem cut_arc (h : IsSubtangle T D φ) {p : Fin a ⊕ Fin b} {z : T.Crossing × ZMod 4}
    (hz : T.edge (.inl z) = .inr p) {x y : T.Crossing × ZMod 4} (hxy : T.edge (.inl x) = .inl y) :
    cut D.edge (φ z) (.inl (φ x)) = .inl (φ y) := by
  have h1 := h.edge x y hxy
  have h2 : φ x ≠ φ z := fun h2 => by
    rw [h.injective h2, hz] at hxy
    cases hxy
  have h3 : φ x ≠ D.edge (φ z) := fun h3 => by
    have h4 : φ y = φ z := by rw [← h1, h3, D.edge_edge]
    rw [← h.injective h4, ← hxy, T.edge_edge] at hz
    cases hz
  simp only [cut, if_neg h2, if_neg h3, h1]

/-- The Jones state sum of a diagram lies in the ideal that the coefficients of the bracket of a
tangle in it generate. -/
theorem jonesAt_mem_span (h : IsSubtangle T D φ) (p : Fin a ⊕ Fin b) {x : ℤ[T;T⁻¹]ˣ}
    (hx : (x : ℤ[T;T⁻¹]) = -LaurentPolynomial.T (-1))
    (hx' : ((x⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = -LaurentPolynomial.T 1) (o : D.Orientation)
    (hl : D.loops = 0) : jonesAt x D o ∈ Ideal.span (Set.range T.bracket) := by
  classical
  choose g hg using h.exists_edge
  set N := cut D.edge (φ (g p))
  -- the crossings of the diagram: those of the tangle first
  let e : T.Crossing → D.Crossing := fun c => (φ (c, 0)).1
  have he : Function.Injective e := fun c c' hc => h.fst_eq hc
  let ds := (List.finRange D.numCrossings).filter fun c => decide (c ∉ Set.range e)
  have hall : ∀ c, c ∈ (List.finRange T.numCrossings).map e ++ ds := fun c => by
    by_cases hc : c ∈ Set.range e
    · obtain ⟨c, rfl⟩ := hc
      simp
    · exact List.mem_append_right _ (List.mem_filter.2 ⟨List.mem_finRange c, decide_eq_true hc⟩)
  have hnd : ((List.finRange T.numCrossings).map e ++ ds).Nodup := by
    refine ((List.nodup_finRange _).map he).append ((List.nodup_finRange _).filter _) ?_
    intro c hc hc'
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hc
    exact of_decide_eq_true (List.mem_filter.1 hc').2 ⟨c, rfl⟩
  let k := Function.extend e (fun c => (φ (c, 0)).2) 0
  have hk : ∀ c, k (e c) = (φ (c, 0)).2 := he.extend_apply _ 0
  have hpick := isPick_smooth D k
  set pick := fun (c : D.Crossing) b => [((c, k c), D.smooth (fun _ => b) (c, k c)),
    ((c, k c + 2), D.smooth (fun _ => b) (c, k c + 2))] with hpk
  let pairs : D.Crossing → Bool → List ((D.Dart ⊕ Bool) × (D.Dart ⊕ Bool)) := fun c b =>
    renamed .inl (pick c b)
  let δ : ℤ[T;T⁻¹] := -(x : ℤ[T;T⁻¹]) - ((x⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])
  let w : Bool → ℤ[T;T⁻¹] := fun b => if b then (x : ℤ[T;T⁻¹]) else 1
  let rest := ds.map fun c => ((w false, pairs c false), (w true, pairs c true))
  obtain ⟨F, hF⟩ := exists_part δ T.edge_edge T.edge_ne hg (cut_cut (φ (g p))) (cut_ne _)
    (Sum.inl_injective.comp h.injective) (fun _ _ => h.cut_arc (by rw [← hg, T.edge_edge]))
    (cs := rest) fun c hc y hy z hyz => by
      obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hc
      have key : ∀ b, y ∈ endsOf (pairs c b) → (φ z).1 = c := fun b hy => by
        have : endsOf (pairs c b) = (endsOf (pick c b)).map .inl := by
          simp [pairs, renamed, endsOf, List.flatMap_map, List.map_flatMap]
        rw [this, ← hyz] at hy
        obtain ⟨d, hd, hdz⟩ := List.mem_map.1 hy
        rw [← Sum.inl_injective hdz]
        exact hpick.mem_endsOf.1 hd
      refine of_decide_eq_true (List.mem_filter.1 hc').2 ⟨z.1, ?_⟩
      rw [← hy.elim (key _) (key _)]
      exact (congrArg Prod.fst (h.apply_add z.1 0 z.2)).symm.trans (by rw [zero_add])
  have hpairs : ∀ s : T.State, ((List.finRange T.numCrossings).flatMap fun c =>
      pairs (e c) (s c)) = renamed (.inl ∘ φ) (joinsAt T s) := fun s => by
    simp only [renamed, joinsAt, List.map_flatMap]
    refine congrArg (List.flatMap · _) (funext fun c => ?_)
    have h2 := h.apply_add c 0 2
    rw [zero_add] at h2
    simp only [pairs, pick, renamed, hk, e, ← h2, h.smooth s (c, 0), h.smooth s (c, 2),
      List.map_cons, List.map_nil, Function.comp_apply]
  have hsum : total δ N (((List.finRange T.numCrossings).map e ++ ds).map fun c =>
      ((w false, pairs c false), (w true, pairs c true))) =
      Finsupp.linearCombination ℤ[T;T⁻¹] (fun d => F d.1) T.bracket := by
    have hbracket : T.bracket = ∑ s : T.State, Finsupp.single (T.pairing s (T.partner_isDiagram s))
        ((-LaurentPolynomial.T (-1)) ^ (Finset.univ.filter fun c => s c = true).card *
          (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ T.numCircles s) :=
      Finset.sum_congr rfl fun s _ => dif_pos (T.partner_isDiagram s)
    rw [List.map_append, List.map_map, total_append, hbracket, map_sum]
    refine (totalWith_eq_sum δ _ (fun _ => w) (fun c => pairs (e c)) (List.nodup_finRange _)
      N).trans ?_
    rw [List.toFinset_finRange, Finset.powerset_univ]
    refine Fintype.sum_equiv
      { toFun := fun S c => decide (c ∈ S)
        invFun := fun s => Finset.univ.filter fun c => s c = true
        left_inv := fun S => by ext; simp
        right_inv := fun s => by funext c; simp } _ _ fun S => ?_
    obtain ⟨h1, h2, h3⟩ := renamed_joinsAt T fun c => decide (c ∈ S)
    obtain ⟨h4, h5⟩ := numCircles_eq_closed T fun c => decide (c ∈ S)
    rw [← h1] at h4 h5
    simp only [Equiv.coe_fn_mk]
    rw [hpairs fun c => decide (c ∈ S), mul_assoc, hF _ _ h2 h3 h5, h4, h.loops, zero_add,
      Finsupp.linearCombination_single, smul_eq_mul, ← mul_assoc]
    have hδ : δ = LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) := by
      simp only [δ, hx, hx']
      ring
    rw [hδ]
    simp [w, hx, TangleB.PD.pairing]
  have hjones := (jonesAt_eq_total x o hl hpick (φ (g p)) hall hnd).trans
    (total_mul_left δ (fun c => -(if decide (D.sign o c = 1) then (x : ℤ[T;T⁻¹]) else
      ((x⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2)) (fun _ => w) pairs _ N)
  rw [hjones, hsum, Finsupp.linearCombination_apply]
  exact Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun d _ =>
    Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨d, rfl⟩))

/-- **The bracket of a tangle in a diagram with trivial Jones polynomial.** If the Jones polynomial
of a knot diagram is `1`, the coefficients of the bracket of each tangle in it generate the unit
ideal. -/
theorem span_range_bracket_eq_top (h : IsSubtangle T D φ) (p : Fin a ⊕ Fin b)
    (h1 : D.numComponentsB = 1) {o : D.Orientation} (hV : jones D o = 1) :
    Ideal.span (Set.range T.bracket) = ⊤ := by
  obtain ⟨x, -⟩ := h.exists_edge p
  have := h.jonesAt_mem_span p (x := ⟨-LaurentPolynomial.T (-1), -LaurentPolynomial.T 1,
    by rw [neg_mul_neg, ← T_add, neg_add_cancel, T_zero],
    by rw [neg_mul_neg, ← T_add, add_neg_cancel, T_zero]⟩) rfl rfl o
    (D.loops_eq_zero_of_numComponents_eq_one h1 (Fin.pos (φ x).1))
  rw [← eval₂_jones_eq_jonesAt, hV] at this
  exact (Ideal.eq_top_iff_one _).2 (by simpa using this)

/-- **A tangle with four ends** in a knot diagram with Jones polynomial `1`: the two coefficients of
its bracket generate the unit ideal. -/
theorem isCoprime_bracket {T : TangleB.PD 2 2} {φ : T.Crossing × ZMod 4 → D.Dart}
    (h : IsSubtangle T D φ) (h1 : D.numComponentsB = 1) {o : D.Orientation} (hV : jones D o = 1) :
    IsCoprime (T.bracket (.id 2)) (T.bracket (.cupCap 0 Nat.one_lt_two)) := by
  have key : ∀ d : TemperleyLiebB.Diagram 2 2, d = .id 2 ∨ d = .cupCap 0 Nat.one_lt_two := by decide
  have h2 := h.span_range_bracket_eq_top (.inl 0) h1 hV
  have h3 : Set.range T.bracket ⊆
      {T.bracket (.id 2), T.bracket (.cupCap 0 Nat.one_lt_two)} := by
    rintro _ ⟨d, rfl⟩
    rcases key d with rfl | rfl <;> simp
  have h4 := Ideal.span_mono h3 (h2 ▸ Submodule.mem_top : (1 : ℤ[T;T⁻¹]) ∈ _)
  exact Ideal.mem_span_pair.1 h4

/-- To show that a tangle is not in a knot diagram with Jones polynomial `1`, it is enough to give a
map to a nontrivial ring, such as a finite field, that sends all coefficients of its bracket to
`0`. -/
theorem jones_ne_one {K : Type*} [CommRing K] [Nontrivial K] (h : IsSubtangle T D φ)
    (p : Fin a ⊕ Fin b) (h1 : D.numComponentsB = 1) (o : D.Orientation) (f : ℤ[T;T⁻¹] →+* K)
    (hf : ∀ d, f (T.bracket d) = 0) : jones D o ≠ 1 := fun hV => by
  have h2 := h.span_range_bracket_eq_top p h1 hV
  have h3 : Ideal.span (Set.range T.bracket) ≤ RingHom.ker f := Ideal.span_le.2 (by
    rintro _ ⟨d, rfl⟩
    exact hf d)
  exact RingHom.ker_ne_top f (top_le_iff.1 (h2 ▸ h3))

end IsSubtangle

end RefinedNotions
