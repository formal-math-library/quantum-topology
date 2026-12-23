/-
A twist just inside the circle moved just outside it.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.ArcPush
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Flip
import Canon.Lemmas.LinkPoly.Mutation.Parallel.TwistGlue

/-!
# A twist acts on outsides

The circle lies over everything, so a crossing put just inside it between two neighbouring
strands of one direction can be pushed to the other side of the circle.  Hence a twist of the
inside has the same value as a fixed change of the outside, whatever the inside is.

## Main definitions

* `LinkPoly.Mutation.MarkedCode.twistOutside`: a twist just outside the circle.

## Main statements

* `LinkPoly.Mutation.MarkedCode.value_twist_eq_value_twistOutside`: the twist moved outside.
* `LinkPoly.Mutation.MarkedCode.exists_value_twist_eq`: a twist acts on outsides.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent

namespace MarkedCode

variable {N : ℕ} [NeZero N] {T U : MarkedCode N} {p : ZMod N}

/-- The marks of the reflected code can be twisted. -/
theorem CanTwist.flip (hU : U.CanTwist p) : U.flip.CanTwist p :=
  ⟨hU.ne, by rw [dir_flip, dir_flip, hU.dir_eq]⟩

variable (U p) in
/-- **A twist just outside the circle** between the strands at `p` and `p + 1`: the reflection of
a twist of the reflected code, so with the sign of the twist by `ov`. -/
abbrev twistOutside (ov : Bool) (hU : U.CanTwist p) : MarkedCode N :=
  (U.flip.twist p (!ov) hU.flip).flip

variable (ov : Bool) (hU : U.CanTwist p)

/-- A twist outside keeps the directions at the marks. -/
theorem dir_twistOutside (q : ZMod N) : (U.twistOutside p ov hU).dir q = U.dir q := by
  rw [dir_flip, dir_twist, dir_flip]

/-- The reflection at the crossings of the code. -/
theorem reflectDart_twist_liftDart (d : U.code.Dart) :
    (U.flip.twist p (!ov) hU.flip).reflectDart (liftDart d) = liftDart (U.reflectDart d) := by
  refine Prod.ext rfl ?_
  show (if (U.flip.twist p (!ov) hU.flip).IsMarked d.1.castSucc then (2 : ZMod 4) else 0) - d.2 =
    (if U.IsMarked d.1 then (2 : ZMod 4) else 0) - d.2
  congr 1
  exact if_congr (exists_mark_castSucc_iff (T := U.flip) d.1) rfl rfl

/-- The reflection at the twist. -/
theorem reflectDart_twist_last (i : ZMod 4) :
    (U.flip.twist p (!ov) hU.flip).reflectDart (Fin.last _, i) = (Fin.last _, -i) := by
  refine Prod.ext rfl ?_
  show (if (U.flip.twist p (!ov) hU.flip).IsMarked (Fin.last _) then (2 : ZMod 4) else 0) - i = -i
  rw [if_neg (onSide_twistCrossing (!ov) hU.flip).1, zero_sub]

/-- The inward dart of the reflected code. -/
theorem reflectDart_eq_iff (d : U.code.Dart) (q : ZMod N) :
    U.reflectDart d = (U.flip.mark q, 0) ↔ d = (U.mark q, 2) := by
  have e : U.reflectDart (U.mark q, 2) = (U.mark q, 0) := by
    simp [reflectDart, U.isMarked_mark q]
  exact ⟨fun h => by rw [← U.reflectDart_reflectDart d, h]; exact
      (congrArg U.reflectDart e).symm.trans (U.reflectDart_reflectDart _),
    fun h => h ▸ e⟩

/-- The arcs at the darts of the code after a twist outside. -/
theorem edge_twistOutside_liftDart (d : U.code.Dart) :
    (U.twistOutside p ov hU).code.edge (liftDart d) =
      if d = (U.mark p, 2) then (Fin.last _, 0)
      else if d = (U.mark (p + 1), 2) then (Fin.last _, 3)
      else if U.code.edge d = (U.mark p, 2) then (Fin.last _, 1)
      else if U.code.edge d = (U.mark (p + 1), 2) then (Fin.last _, 2)
      else liftDart (U.code.edge d) := by
  show (U.flip.twist p (!ov) hU.flip).reflectDart ((U.flip.twist p (!ov) hU.flip).code.edge
    ((U.flip.twist p (!ov) hU.flip).reflectDart (liftDart d))) = _
  rw [reflectDart_twist_liftDart ov hU]
  by_cases h1 : d = (U.mark p, 2)
  · rw [if_pos h1, (reflectDart_eq_iff d p).2 h1, twistCode_edge_left _ hU.flip,
      reflectDart_twist_last ov hU]
    rfl
  by_cases h2 : d = (U.mark (p + 1), 2)
  · rw [if_neg h1, if_pos h2, (reflectDart_eq_iff d (p + 1)).2 h2,
      twistCode_edge_right _ hU.flip,
      reflectDart_twist_last ov hU]
    rfl
  rw [if_neg h1, if_neg h2, twistCode_edge_liftDart _ hU.flip
    (mt (reflectDart_eq_iff d p).1 h1) (mt (reflectDart_eq_iff d (p + 1)).1 h2)]
  have e : U.flip.code.edge (U.reflectDart d) = U.reflectDart (U.code.edge d) := by
    show U.reflectDart (U.code.edge (U.reflectDart (U.reflectDart d))) = _
    rw [U.reflectDart_reflectDart]
  rw [e, twistDart]
  by_cases g1 : U.code.edge d = (U.mark p, 2)
  · rw [if_pos ((reflectDart_eq_iff _ p).2 g1), if_pos g1, reflectDart_twist_last ov hU]
    rfl
  by_cases g2 : U.code.edge d = (U.mark (p + 1), 2)
  · rw [if_neg (mt (reflectDart_eq_iff _ p).1 g1), if_pos ((reflectDart_eq_iff _ (p + 1)).2 g2),
      if_neg g1, if_pos g2, reflectDart_twist_last ov hU]
    rfl
  rw [if_neg (mt (reflectDart_eq_iff _ p).1 g1), if_neg (mt (reflectDart_eq_iff _ (p + 1)).1 g2),
    if_neg g1, if_neg g2, reflectDart_twist_liftDart ov hU, U.reflectDart_reflectDart]

/-- The arcs at the twist outside. -/
theorem edge_twistOutside_last :
    (U.twistOutside p ov hU).code.edge (Fin.last _, 0) = liftDart (U.mark p, 2) ∧
      (U.twistOutside p ov hU).code.edge (Fin.last _, 3) = liftDart (U.mark (p + 1), 2) ∧
      (U.twistOutside p ov hU).code.edge (Fin.last _, 1) =
        liftDart (U.code.edge (U.mark p, 2)) ∧
      (U.twistOutside p ov hU).code.edge (Fin.last _, 2) =
        liftDart (U.code.edge (U.mark (p + 1), 2)) := by
  have e := fun x => (U.twistOutside p ov hU).code.edge_edge x
  have n1 : U.mark p ≠ U.mark (p + 1) := fun h => hU.ne (U.mark_injective h).symm
  have n2 : ((U.mark (p + 1), 2) : U.code.Dart) ≠ (U.mark p, 2) :=
    fun h => n1 (congrArg Prod.fst h).symm
  -- the two outward darts do not share an arc, as their directions are equal
  have n3 : U.code.edge (U.mark p, 2) ≠ (U.mark (p + 1), 2) := by
    intro h
    have h' := U.ori.out_edge (U.mark p, 2)
    rw [h, U.out_mark, U.out_mark, ← hU.dir_eq] at h'
    revert h'
    cases U.dir p <;> simp +decide
  have n4 : U.code.edge (U.mark (p + 1), 2) ≠ (U.mark p, 2) := fun h =>
    n3 ((congrArg U.code.edge h).symm.trans (U.code.edge_edge _))
  refine ⟨?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [← (edge_twistOutside_liftDart ov hU (U.mark p, 2)).trans (if_pos rfl)]
    exact e _
  · conv_lhs => rw [← (edge_twistOutside_liftDart ov hU (U.mark (p + 1), 2)).trans
      ((if_neg n2).trans (if_pos rfl))]
    exact e _
  · conv_lhs => rw [← (edge_twistOutside_liftDart ov hU (U.code.edge (U.mark p, 2))).trans
      ((if_neg (U.code.edge_ne _)).trans ((if_neg n3).trans (if_pos (U.code.edge_edge _))))]
    exact e _
  · conv_lhs => rw [← (edge_twistOutside_liftDart ov hU (U.code.edge (U.mark (p + 1), 2))).trans
      ((if_neg n4).trans ((if_neg (U.code.edge_ne _)).trans
        ((if_neg (by rw [U.code.edge_edge]; exact n2)).trans
          (if_pos (U.code.edge_edge _)))))]
    exact e _

/-- The over strands after a twist outside. -/
theorem isOver_twistOutside :
    (∀ d, (U.twistOutside p ov hU).code.isOver (liftDart d) = U.code.isOver d) ∧
      ∀ i, (U.twistOutside p ov hU).code.isOver (Fin.last _, i) =
        (decide (i = 1 ∨ i = 3) == !ov) := by
  constructor
  · intro d
    show (U.flip.twist p (!ov) hU.flip).code.isOver _ = _
    rw [reflectDart_twist_liftDart ov hU, twistCode_isOver_liftDart _ hU.flip]
    exact congrArg U.code.isOver (U.reflectDart_reflectDart d)
  · intro i
    show (U.flip.twist p (!ov) hU.flip).code.isOver _ = _
    rw [reflectDart_twist_last ov hU, twistCode_isOver_last _ hU.flip]
    revert i ov
    decide

/-- The directions after a twist outside. -/
theorem out_twistOutside :
    (∀ d, (U.twistOutside p ov hU).ori.out (liftDart d) = U.ori.out d) ∧
      ∀ i, (U.twistOutside p ov hU).ori.out (Fin.last _, i) =
        !(if -i = 2 ∨ -i = 3 then U.dir p else !U.dir p) := by
  constructor
  · intro d
    show (U.flip.twistOut p ((U.flip.twist p (!ov) hU.flip).reflectDart (liftDart d)) ==
      decide ((U.flip.twist p (!ov) hU.flip).region
        ((U.flip.twist p (!ov) hU.flip).reflectDart (liftDart d)) = none)) = _
    rw [reflectDart_twist_liftDart ov hU, twistOut_liftDart, region_twist_liftDart _ hU.flip,
      U.region_flip,
      U.reflectDart_reflectDart]
    show ((U.ori.out (U.reflectDart (U.reflectDart d)) ==
      decide (U.region (U.reflectDart (U.reflectDart d)) = none)) == _) = _
    rw [U.reflectDart_reflectDart]
    rcases U.region d with _ | _ <;> cases U.ori.out d <;> rfl
  · intro i
    show (U.flip.twistOut p ((U.flip.twist p (!ov) hU.flip).reflectDart (Fin.last _, i)) ==
      decide ((U.flip.twist p (!ov) hU.flip).region
        ((U.flip.twist p (!ov) hU.flip).reflectDart (Fin.last _, i)) = none)) = _
    rw [reflectDart_twist_last ov hU, twistOut_last, region_twist_last _ hU.flip, dir_flip]
    cases U.dir p <;> split_ifs <;> rfl

/-- The darts of the code keep their regions. -/
theorem region_twistOutside_liftDart (d : U.code.Dart) :
    (U.twistOutside p ov hU).region (liftDart d) = U.region d := by
  rw [region_flip, reflectDart_twist_liftDart ov hU, region_twist_liftDart _ hU.flip, region_flip,
    U.reflectDart_reflectDart]
  rcases U.region d with _ | _ <;> simp

/-- The twist lies outside. -/
theorem region_twistOutside_last (i : ZMod 4) :
    (U.twistOutside p ov hU).region (Fin.last _, i) = some false := by
  rw [region_flip, reflectDart_twist_last ov hU, region_twist_last _ hU.flip]
  rfl

/-- The crossings outside after a twist outside. -/
theorem onSide_twistOutside :
    (U.twistOutside p ov hU).OnSide false (Fin.last _) ∧
      ∀ c, (U.twistOutside p ov hU).OnSide false c.castSucc ↔ U.OnSide false c := by
  refine ⟨⟨(onSide_twistCrossing (!ov) hU.flip).1, by simp [twistInner]⟩, fun c => ?_⟩
  refine and_congr (not_congr (exists_mark_castSucc_iff (T := U.flip) c)) ?_
  simp [twistInner]

/-- The crossings inside, on the marks and outside, and one more, after a twist outside. -/
def outsideCrossing : Option (GlueCrossing T U) → GlueCrossing T (U.twistOutside p ov hU)
  | none => .inr (.inr ⟨Fin.last _, (onSide_twistOutside ov hU).1⟩)
  | some (.inl c) => .inl c
  | some (.inr (.inl q)) => .inr (.inl q)
  | some (.inr (.inr c)) => .inr (.inr ⟨c.1.castSucc, ((onSide_twistOutside ov hU).2 c.1).2 c.2⟩)

/-- These crossings are all the crossings. -/
theorem outsideCrossing_bijective : Function.Bijective (outsideCrossing (T := T) ov hU) := by
  constructor
  · rintro (_ | (c | q | c)) (_ | (c' | q' | c')) e <;>
      simp only [outsideCrossing, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Subtype.mk.injEq,
        Fin.castSucc_inj] at e
    all_goals first
      | rfl
      | exact absurd e.symm c'.1.castSucc_ne_last
      | exact absurd e c.1.castSucc_ne_last
      | rw [e]
      | rw [Subtype.ext e]
  · rintro (c | q | ⟨c, hc⟩)
    · exact ⟨some (.inl c), rfl⟩
    · exact ⟨some (.inr (.inl q)), rfl⟩
    · induction c using Fin.lastCases with
      | last => exact ⟨none, rfl⟩
      | cast c => exact ⟨some (.inr (.inr ⟨c, ((onSide_twistOutside ov hU).2 c).1 hc⟩)), rfl⟩

/-- The names of the crossings of a glued code with a crossing added outside. -/
noncomputable def twistOutsideEquiv :
    Fin (Fintype.card (GlueCrossing T U) + 1) ≃
      Fin (Fintype.card (GlueCrossing T (U.twistOutside p ov hU))) :=
  finSuccEquivLast.trans ((glueNumber T U).optionCongr.trans
    ((Equiv.ofBijective _ (outsideCrossing_bijective ov hU)).trans
      (glueNumber T (U.twistOutside p ov hU)).symm))

omit hU in
/-- The outward darts of two marks of one direction begin parallel arcs. -/
theorem parallelArcs_mark_two {G : MarkedCode N} (hG : G.CanTwist p) :
    G.code.ParallelArcs G.ori (G.mark (p + 1), 2) (G.mark p, 2) := by
  exact PD.ParallelArcs.across (b := (G.mark (p + 1), 0)) (c := (G.mark p, 3))
    (fun h => hG.ne (G.mark_injective h))
    ((G.edge_circle' (p + 1)).trans (by rw [add_sub_cancel_right]))
    (by exact hG.dir_eq.symm)

/-- **Gluing commutes with a twist outside.** -/
theorem isoCarrying_inserted_glue (h : T.Matches U) (hT : T.CanTwist p)
    (h₁ : T.Matches (U.twistOutside p ov hU)) :
    PD.IsoCarrying (inserted (T.glue U h).diagram (parallelArcs_mark_two (hT.glue h)) ov).1
      (T.glue (U.twistOutside p ov hU) h₁).code
      (inserted (T.glue U h).diagram (parallelArcs_mark_two (hT.glue h)) ov).2.out
      (T.glue (U.twistOutside p ov hU) h₁).ori.out := by
  let U₁ := U.twistOutside p ov hU
  let G := T.glue U h
  have hP := parallelArcs_mark_two (hT.glue h)
  let e := twistOutsideEquiv (T := T) ov hU
  let r : Fin (Fintype.card (GlueCrossing T U) + 1) → ZMod 4 :=
    Fin.lastCases (motive := fun _ => ZMod 4) 3 fun _ => 0
  let Φ : Fin (Fintype.card (GlueCrossing T U) + 1) × ZMod 4 →
      Fin (Fintype.card (GlueCrossing T U₁)) × ZMod 4 := fun d => (e d.1, d.2 + r d.1)
  let φ : GlueDart T U → GlueDart T U₁ :=
    Sum.map id (fun z => ⟨liftDart z.1, by rw [region_twistOutside_liftDart]; exact z.2⟩)
  have hl : ∀ x : G.code.Dart, glueEquiv T U₁ (Φ (liftDart x)) = φ (glueEquiv T U x) := by
    intro x
    refine Eq.trans ?_ (glueEquiv_relabel (T := T) (U := U₁) (T' := T) (U' := U)
      (ψ := fun w => outsideCrossing ov hU (some w)) (φ := φ) (fun y i => ?_) x)
    · refine congrArg (glueEquiv T U₁) (Prod.ext ?_ (by simp [Φ, r, liftDart]))
      simp [Φ, e, twistOutsideEquiv, relabel, liftDart, U₁]
    · rcases y with c | q | c
      · rfl
      · by_cases hi : i = 2
        · subst hi
          simp [outsideCrossing, φ, glueSplit, liftDart, U₁]
        · simp [outsideCrossing, φ, glueSplit, hi]
      · rfl
  have hla : ∀ i : ZMod 4, glueEquiv T U₁ (Φ (Fin.last _, i)) =
      .inr ⟨(Fin.last _, i + 3), region_twistOutside_last ov hU _⟩ := by
    intro i
    simp [Φ, e, r, twistOutsideEquiv, outsideCrossing, glueEquiv, glueSplit, U₁]
  have hm : ∀ q, glueEquiv T U (G.mark q, 2) = .inr ⟨(U.mark q, 2), by
      rw [U.region_mark]; rfl⟩ := fun q => by
    simp +decide [G, glue, glueEquiv, glueSplit]
  have he : ∀ x : G.code.Dart, glueEquiv T U (G.code.edge x) = glueArc T U (glueEquiv T U x) :=
    fun x => glueEquiv_glueEdge x
  have hiff : ∀ (x : G.code.Dart) q, x = (G.mark q, 2) ↔
      glueEquiv T U x = .inr ⟨(U.mark q, 2), by rw [U.region_mark]; rfl⟩ := fun x q =>
    ⟨fun e => (congrArg (glueEquiv T U) e).trans (hm q),
      fun e => (glueEquiv T U).injective (e.trans (hm q).symm)⟩
  have hn : ∀ {x : G.code.Dart} {q} {z : {d : U.code.Dart // U.region d = some false}},
      glueEquiv T U x = .inr z → x ≠ (G.mark q, 2) → z.1 ≠ (U.mark q, 2) := fun hz hx e =>
    hx ((hiff _ _).2 (hz.trans (congrArg Sum.inr (Subtype.ext e))))
  obtain ⟨l0, l3, l1, l2⟩ := edge_twistOutside_last ov hU
  have key : ∀ d, glueArc T U₁ (glueEquiv T U₁ (Φ d)) =
      glueEquiv T U₁ (Φ ((inserted G.diagram hP ov).1.edge d)) := by
    intro d
    have hx := hP.edge_ne
    have hy : G.code.edge (G.mark p, 2) ≠ (G.mark (p + 1), 2) := fun e =>
      hx ((congrArg G.code.edge e).symm.trans (G.code.edge_edge _))
    rcases exists_liftDart_or_last d with ⟨x, rfl⟩ | ⟨i, rfl⟩
    · refine (congrArg (glueArc T U₁) (hl x)).trans ?_
      by_cases h1 : x = (G.mark (p + 1), 2)
      · subst h1
        refine Eq.trans ?_ ((congrArg (fun w => glueEquiv T U₁ (Φ w))
          (G.code.insertCrossing_edge_left _ _ ov hP.ne hP.face)).trans (hla 0)).symm
        refine (congrArg (fun w => glueArc T U₁ (φ w)) (hm (p + 1))).trans ?_
        exact congrArg Sum.inr (Subtype.ext ((edge_twistOutside_liftDart ov hU _).trans
          ((if_neg fun e => hU.ne (U.mark_injective (congrArg Prod.fst e))).trans (if_pos rfl))))
      by_cases h2 : x = (G.mark p, 2)
      · subst h2
        refine Eq.trans ?_ ((congrArg (fun w => glueEquiv T U₁ (Φ w))
          (G.code.insertCrossing_edge_right _ _ ov hP.ne hP.face)).trans (hla 1)).symm
        refine (congrArg (fun w => glueArc T U₁ (φ w)) (hm p)).trans ?_
        exact congrArg Sum.inr (Subtype.ext ((edge_twistOutside_liftDart ov hU _).trans
          (if_pos rfl)))
      refine Eq.trans ?_ (congrArg (fun w => glueEquiv T U₁ (Φ w))
        (G.code.insertCrossing_edge_liftDart _ _ ov hP.ne hP.face h1 h2)).symm
      by_cases g1 : G.code.edge x = (G.mark (p + 1), 2)
      · obtain rfl : x = G.code.edge (G.mark (p + 1), 2) :=
          (G.code.edge_edge x).symm.trans (congrArg G.code.edge g1)
        refine Eq.trans ?_ ((congrArg (fun w => glueEquiv T U₁ (Φ w)) (if_pos g1)).trans
          (hla 3)).symm
        refine (congrArg (fun w => glueArc T U₁ (φ w))
          ((he _).trans (congrArg _ (hm (p + 1))))).trans ?_
        exact congrArg Sum.inr (Subtype.ext (((congrArg U₁.code.edge l2).symm).trans
          (U₁.code.edge_edge _)))
      by_cases g2 : G.code.edge x = (G.mark p, 2)
      · obtain rfl : x = G.code.edge (G.mark p, 2) :=
          (G.code.edge_edge x).symm.trans (congrArg G.code.edge g2)
        refine Eq.trans ?_ ((congrArg (fun w => glueEquiv T U₁ (Φ w))
          ((if_neg g1).trans (if_pos g2))).trans (hla 2)).symm
        refine (congrArg (fun w => glueArc T U₁ (φ w))
          ((he _).trans (congrArg _ (hm p)))).trans ?_
        exact congrArg Sum.inr (Subtype.ext (((congrArg U₁.code.edge l1).symm).trans
          (U₁.code.edge_edge _)))
      refine Eq.trans ?_ ((congrArg (fun w => glueEquiv T U₁ (Φ w))
        ((if_neg g1).trans (if_neg g2))).trans ((hl _).trans (congrArg φ (he x)))).symm
      rcases hw : glueEquiv T U x with w | w
      · rfl
      · have hw' : glueEquiv T U (G.code.edge x) = .inr ⟨U.code.edge w.1, by
            rw [U.region_edge]; exact w.2⟩ := (he x).trans (congrArg _ hw)
        exact congrArg Sum.inr (Subtype.ext ((edge_twistOutside_liftDart ov hU w.1).trans
          ((if_neg (hn hw h2)).trans ((if_neg (hn hw h1)).trans
            ((if_neg (hn hw' g2)).trans (if_neg (hn hw' g1)))))))
    · refine (congrArg (glueArc T U₁) (hla i)).trans ?_
      have cases4 : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
      rcases cases4 i with rfl | rfl | rfl | rfl
      · refine Eq.trans ?_ ((congrArg (fun w => glueEquiv T U₁ (Φ w))
          (G.code.insertCrossing_edge_last_zero _ _ ov hP.ne hP.face)).trans
            ((hl _).trans (congrArg φ (hm _)))).symm
        exact congrArg Sum.inr (Subtype.ext l3)
      · refine Eq.trans ?_ ((congrArg (fun w => glueEquiv T U₁ (Φ w))
          (G.code.insertCrossing_edge_last_one _ _ ov hP.ne hP.face)).trans
            ((hl _).trans (congrArg φ (hm _)))).symm
        exact congrArg Sum.inr (Subtype.ext l0)
      · refine Eq.trans ?_ ((congrArg (fun w => glueEquiv T U₁ (Φ w))
          ((G.code.insertCrossing_edge_last_two _ _ ov hP.ne hP.face).trans (if_neg hy))).trans
            ((hl _).trans (congrArg φ ((he _).trans (congrArg _ (hm _)))))).symm
        exact congrArg Sum.inr (Subtype.ext l1)
      · refine Eq.trans ?_ ((congrArg (fun w => glueEquiv T U₁ (Φ w))
          ((G.code.insertCrossing_edge_last_three _ _ ov hP.ne hP.face).trans (if_neg hx))).trans
            ((hl _).trans (congrArg φ ((he _).trans (congrArg _ (hm _)))))).symm
        exact congrArg Sum.inr (Subtype.ext l2)
  refine ⟨rfl, e, r, fun c i => ?_, fun c i => ?_, fun c i => ?_⟩
  · exact (glueEquiv T U₁).injective ((glueEquiv_glueEdge _).trans (key (c, i)))
  · suffices ∀ d, glueOver T U₁ (glueEquiv T U₁ (Φ d)) = (inserted G.diagram hP ov).1.isOver d from
      this (c, i)
    intro d
    rcases exists_liftDart_or_last d with ⟨x, rfl⟩ | ⟨j, rfl⟩
    · refine ((congrArg (glueOver T U₁) (hl x)).trans ?_).trans
        (G.code.insertCrossing_isOver_liftDart _ _ ov hP.ne hP.face x).symm
      show _ = glueOver T U (glueEquiv T U x)
      rcases glueEquiv T U x with w | w
      · rfl
      · exact (isOver_twistOutside ov hU).1 w.1
    · refine ((congrArg (glueOver T U₁) (hla j)).trans ((isOver_twistOutside ov hU).2 _)).trans
        (Eq.trans ?_ (G.code.insertCrossing_isOver_last _ _ ov hP.ne hP.face j).symm)
      have key : ∀ (j : ZMod 4) (b : Bool), (decide (j + 3 = 1 ∨ j + 3 = 3) == !b) =
          (decide (j = 1 ∨ j = 3) == b) := by decide
      exact key j ov
  · suffices ∀ d, glueOut T U₁ (glueEquiv T U₁ (Φ d)) = (inserted G.diagram hP ov).2.out d from
      this (c, i)
    intro d
    rcases exists_liftDart_or_last d with ⟨x, rfl⟩ | ⟨j, rfl⟩
    · refine ((congrArg (glueOut T U₁) (hl x)).trans ?_).trans
        (PD.insertCrossingOrientation_out_liftDart hP ov x).symm
      show _ = glueOut T U (glueEquiv T U x)
      rcases glueEquiv T U x with w | w
      · rfl
      · exact (out_twistOutside ov hU).1 w.1
    · refine ((congrArg (glueOut T U₁) (hla j)).trans ((out_twistOutside ov hU).2 _)).trans
        (Eq.trans ?_ (PD.insertCrossingOrientation_out_last hP ov j).symm)
      have hd : G.ori.out (G.mark (p + 1), 2) = !U.dir p :=
        (G.out_mark (p + 1) 2).trans (congrArg Bool.not
          ((hT.glue h).dir_eq.trans ((dir_glue h p).trans (h p))))
      show _ = PD.insertOut (G.ori.out (G.mark (p + 1), 2)) j
      rw [hd]
      generalize U.dir p = b
      revert j b
      decide

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R}

omit hU in
/-- The inward darts of two marks of one direction begin parallel arcs. -/
theorem parallelArcs_mark_zero {G : MarkedCode N} (hG : G.CanTwist p) :
    G.code.ParallelArcs G.ori (G.mark p, 0) (G.mark (p + 1), 0) :=
  ⟨hG.dart_ne, G.face_mark p, hG.dir_eq.symm⟩

omit hU in
/-- A twisted code is the code with a crossing inserted at the inward darts of the two marks. -/
theorem homflyValue_twist_diagram (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) {G : MarkedCode N}
    (hG : G.CanTwist p) :
    homflyValue a z δ (G.twist p ov hG).diagram =
      homflyValue a z δ (inserted G.diagram (parallelArcs_mark_zero hG) ov) := by
  refine (homflyValue_congr hδ (X := inserted G.diagram (parallelArcs_mark_zero hG) ov)
    (Y := (G.twist p ov hG).diagram) ⟨rfl, Equiv.refl _, fun _ => 0, fun c i => ?_,
      fun c i => ?_, fun c i => ?_⟩).symm <;> simp only [add_zero, Equiv.refl_apply]
  rcases exists_liftDart_or_last ((c, i) : Fin (G.code.numCrossings + 1) × ZMod 4) with
    ⟨x, hx⟩ | ⟨j, hj⟩
  · rw [hx]
    exact (twistOut_liftDart x).trans
      (PD.insertCrossingOrientation_out_liftDart (parallelArcs_mark_zero hG) ov x).symm
  · rw [hj]
    refine (twistOut_last j).trans (Eq.trans ?_
      (PD.insertCrossingOrientation_out_last (parallelArcs_mark_zero hG) ov j).symm)
    show _ = PD.insertOut (G.dir p) j
    generalize G.dir p = b
    clear hj
    revert j b
    decide

omit hU in
/-- A crossing between the strands at two neighbouring marks is pushed across the circle. -/
theorem homflyValue_inserted_mark (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) {G : MarkedCode N}
    (hG : G.CanTwist p) :
    homflyValue a z δ (inserted G.diagram (parallelArcs_mark_zero hG) ov) =
      homflyValue a z δ (inserted G.diagram (parallelArcs_mark_two hG) ov) := by
  refine homflyValue_inserted_push hδ G.diagram (b := (G.mark (p + 1), 0)) (c := (G.mark p, 3))
    (fun e => hG.ne (G.mark_injective e))
    ((G.edge_circle' (p + 1)).trans (by rw [add_sub_cancel_right])) ?_
    (parallelArcs_mark_zero hG) (parallelArcs_mark_two hG) ov
  show G.code.isOver (G.mark (p + 1), 0) ≠ G.code.isOver (G.mark p, 3)
  have h1 : ∀ q, G.code.oddOver (G.mark q) = true := fun q => G.circle_over q
  rw [G.code.isOver_eq, G.code.isOver_eq]
  simp +decide [h1]

/-- **A twist just inside moved just outside.** -/
theorem value_twist_eq_value_twistOutside (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    (hT : T.CanTwist p) :
    value a z δ (T.twist p ov hT) U = value a z δ T (U.twistOutside p ov hU) := by
  have hd : T.Matches U ↔ T.Matches (U.twistOutside p ov hU) :=
    forall_congr' fun q => by rw [dir_twistOutside]
  by_cases h : T.Matches U
  swap
  · have h0 : ∀ A B : MarkedCode N, ¬ A.Matches B → value a z δ A B = 0 :=
      fun A B hAB => dif_neg hAB
    rw [h0 _ _ (mt (matches_twist_iff ov hT).1 h), h0 _ _ (mt hd.2 h)]
  rw [value_twist ov hT h hδ, value_eq (hd.1 h)]
  exact (homflyValue_twist_diagram ov hδ (hT.glue h)).trans
    ((homflyValue_inserted_mark ov hδ (hT.glue h)).trans (homflyValue_congr hδ
      (X := inserted (T.glue U h).diagram (parallelArcs_mark_two (hT.glue h)) ov)
      (Y := (T.glue (U.twistOutside p ov hU) (hd.1 h)).diagram)
      (isoCarrying_inserted_glue ov hU h hT (hd.1 h))))

omit hU in
/-- **A twist acts on outsides.** -/
theorem exists_value_twist_eq (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (p : ZMod N)
    (U : MarkedCode N) :
    ∃ U₁ : MarkedCode N, (∀ q, U₁.dir q = U.dir q) ∧ ∀ (X : MarkedCode N) (hX : X.CanTwist p),
      value a z δ (X.twist p ov hX) U = value a z δ X U₁ := by
  by_cases hU : U.CanTwist p
  · exact ⟨_, dir_twistOutside ov hU, fun X hX =>
      value_twist_eq_value_twistOutside ov hU hδ hX⟩
  · refine ⟨U, fun _ => rfl, fun X hX => ?_⟩
    have h : ¬ X.Matches U := fun h => hU ⟨hX.ne, by rw [← h, ← h, hX.dir_eq]⟩
    have h0 : ∀ A B : MarkedCode N, ¬ A.Matches B → value a z δ A B = 0 :=
      fun A B hAB => dif_neg hAB
    rw [h0 _ _ (mt (matches_twist_iff ov hX).1 h), h0 _ _ h]

end MarkedCode

end Mutation

end LinkPoly
