/-
The number of components of a glued code.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Layering

/-!
# The components of a glued code

The components of a glued code are the closed strands inside, the circle, and components that
pass the outside; which outside darts lie on one component depends on the inside only through
the pairing of the marked crossings by its arcs.  So insides with one pairing give numbers of
components that differ by their numbers of closed strands.

## Main definitions

* `LinkPoly.Mutation.MarkedCode.freeCount`: the number of closed strands inside.

## Main statements

* `LinkPoly.Mutation.MarkedCode.numComponents_glue_add`: the numbers of components for two
  insides with one pairing.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent

/-- Maps with one kernel have images of one size. -/
theorem card_image_eq_card_image {α β γ : Type*} [DecidableEq β] [DecidableEq γ] {s : Finset α}
    (f : α → β) (g : α → γ) (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ g x = g y) :
    (s.image f).card = (s.image g).card := by
  have h1 : ((s.image fun x => (f x, g x)).image Prod.fst).card =
      (s.image fun x => (f x, g x)).card := by
    refine Finset.card_image_of_injOn fun x hx y hy e => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    exact Prod.ext e ((h a ha b hb).1 e)
  have h2 : ((s.image fun x => (f x, g x)).image Prod.snd).card =
      (s.image fun x => (f x, g x)).card := by
    refine Finset.card_image_of_injOn fun x hx y hy e => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    exact Prod.ext ((h a ha b hb).2 e) e
  rw [Finset.image_image] at h1 h2
  exact h1.trans h2.symm

namespace MarkedCode

variable {N : ℕ} [NeZero N] (T U : MarkedCode N)

/-- The darts of the closed strands inside. -/
def freeDarts : Finset T.code.Dart :=
  Finset.univ.filter fun d => T.region d = some true ∧ ¬ T.OnArc d

/-- The number of closed strands inside. -/
def freeCount : ℕ :=
  T.code.loops + (T.freeDarts.image T.code.componentOf).card

variable {T U}

/-- The closed strands inside are closed under the arcs. -/
theorem edge_mem_freeDarts {d : T.code.Dart} :
    T.code.edge d ∈ T.freeDarts ↔ d ∈ T.freeDarts := by
  simp [freeDarts, T.region_edge, onArc_edge]

/-- The closed strands inside have no marked crossings. -/
theorem onSide_of_mem_freeDarts {d : T.code.Dart} (h : d ∈ T.freeDarts) : T.OnSide true d.1 := by
  obtain ⟨hr, hno⟩ := (Finset.mem_filter.1 h).2
  rcases eq_mark_or_onSide hr with hs | ⟨p, rfl⟩
  · exact hs
  · exact absurd (onArc_mark p) hno

/-- The closed strands inside are closed under the passages. -/
theorem opp_mem_freeDarts {d : T.code.Dart} (h : d ∈ T.freeDarts) :
    T.code.opp d ∈ T.freeDarts :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, region_opp (onSide_of_mem_freeDarts h),
    fun ha => (Finset.mem_filter.1 h).2.2 ((onArc_opp d).1 ha)⟩

/-- The passage of the other dart of a closed strand. -/
theorem opp_mem_freeDarts_iff {d : T.code.Dart} :
    T.code.opp d ∈ T.freeDarts ↔ d ∈ T.freeDarts := by
  refine ⟨fun h => ?_, opp_mem_freeDarts⟩
  have := opp_mem_freeDarts h
  rwa [T.code.opp_opp] at this

variable (T U)

/-- Two outside darts of `U` are joined by a step along a strand outside or, at their marked
crossings, by an arc of `T`. -/
def OuterStep (x y : {d : U.code.Dart // U.region d = some false}) : Prop :=
  y.1 = U.code.edge x.1 ∨ (U.OnSide false x.1.1 ∧ y.1 = U.code.opp x.1) ∨
    ∃ p q, T.exitPoint (T.mark p, 0) = q ∧ x.1 = (U.mark p, 2) ∧ y.1 = (U.mark q, 2)

/-- The outside darts up to the components of the glued code. -/
def outerSetoid : Setoid {d : U.code.Dart // U.region d = some false} :=
  Relation.EqvGen.setoid (OuterStep T U)

variable {T U} (h : T.Matches U)

/-- The outward dart of a marked crossing is outside. -/
theorem region_mark_two (p : ZMod N) : U.region (U.mark p, 2) = some false := by
  rw [U.region_mark]
  rfl

/-- The two darts at a marked crossing lie on one component of the glued code. -/
theorem componentOf_glue_mark (p : ZMod N) :
    (T.glue U h).code.componentOf
        (glueInner T U (T.mark p, 0) (by rw [region_mark_zero]; simp)) =
      (T.glue U h).code.componentOf (glueOuter T U (U.mark p, 2) (region_mark_two p)) := by
  rw [glueInner_mark, glueOuter_mark]
  exact ((T.glue U h).code.componentOf_opp ((glueNumber T U).symm (.inr (.inl p)), 0)).symm

/-- The component in the glued code of an arc inside. -/
theorem componentOf_glueInner {d : T.code.Dart} (hd : T.region d = some true) (ha : T.OnArc d) :
    (T.glue U h).code.componentOf (glueInner T U d (by rw [hd]; simp)) =
      (T.glue U h).code.componentOf
        (glueOuter T U (U.mark (T.exitPoint d), 2) (region_mark_two _)) := by
  classical
  let f : T.code.Dart → Option (T.glue U h).code.Component := fun x =>
    if hx : T.region x ≠ some false then some ((T.glue U h).code.componentOf (glueInner T U x hx))
    else none
  have hf : T.IsStrandFun f := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have h1 : T.region x ≠ some false := by rw [hx]; simp
      have h2 : T.region (T.code.edge x) ≠ some false := by rwa [T.region_edge]
      simp only [f, dif_pos h1, dif_pos h2, ← glueEdge_inner T U x h1, Option.some.injEq]
      exact (T.glue U h).code.componentOf_edge (glueInner T U x h1)
    · have hx' : T.OnSide true (T.code.opp x).1 := hx
      have h1 : T.region x ≠ some false := by rw [T.region_of_onSide hx]; simp
      have h2 : T.region (T.code.opp x) ≠ some false := by rw [T.region_of_onSide hx']; simp
      simp only [f, dif_pos h1, dif_pos h2, glueInner_of_onSide T U hx,
        glueInner_of_onSide T U hx', Option.some.injEq]
      exact (T.glue U h).code.componentOf_opp ((glueNumber T U).symm (.inl ⟨x.1, hx⟩), x.2)
  have h1 : T.region d ≠ some false := by rw [hd]; simp
  have h2 : T.region (T.mark (T.exitPoint d), 0) ≠ some false := by rw [region_mark_zero]; simp
  have e := hf.apply_exitPoint hd ha
  simp only [f, dif_pos h1, dif_pos h2, Option.some.injEq] at e
  rw [← e, componentOf_glue_mark h]

/-- The circle is one component. -/
theorem componentOf_glue_circle {d : T.code.Dart} (hd : T.region d = none) :
    (T.glue U h).code.componentOf (glueInner T U d (by rw [hd]; simp)) =
      (T.glue U h).code.componentOf ((T.glue U h).mark 0, 3) := by
  let G := T.glue U h
  have hstep : ∀ p, G.code.componentOf (G.mark (p + 1), 3) = G.code.componentOf (G.mark p, 3) :=
    fun p => (G.code.componentOf_opp (G.mark (p + 1), 1)).trans
      (by rw [← G.edge_circle, G.code.componentOf_edge])
  have hall : ∀ p : ZMod N, G.code.componentOf (G.mark p, 3) = G.code.componentOf
      (G.mark 0, 3) := by
    intro p
    rw [← ZMod.natCast_zmod_val p]
    induction p.val with
    | zero => rw [Nat.cast_zero]
    | succ n ih => rw [Nat.cast_succ, hstep, ih]
  obtain ⟨p, rfl | rfl⟩ := T.region_eq_none_iff.1 hd <;> rw [glueInner_mark]
  · exact (G.code.componentOf_opp (G.mark p, 1)).symm.trans (hall p)
  · exact hall p

/-- Equal outside components of the glued code are joined by outer steps. -/
theorem outerSetoid_iff (x y : {d : U.code.Dart // U.region d = some false}) :
    (T.glue U h).code.componentOf (glueOuter T U x.1 x.2) =
        (T.glue U h).code.componentOf (glueOuter T U y.1 y.2) ↔ outerSetoid T U x y := by
  classical
  constructor
  · intro e
    let cls : {d : U.code.Dart // U.region d = some false} → Option (Quotient (outerSetoid T U)) :=
      fun z => some (Quotient.mk _ z)
    let g : GlueDart T U → Option (Quotient (outerSetoid T U)) := Sum.elim
      (fun d => if T.region d.1 = some true ∧ T.OnArc d.1 then
        cls ⟨(U.mark (T.exitPoint d.1), 2), region_mark_two _⟩ else none) cls
    have hmark : ∀ p, g (glueEquiv T U ((glueNumber T U).symm (.inr (.inl p)), 0)) =
        cls ⟨(U.mark p, 2), region_mark_two p⟩ := by
      intro p
      rw [← glueInner_mark T U (by rw [region_mark_zero]; simp : T.region
          (T.mark p, 0) ≠ some false),
        glueInner, Equiv.apply_symm_apply]
      simp only [g, Sum.elim_inl, if_pos (And.intro (region_mark_zero p) (onArc_mark p))]
      exact congrArg some (Quotient.sound (Relation.EqvGen.symm _ _
        (Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨p, _, rfl, rfl, rfl⟩)))))
    have hmark2 : ∀ p, g (glueEquiv T U ((glueNumber T U).symm (.inr (.inl p)), 2)) =
        cls ⟨(U.mark p, 2), region_mark_two p⟩ := by
      intro p
      rw [← glueOuter_mark T U (region_mark_two p), glueOuter, Equiv.apply_symm_apply]
      rfl
    have hcirc : ∀ p i (hi : i = 1 ∨ i = 3),
        g (glueEquiv T U ((glueNumber T U).symm (.inr (.inl p)), i)) = none := by
      intro p i hi
      have hr : T.region (T.mark p, i) = none := T.region_eq_none_iff.2
        ⟨p, hi.imp (fun e => by rw [e]) (fun e => by rw [e])⟩
      rw [← glueInner_mark T U (by rw [hr]; simp : T.region (T.mark p, i) ≠ some false),
        glueInner, Equiv.apply_symm_apply]
      simp [g, hr]
    have hinv := (T.glue U h).code.eq_of_componentOf_eq (fun d => g (glueEquiv T U d))
      (fun d => ?_) (fun d => ?_) e
    · simp only [glueOuter, Equiv.apply_symm_apply, g, Sum.elim_inr, cls, Option.some.injEq] at hinv
      exact Quotient.exact hinv
    · refine (congrArg g (glueEquiv_glueEdge (T := T) (U := U) d)).trans ?_
      try dsimp only
      generalize (glueEquiv T U) d = v
      rcases v with ⟨z, hz⟩ | ⟨z, hz⟩
      · simp only [g, glueArc, Sum.elim_inl, T.region_edge, onArc_edge]
        by_cases ha : T.region z = some true ∧ T.OnArc z
        · simp only [if_pos ha, exitPoint_edge ha.1 ha.2]
        · simp only [if_neg ha]
      · simp only [g, glueArc, Sum.elim_inr, cls, Option.some.injEq]
        exact Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl)))
    · obtain ⟨w, i⟩ := d
      obtain ⟨w, rfl⟩ := (glueNumber T U).symm.surjective w
      have hs : ∀ j, glueEquiv T U ((glueNumber T U).symm w, j) = glueSplit T U (w, j) :=
        fun j => by simp [glueEquiv]
      refine (congrArg g (hs (i + 2))).trans (Eq.trans ?_ (congrArg g (hs i)).symm)
      rcases w with w | p | w
      · simp only [glueSplit, g, Sum.elim_inl]
        have hr : ∀ j, T.region (w.1, j) = some true := fun j =>
          T.region_of_onSide (d := (w.1, j)) w.2
        by_cases ha : T.OnArc (w.1, i)
        · rw [if_pos ⟨hr _, (onArc_opp (w.1, i)).2 ha⟩, if_pos ⟨hr _, ha⟩]
          have := (toExit_opp (T := T) (w.1, i)).2
          exact congrArg (fun q => cls ⟨(U.mark q, 2), region_mark_two q⟩) this
        · rw [if_neg fun h' => ha ((onArc_opp (w.1, i)).1 h'.2), if_neg fun h' => ha h'.2]
      · refine (congrArg g (hs (i + 2))).symm.trans (Eq.trans ?_ (congrArg g (hs i)))
        have key : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
        rcases key i with rfl | rfl | rfl | rfl
        · rw [show (0 : ZMod 4) + 2 = 2 from rfl, hmark, hmark2]
        · rw [show (1 : ZMod 4) + 2 = 3 from rfl, hcirc _ _ (Or.inr rfl), hcirc _ _ (Or.inl rfl)]
        · rw [show (2 : ZMod 4) + 2 = 0 from rfl, hmark, hmark2]
        · rw [show (3 : ZMod 4) + 2 = 1 from rfl, hcirc _ _ (Or.inr rfl), hcirc _ _ (Or.inl rfl)]
      · simp only [glueSplit, g, Sum.elim_inr, cls, Option.some.injEq]
        exact Quotient.sound (Relation.EqvGen.symm _ _
          (Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨w.2, rfl⟩))))
  · intro e
    induction e with
    | rel u v huv =>
      rcases huv with e | ⟨hu, e⟩ | ⟨p, q, hq, eu, ev⟩
      · obtain ⟨v, hv⟩ := v
        obtain rfl : v = U.code.edge u.1 := e
        rw [← glueEdge_outer T U u.1 u.2]
        exact ((T.glue U h).code.componentOf_edge _).symm
      · obtain ⟨v, hv⟩ := v
        obtain rfl : v = U.code.opp u.1 := e
        rw [glueOuter_of_onSide T U hu,
          glueOuter_of_onSide T U (d := U.code.opp u.1) hu]
        exact ((T.glue U h).code.componentOf_opp _).symm
      · obtain ⟨u, hu⟩ := u
        obtain ⟨v, hv⟩ := v
        subst eu ev
        rw [← componentOf_glue_mark h, componentOf_glueInner h (region_mark_zero p) (onArc_mark p)]
        subst hq
        rfl
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih ih' => exact ih.trans ih'

/-- Two darts of closed strands inside lie on one component of the glued code exactly if they do
so in the code itself. -/
theorem componentOf_glue_free_iff {d e : T.code.Dart} (hd : d ∈ T.freeDarts)
    (he : e ∈ T.freeDarts) :
    (T.glue U h).code.componentOf
          (glueInner T U d (by rw [(Finset.mem_filter.1 hd).2.1]; simp)) =
        (T.glue U h).code.componentOf
          (glueInner T U e (by rw [(Finset.mem_filter.1 he).2.1]; simp)) ↔
      T.code.componentOf d = T.code.componentOf e := by
  classical
  constructor
  · intro heq
    let f : GlueDart T U → Option T.code.Component := Sum.elim
      (fun z => if z.1 ∈ T.freeDarts then some (T.code.componentOf z.1) else none) fun _ => none
    have hf := (T.glue U h).code.eq_of_componentOf_eq (fun x => f (glueEquiv T U x)) (fun x => ?_)
      (fun x => ?_) heq
    · have e1 : glueEquiv T U (glueInner T U d (by rw [(Finset.mem_filter.1 hd).2.1]; simp)) =
          .inl ⟨d, by rw [(Finset.mem_filter.1 hd).2.1]; simp⟩ := (glueEquiv T U).apply_symm_apply _
      have e2 : glueEquiv T U (glueInner T U e (by rw [(Finset.mem_filter.1 he).2.1]; simp)) =
          .inl ⟨e, by rw [(Finset.mem_filter.1 he).2.1]; simp⟩ := (glueEquiv T U).apply_symm_apply _
      have h3 := ((congrArg f e1).symm.trans hf).trans (congrArg f e2)
      simp only [f, Sum.elim_inl, if_pos hd, if_pos he, Option.some.injEq] at h3
      exact h3
    · refine (congrArg f (glueEquiv_glueEdge (T := T) (U := U) x)).trans ?_
      generalize (glueEquiv T U) x = v
      rcases v with ⟨z, hz⟩ | ⟨z, hz⟩
      · simp [f, glueArc, edge_mem_freeDarts, T.code.componentOf_edge]
      · rfl
    · obtain ⟨w, i⟩ := x
      obtain ⟨w, rfl⟩ := (glueNumber T U).symm.surjective w
      have hs : ∀ j, glueEquiv T U ((glueNumber T U).symm w, j) = glueSplit T U (w, j) :=
        fun j => by simp [glueEquiv]
      refine (congrArg f (hs (i + 2))).trans (Eq.trans ?_ (congrArg f (hs i)).symm)
      rcases w with w | p | w
      · simp only [f, glueSplit, Sum.elim_inl]
        exact if_congr (opp_mem_freeDarts_iff (d := (w.1, i)))
          (congrArg some (T.code.componentOf_opp (w.1, i))) rfl
      · have hnf : ∀ j, (T.mark p, j) ∉ T.freeDarts := fun j hm =>
          (onSide_of_mem_freeDarts hm).1 (T.isMarked_mark p)
        have hzero : ∀ j, f (glueSplit T U (.inr (.inl p), j)) = none := fun j => by
          simp only [f, glueSplit]
          split_ifs with hj <;> simp [hnf]
        exact (hzero _).trans (hzero _).symm
      · rfl
  · intro heq
    let f : T.code.Dart → Option (T.glue U h).code.Component := fun z =>
      if hz : z ∈ T.freeDarts then some ((T.glue U h).code.componentOf (glueInner T U z (by
        rw [(Finset.mem_filter.1 hz).2.1]; simp))) else none
    have hf := T.code.eq_of_componentOf_eq f (fun z => ?_) (fun z => ?_) heq
    · simp only [f, dif_pos hd, dif_pos he, Option.some.injEq] at hf
      exact hf
    · by_cases hz : z ∈ T.freeDarts
      · simp only [f, dif_pos hz, dif_pos (edge_mem_freeDarts.2 hz), Option.some.injEq]
        rw [← glueEdge_inner T U z (by rw [(Finset.mem_filter.1 hz).2.1]; simp)]
        exact (T.glue U h).code.componentOf_edge _
      · simp only [f, dif_neg hz, dif_neg (fun h' => hz (edge_mem_freeDarts.1 h'))]
    · by_cases hz : z ∈ T.freeDarts
      · simp only [f, dif_pos hz, dif_pos (opp_mem_freeDarts hz), Option.some.injEq]
        rw [glueInner_of_onSide T U (onSide_of_mem_freeDarts hz),
          glueInner_of_onSide T U (d := T.code.opp z) (onSide_of_mem_freeDarts
              (opp_mem_freeDarts hz))]
        exact (T.glue U h).code.componentOf_opp ((glueNumber T U).symm _, z.2)
      · simp only [f, dif_neg hz, dif_neg (fun h' => hz (opp_mem_freeDarts_iff.1 h'))]

open Classical in
/-- **The components of a glued code**: the circle, the closed strands inside, the circles
without crossings and the classes of the outside darts. -/
theorem numComponents_glue : (T.glue U h).code.numComponentsB =
    T.freeCount + U.code.loops + 1 + Nat.card (Quotient (outerSetoid T U)) := by
  let G := T.glue U h
  let A : Finset G.code.Component :=
    T.freeDarts.attach.image fun d => G.code.componentOf (glueInner T U d.1 (by
      rw [(Finset.mem_filter.1 d.2).2.1]; simp))
  let B : Finset G.code.Component := (Finset.univ : Finset {d // U.region d = some false}).image
    fun d => G.code.componentOf (glueOuter T U d.1 d.2)
  let C : Finset G.code.Component := {G.code.componentOf (G.mark 0, 3)}
  let L : Finset G.code.Component := Finset.univ.image G.code.loopComponent
  -- an invariant that tells the classes apart
  let g : GlueDart T U → Option Bool := Sum.elim
    (fun d => if T.region d.1 = none then none else some (decide (d.1 ∈ T.freeDarts)))
    fun _ => some false
  have hg : ∀ x y, G.code.componentOf x = G.code.componentOf y →
      g (glueEquiv T U x) = g (glueEquiv T U y) := by
    intro x y e
    refine G.code.eq_of_componentOf_eq (fun d => g (glueEquiv T U d)) (fun d => ?_) (fun d => ?_)
      e
    · refine (congrArg g (glueEquiv_glueEdge (T := T) (U := U) d)).trans ?_
      try dsimp only
      generalize (glueEquiv T U) d = v
      rcases v with ⟨z, hz⟩ | ⟨z, hz⟩
      · simp [g, glueArc, T.region_edge, edge_mem_freeDarts]
      · rfl
    · obtain ⟨w, i⟩ := d
      obtain ⟨w, rfl⟩ := (glueNumber T U).symm.surjective w
      have hs : ∀ j, glueEquiv T U ((glueNumber T U).symm w, j) = glueSplit T U (w, j) :=
        fun j => by simp [glueEquiv]
      refine (congrArg g (hs (i + 2))).trans (Eq.trans ?_ (congrArg g (hs i)).symm)
      rcases w with w | p | w
      · simp only [g, glueSplit, Sum.elim_inl,
          T.region_of_onSide (d := (w.1, i + 2)) w.2, T.region_of_onSide (d := (w.1, i)) w.2,
          reduceCtorEq, if_false, Option.some.injEq, decide_eq_decide]
        exact opp_mem_freeDarts_iff (d := (w.1, i))
      · have hnf : ∀ j, (T.mark p, j) ∉ T.freeDarts := fun j hm =>
          (onSide_of_mem_freeDarts hm).1 (T.isMarked_mark p)
        have key : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
        rcases key i with rfl | rfl | rfl | rfl <;>
          simp +decide [g, glueSplit, T.region_mark, hnf]
      · rfl
  have gA : ∀ d ∈ T.freeDarts.attach, g (glueEquiv T U (glueInner T U d.1 (by
      rw [(Finset.mem_filter.1 d.2).2.1]; simp))) = some true := fun d _ => by
    simp [glueInner, g, (Finset.mem_filter.1 d.2).2.1, d.2]
  have gB : ∀ d : {d // U.region d = some false},
      g (glueEquiv T U (glueOuter T U d.1 d.2)) = some false := fun d => by
    simp [glueOuter, g]
  have gC : g (glueEquiv T U (G.mark 0, 3)) = none := by
    simp +decide [g, G, glue, glueEquiv, glueSplit, T.region_mark]
  have hcover : (Finset.univ : Finset G.code.Component) = A ∪ B ∪ C ∪ L := by
    refine (Finset.eq_univ_of_forall fun x => ?_).symm
    rcases G.code.exists_eq_componentOf_or_loopComponent x with ⟨d, rfl⟩ | ⟨k, rfl⟩
    · rcases glue_cases T U d with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · rcases hr : T.region z with _ | b
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          exact Finset.mem_singleton.2 (componentOf_glue_circle h hr)
        · obtain rfl : b = true := by cases b <;> simp_all
          by_cases ha : T.OnArc z
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
            exact Finset.mem_image.2 ⟨⟨(U.mark (T.exitPoint z), 2), region_mark_two _⟩,
              Finset.mem_univ _, (componentOf_glueInner h hr ha).symm⟩
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
            exact Finset.mem_image.2 ⟨⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr, ha⟩⟩,
              Finset.mem_attach _ _, rfl⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
        exact Finset.mem_image.2 ⟨⟨z, hz⟩, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩)
  have dAB : Disjoint A B := Finset.disjoint_left.2 fun x hA hB => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨e, -, he⟩ := Finset.mem_image.1 hB
    have := hg _ _ he
    rw [gA d hd, gB e] at this
    simp at this
  have dC : Disjoint (A ∪ B) C := Finset.disjoint_left.2 fun x hx hC => by
    rw [Finset.mem_singleton] at hC
    subst hC
    rcases Finset.mem_union.1 hx with hA | hB
    · obtain ⟨d, hd, he⟩ := Finset.mem_image.1 hA
      have e' := (gA d hd).symm.trans ((hg _ _ he).trans gC)
      simp at e'
    · obtain ⟨e, -, he⟩ := Finset.mem_image.1 hB
      have e' := (gB e).symm.trans ((hg _ _ he).trans gC)
      simp at e'
  have dL : Disjoint (A ∪ B ∪ C) L := Finset.disjoint_left.2 fun x hx hL => by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hL
    simp only [A, B, C, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hx
    rcases hx with (⟨d, -, e⟩ | ⟨d, -, e⟩) | e
    · exact G.code.componentOf_ne_loopComponent _ k e
    · exact G.code.componentOf_ne_loopComponent _ k e
    · exact G.code.componentOf_ne_loopComponent _ k e.symm
  have cA : A.card = (T.freeDarts.image T.code.componentOf).card := by
    have e1 : (T.freeDarts.image T.code.componentOf) =
        T.freeDarts.attach.image fun d => T.code.componentOf d.1 := by
      conv_lhs => rw [← T.freeDarts.attach_image_val, Finset.image_image]
      rfl
    rw [e1]
    exact card_image_eq_card_image _ _ fun d _ e _ => componentOf_glue_free_iff h d.2 e.2
  have cB : B.card = Nat.card (Quotient (outerSetoid T U)) := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
      ← Finset.image_univ_of_surjective (Quotient.mk_surjective (s := outerSetoid T U))]
    refine card_image_eq_card_image _ _ fun d _ e _ => ?_
    rw [Quotient.eq]
    exact outerSetoid_iff h d e
  have cL : L.card = T.code.loops + U.code.loops := by
    rw [Finset.card_image_of_injective _ G.code.loopComponent_injective]
    rw [Finset.card_univ, Fintype.card_fin]
    rfl
  rw [← G.code.card_component, ← Finset.card_univ, hcover, Finset.card_union_of_disjoint dL,
    Finset.card_union_of_disjoint dC, Finset.card_union_of_disjoint dAB, cA, cB, cL,
    Finset.card_singleton, freeCount]
  ring

/-- **Insides with one pairing.**  Their numbers of components in glued codes differ by their
numbers of closed strands. -/
theorem numComponents_glue_add {T' : MarkedCode N} (h' : T'.Matches U)
    (hpair : ∀ p, T.exitPoint (T.mark p, 0) = T'.exitPoint (T'.mark p, 0)) :
    (T.glue U h).code.numComponentsB + T'.freeCount =
      (T'.glue U h').code.numComponentsB + T.freeCount := by
  have e : outerSetoid T U = outerSetoid T' U := by
    unfold outerSetoid OuterStep
    simp only [hpair]
  rw [numComponents_glue h, numComponents_glue h', e]
  ring

end MarkedCode

end Mutation

end LinkPoly
