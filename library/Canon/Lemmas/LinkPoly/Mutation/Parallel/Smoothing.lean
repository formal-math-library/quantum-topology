/-
Switching and smoothing a crossing of a glued code.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Glue
import Canon.Lemmas.Diagram.SmoothedCommute
import Canon.Lemmas.Diagram.Resolve

/-!
# Switching and smoothing in glued codes

A crossing that is not marked can be switched or smoothed, respecting the directions, and the
marked code stays one.  Gluing commutes with both operations, on either side.

## Main definitions

* `LinkPoly.Mutation.MarkedCode.switchAt`, `LinkPoly.Mutation.MarkedCode.smoothAt`.

## Main statements

* `LinkPoly.Mutation.MarkedCode.isoCarrying_glue_switchAt_left`, `isoCarrying_glue_switchAt_right`,
  `isoCarrying_glue_smoothAt_left`, `isoCarrying_glue_smoothAt_right`.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent

section Map

variable {D D' : PD} {R : D.Dart → Prop} (f : ∀ d, R d → D'.Dart) {c : D.Crossing}
  {c' : D'.Crossing} {b : Bool} (hedge : ∀ d, R d → R (D.edge d))
  (hf : ∀ d h, f (D.edge d) (hedge d h) = D'.edge (f d h))
  (hcR : ∀ d, d.1 = c → R d)
  (hfst : ∀ d h, (f d h).1 = c' ↔ d.1 = c)
  (hsm : ∀ d (hd : d.1 = c),
    f (D.smooth (fun _ => b) d) (hcR _ ((D.smooth_fst _ d).trans hd)) =
      D'.smooth (fun _ => b) (f d (hcR d hd)))

include hedge hf hcR hfst hsm in
/-- A map of a union of arcs around a crossing carries the arcs of the smoothing along. -/
theorem resolveEdge_map (d : D.Dart) (h : R d) (hd : d.1 ≠ c) :
    ∃ h', f (D.resolveEdge c b d) h' = D'.resolveEdge c' b (f d h) := by
  have hd' : ¬ (f d h).1 = c' := fun e => hd ((hfst d h).1 e)
  have congrf : ∀ {x y : D.Dart} (e : x = y) (hx : R x), f x hx = f y (e ▸ hx) := by
    rintro x y rfl hx
    rfl
  by_cases h1 : (D.edge d).1 = c
  · have hs : (D.smooth (fun _ => b) (D.edge d)).1 = c := (D.smooth_fst _ _).trans h1
    have h1' : (D'.edge (f d h)).1 = c' := by rw [← hf, hfst]; exact h1
    have e1 : D'.smooth (fun _ => b) (D'.edge (f d h)) =
        f (D.smooth (fun _ => b) (D.edge d)) (hcR _ hs) := by
      rw [hsm _ h1, ← hf d h]
    have e2 : D'.edge (D'.smooth (fun _ => b) (D'.edge (f d h))) =
        f (D.edge (D.smooth (fun _ => b) (D.edge d))) (hedge _ (hcR _ hs)) := by
      rw [e1, hf]
    by_cases h2 : (D.edge (D.smooth (fun _ => b) (D.edge d))).1 = c
    · have hs2 : (D.smooth (fun _ => b) (D.edge (D.smooth (fun _ => b) (D.edge d)))).1 = c :=
        (D.smooth_fst _ _).trans h2
      have h2' : (D'.edge (D'.smooth (fun _ => b) (D'.edge (f d h)))).1 = c' := by
        rw [e2, hfst]; exact h2
      have eD : D.resolveEdge c b d =
          D.edge (D.smooth (fun _ => b) (D.edge (D.smooth (fun _ => b) (D.edge d)))) :=
        (if_neg hd).trans ((if_neg (not_not.2 h1)).trans (if_neg (not_not.2 h2)))
      have eD' : D'.resolveEdge c' b (f d h) =
          D'.edge (D'.smooth (fun _ => b) (D'.edge (D'.smooth (fun _ => b) (D'.edge (f d h))))) :=
        (if_neg hd').trans ((if_neg (not_not.2 h1')).trans (if_neg (not_not.2 h2')))
      refine ⟨eD ▸ hedge _ (hcR _ hs2), ?_⟩
      rw [congrf eD, eD', hf _ (hcR _ hs2), hsm _ h2, e2]
    · have h2' : ¬ (D'.edge (D'.smooth (fun _ => b) (D'.edge (f d h)))).1 = c' := by
        rw [e2, hfst]; exact h2
      have eD : D.resolveEdge c b d = D.edge (D.smooth (fun _ => b) (D.edge d)) :=
        (if_neg hd).trans ((if_neg (not_not.2 h1)).trans (if_pos h2))
      have eD' : D'.resolveEdge c' b (f d h) = D'.edge (D'.smooth (fun _ => b) (D'.edge (f d h))) :=
        (if_neg hd').trans ((if_neg (not_not.2 h1')).trans (if_pos h2'))
      refine ⟨eD ▸ hedge _ (hcR _ hs), ?_⟩
      rw [congrf eD, eD', e2]
  · have h1' : ¬ (D'.edge (f d h)).1 = c' := by rw [← hf, hfst]; exact h1
    refine ⟨(D.resolveEdge_of_ne c b d hd h1).symm ▸ hedge d h, ?_⟩
    rw [congrf (D.resolveEdge_of_ne c b d hd h1), hf, D'.resolveEdge_of_ne c' b _ hd' h1']

include hedge hf hcR hfst hsm in
/-- A map of a union of arcs around a crossing keeps the circles closed up by the smoothing. -/
theorem resolveLoops_map (hinj : ∀ d e hd he, f d hd = f e he → d = e)
    (h0 : f (c, 0) (hcR _ rfl) = (c', 0)) (h2 : f (c, 2) (hcR _ rfl) = (c', 2)) :
    D'.resolveLoops c' b = D.resolveLoops c b := by
  have k : ∀ (x : D.Dart) (hx : x.1 = c) (y : D.Dart) (hy : y.1 = c),
      (D'.edge (f x (hcR x hx)) = f y (hcR y hy) ↔ D.edge x = y) := by
    intro x hx y hy
    rw [← hf]
    exact ⟨hinj _ _ _ _, fun e => by subst e; rfl⟩
  have k1 : ∀ (x : D.Dart) (hx : x.1 = c), ((D'.edge (f x (hcR x hx))).1 = c' ↔ (D.edge x).1 = c) :=
    fun x hx => by rw [← hf]; exact hfst _ _
  have s0 : (D.smooth (fun _ => b) (c, 0)).1 = c := D.smooth_fst _ _
  have s2 : (D.smooth (fun _ => b) (c, 2)).1 = c := D.smooth_fst _ _
  unfold PD.resolveLoops
  simp only [← h0, ← h2, ← hsm (c, 0) rfl, ← hsm (c, 2) rfl, ne_eq, k (c, 0) rfl _ s0,
    k (c, 2) rfl _ s2, k1 (c, 0) rfl, k1 _ s0]

end Map

namespace MarkedCode

variable {N : ℕ} [NeZero N] (T U : MarkedCode N)

/-- The marked code with an unmarked crossing switched. -/
@[reducible]
def switchAt (c : T.code.Crossing) (hc : ¬ T.IsMarked c) : MarkedCode N where
  code := (switched T.diagram c).1
  ori := (switched T.diagram c).2
  mark := T.mark
  inner := T.inner
  mark_injective := T.mark_injective
  edge_circle := T.edge_circle
  edge_region := T.edge_region
  circle_over p := (if_neg fun (e : T.mark p = c) => hc ⟨p, e⟩).trans (T.circle_over p)
  circle_out := T.circle_out

/-- A smoothing at an unmarked crossing keeps the regions. -/
theorem region_resolveEdge {c : T.code.Crossing} (hc : ¬ T.IsMarked c) (b : Bool)
    (d : T.code.Dart) : T.region (T.code.resolveEdge c b d) = T.region d := by
  have h : ∀ x : T.code.Dart, x.1 = c → T.region x = some (T.inner c) := fun x hx => by
    rw [T.region_of_not_isMarked (by rw [hx]; exact hc), hx]
  have hs : ∀ x : T.code.Dart, x.1 = c → (T.code.smooth (fun _ => b) x).1 = c := fun x hx =>
    (T.code.smooth_fst _ x).trans hx
  unfold PD.resolveEdge
  split_ifs with h0 h1 h2
  · rw [h _ (hs _ h0), h _ h0]
  · rw [T.region_edge]
  · rw [T.region_edge, h _ (hs _ (not_not.1 h1)), ← h _ (not_not.1 h1), T.region_edge]
  · rw [T.region_edge, h _ (hs _ (not_not.1 h2)), ← h _ (not_not.1 h1), T.region_edge]

/-- The marked code with an unmarked crossing smoothed, respecting the directions. -/
@[reducible]
noncomputable def smoothAt (c : T.code.Crossing) (hc : ¬ T.IsMarked c) : MarkedCode N where
  code := T.code.resolve c (T.code.orientedState T.ori c)
  ori := (smoothed T.diagram c).2
  mark p := PD.unskip c (T.mark p) fun e => hc ⟨p, e⟩
  inner x := T.inner (PD.skip c x)
  mark_injective p q e := T.mark_injective <| by
    have := congrArg (PD.skip c) e
    rwa [PD.skip_unskip, PD.skip_unskip] at this
  edge_circle p := T.code.resolveDart_injective c (T.code.orientedState T.ori c) <| by
    rw [T.code.resolveDart_edge]
    show T.code.resolveEdge c _ (PD.skip c _, (3 : ZMod 4)) = (PD.skip c _, (1 : ZMod 4))
    rw [PD.skip_unskip, PD.skip_unskip, T.code.resolveEdge_of_ne c _ _ (fun e => hc ⟨p, e⟩)
      (by rw [T.edge_circle]; exact fun e => hc ⟨p + 1, e⟩), T.edge_circle]
  edge_region x := by
    have key : ∀ y : (T.code.resolve c (T.code.orientedState T.ori c)).Dart,
        regionOf (fun p => PD.unskip c (T.mark p) fun e => hc ⟨p, e⟩)
          (fun x => T.inner (PD.skip c x)) y =
        T.region (T.code.resolveDart c (T.code.orientedState T.ori c) y) := by
      intro y
      have hiff : (∃ p, (PD.unskip c (T.mark p) fun e => hc ⟨p, e⟩) = y.1) ↔
          ∃ p, T.mark p = PD.skip c y.1 := by
        refine exists_congr fun p => ⟨fun e => ?_, fun e => PD.skip_injective c ?_⟩
        · rw [← e, PD.skip_unskip]
        · rw [PD.skip_unskip, e]
      by_cases hy : ∃ p, T.mark p = PD.skip c y.1
      · exact ((if_pos (hiff.2 hy)).trans (if_pos hy).symm)
      · exact ((if_neg (fun e => hy (hiff.1 e))).trans (if_neg hy).symm)
    rw [key, key, T.code.resolveDart_edge, T.region_resolveEdge hc]
  circle_over p := by
    show T.code.isOver (PD.skip c _, 1) = true
    rw [PD.skip_unskip]
    exact T.circle_over p
  circle_out p := by
    refine (out_smoothed T.diagram c _).trans ?_
    show T.ori.out (PD.skip c _, 3) = true
    rw [PD.skip_unskip]
    exact T.circle_out p

/-- The directions at the marked crossings after a smoothing. -/
theorem dir_smoothAt (c : T.code.Crossing) (hc : ¬ T.IsMarked c) (p : ZMod N) :
    (T.smoothAt c hc).dir p = T.dir p := by
  refine (out_smoothed T.diagram c _).trans ?_
  show T.ori.out (PD.skip c _, 0) = _
  rw [PD.skip_unskip]
  rfl

variable {T U}

/-- Switching keeps the match. -/
theorem Matches.switchAt_left (h : T.Matches U) (c : T.code.Crossing) (hc : ¬ T.IsMarked c) :
    (T.switchAt c hc).Matches U :=
  h

/-- Switching keeps the match. -/
theorem Matches.switchAt_right (h : T.Matches U) (c : U.code.Crossing) (hc : ¬ U.IsMarked c) :
    T.Matches (U.switchAt c hc) :=
  h

/-- Smoothing keeps the match. -/
theorem Matches.smoothAt_left (h : T.Matches U) (c : T.code.Crossing) (hc : ¬ T.IsMarked c) :
    (T.smoothAt c hc).Matches U :=
  fun p => (T.dir_smoothAt c hc p).trans (h p)

/-- Smoothing keeps the match. -/
theorem Matches.smoothAt_right (h : T.Matches U) (c : U.code.Crossing) (hc : ¬ U.IsMarked c) :
    T.Matches (U.smoothAt c hc) :=
  fun p => (h p).trans (U.dir_smoothAt c hc p).symm

variable (T U)

/-- The crossing of the glued code from an inside crossing. -/
noncomputable def leftCrossing (h : T.Matches U) (c : T.code.Crossing) (hc : T.OnSide true c) :
    (T.glue U h).code.Crossing :=
  (glueNumber T U).symm (.inl ⟨c, hc⟩)

/-- The crossing of the glued code from an outside crossing. -/
noncomputable def rightCrossing (h : T.Matches U) (c : U.code.Crossing) (hc : U.OnSide false c) :
    (T.glue U h).code.Crossing :=
  (glueNumber T U).symm (.inr (.inr ⟨c, hc⟩))

variable {T U} {h : T.Matches U}

section Relabel

variable {T' U' : MarkedCode N}

/-- The crossings of one glued code in another, from a map of the crossings of the codes. -/
noncomputable def relabel (ψ : GlueCrossing T' U' → GlueCrossing T U)
    (y : Fin (Fintype.card (GlueCrossing T' U'))) : Fin (Fintype.card (GlueCrossing T U)) :=
  (glueNumber T U).symm (ψ (glueNumber T' U' y))

variable {ψ : GlueCrossing T' U' → GlueCrossing T U} {φ : GlueDart T' U' → GlueDart T U}
  (hsplit : ∀ y i, glueSplit T U (ψ y, i) = φ (glueSplit T' U' (y, i)))

include hsplit in
/-- The darts of one glued code in another. -/
theorem glueEquiv_relabel (d : Fin (Fintype.card (GlueCrossing T' U')) × ZMod 4) :
    glueEquiv T U (relabel ψ d.1, d.2) = φ (glueEquiv T' U' d) := by
  obtain ⟨y, i⟩ := d
  show glueSplit T U (glueNumber T U (relabel ψ y), i) = φ (glueSplit T' U' (glueNumber T' U' y, i))
  rw [relabel, Equiv.apply_symm_apply, hsplit]

end Relabel

/-- The arcs of the glued code on the darts of the two codes. -/
theorem glueEquiv_glueEdge (x : Fin (Fintype.card (GlueCrossing T U)) × ZMod 4) :
    glueEquiv T U (glueEdge T U x) = glueArc T U (glueEquiv T U x) :=
  (glueEquiv T U).apply_symm_apply _

/-- **Gluing commutes with switching inside.** -/
theorem isoCarrying_glue_switchAt_left {c : T.code.Crossing} (hc : T.OnSide true c) :
    PD.IsoCarrying ((T.switchAt c hc.1).glue U (h.switchAt_left c hc.1)).code
      (switched (T.glue U h).diagram (T.leftCrossing U h c hc)).1
      ((T.switchAt c hc.1).glue U (h.switchAt_left c hc.1)).ori.out
      (switched (T.glue U h).diagram (T.leftCrossing U h c hc)).2.out := by
  let e : Fin (Fintype.card (GlueCrossing (T.switchAt c hc.1) U)) ≃
      Fin (Fintype.card (GlueCrossing T U)) :=
    (glueNumber (T.switchAt c hc.1) U).trans (glueNumber T U).symm
  have hE : ∀ d, glueEquiv T U (e d.1, d.2) = glueEquiv (T.switchAt c hc.1) U d :=
    glueEquiv_relabel (T := T) (U := U) (T' := T.switchAt c hc.1) (U' := U) (ψ := fun w => w)
      (φ := fun w => w) fun y i => by rcases y with x | p | x <;> rfl
  refine ⟨rfl, e, fun _ => 0, fun y i => ?_, fun y i => ?_, fun y i => ?_⟩ <;>
    simp only [add_zero]
  · refine (glueEquiv T U).injective ?_
    refine (glueEquiv_glueEdge _).trans ?_
    refine ((congrArg (glueArc T U) (hE (y, i))).trans ?_).trans (hE _).symm
    refine Eq.trans ?_ (glueEquiv_glueEdge (y, i)).symm
    rcases glueEquiv (T.switchAt c hc.1) U (y, i) with d | d <;> rfl
  · obtain ⟨w, rfl⟩ := (glueNumber (T.switchAt c hc.1) U).symm.surjective y
    have he : e ((glueNumber (T.switchAt c hc.1) U).symm w) = (glueNumber T U).symm w :=
      congrArg (glueNumber T U).symm ((glueNumber (T.switchAt c hc.1) U).apply_symm_apply w)
    have hw : ∀ v : GlueCrossing T U, (e ((glueNumber (T.switchAt c hc.1) U).symm w) =
        (glueNumber T U).symm v ↔ w = v) := fun v => by
      rw [he]; exact (glueNumber T U).symm.apply_eq_iff_eq
    have hov : glueEquiv T U (e ((glueNumber (T.switchAt c hc.1) U).symm w), i) = glueSplit T U
        (w, i) := by
      rw [he]
      exact congrArg (fun v => glueSplit T U (v, i)) ((glueNumber T U).apply_symm_apply w)
    have hov' : glueEquiv (T.switchAt c hc.1) U ((glueNumber
        (T.switchAt c hc.1) U).symm w, i) = glueSplit (T.switchAt c hc.1) U (w, i) := by
      simp [glueEquiv]
    rcases w with x | p | x
    · by_cases hx : x.1 = c
      · refine (if_pos ((hw _).2 (congrArg Sum.inl (Subtype.ext hx)))).trans ?_
        show (!glueOver T U (glueEquiv T U _)) = glueOver (T.switchAt c hc.1) U (glueEquiv
            (T.switchAt c hc.1) U _)
        refine (congrArg (fun s => !glueOver T U s) hov).trans (Eq.trans ?_ (congrArg (glueOver
            (T.switchAt c hc.1) U) hov').symm)
        simp [glueSplit, glueOver, hx]
      · refine (if_neg fun e' => hx (congrArg Subtype.val (Sum.inl.inj ((hw _).1 e')))).trans ?_
        show glueOver T U (glueEquiv T U _) = glueOver (T.switchAt c hc.1) U (glueEquiv
            (T.switchAt c hc.1) U _)
        refine (congrArg (glueOver T U) hov).trans (Eq.trans ?_ (congrArg (glueOver
            (T.switchAt c hc.1) U) hov').symm)
        simp [glueSplit, glueOver, hx]
    · refine (if_neg fun e' => Sum.inr_ne_inl ((hw _).1 e')).trans ?_
      have hp : T.mark p ≠ c := fun e' => hc.1 ⟨p, e'⟩
      show glueOver T U (glueEquiv T U _) = glueOver (T.switchAt c hc.1) U (glueEquiv
          (T.switchAt c hc.1) U _)
      refine (congrArg (glueOver T U) hov).trans (Eq.trans ?_ (congrArg (glueOver
          (T.switchAt c hc.1) U) hov').symm)
      by_cases hi : i = 2 <;> simp [glueSplit, glueOver, hi, hp]
    · refine (if_neg fun e' => Sum.inr_ne_inl ((hw _).1 e')).trans ?_
      show glueOver T U (glueEquiv T U _) = glueOver (T.switchAt c hc.1) U (glueEquiv
          (T.switchAt c hc.1) U _)
      refine (congrArg (glueOver T U) hov).trans (Eq.trans ?_ (congrArg (glueOver
          (T.switchAt c hc.1) U) hov').symm)
      simp [glueSplit, glueOver]
  · show glueOut T U (glueEquiv T U (e y, i)) =
      glueOut (T.switchAt c hc.1) U (glueEquiv (T.switchAt c hc.1) U (y, i))
    rw [show glueEquiv T U (e y, i) = _ from hE (y, i)]
    rcases glueEquiv (T.switchAt c hc.1) U (y, i) with d | d <;> rfl

/-- **Gluing commutes with switching outside.** -/
theorem isoCarrying_glue_switchAt_right {c : U.code.Crossing} (hc : U.OnSide false c) :
    PD.IsoCarrying (T.glue (U.switchAt c hc.1) (h.switchAt_right c hc.1)).code
      (switched (T.glue U h).diagram (T.rightCrossing U h c hc)).1
      (T.glue (U.switchAt c hc.1) (h.switchAt_right c hc.1)).ori.out
      (switched (T.glue U h).diagram (T.rightCrossing U h c hc)).2.out := by
  let e : Fin (Fintype.card (GlueCrossing T (U.switchAt c hc.1))) ≃
      Fin (Fintype.card (GlueCrossing T U)) :=
    (glueNumber T (U.switchAt c hc.1)).trans (glueNumber T U).symm
  have hE : ∀ d, glueEquiv T U (e d.1, d.2) = glueEquiv T (U.switchAt c hc.1) d :=
    glueEquiv_relabel (T := T) (U := U) (T' := T) (U' := U.switchAt c hc.1) (ψ := fun w => w)
      (φ := fun w => w) fun y i => by rcases y with x | p | x <;> rfl
  refine ⟨rfl, e, fun _ => 0, fun y i => ?_, fun y i => ?_, fun y i => ?_⟩ <;>
    simp only [add_zero]
  · refine (glueEquiv T U).injective ?_
    refine (glueEquiv_glueEdge _).trans ?_
    refine ((congrArg (glueArc T U) (hE (y, i))).trans ?_).trans (hE _).symm
    refine Eq.trans ?_ (glueEquiv_glueEdge (y, i)).symm
    rcases glueEquiv T (U.switchAt c hc.1) (y, i) with d | d <;> rfl
  · obtain ⟨w, rfl⟩ := (glueNumber T (U.switchAt c hc.1)).symm.surjective y
    have he : e ((glueNumber T (U.switchAt c hc.1)).symm w) = (glueNumber T U).symm w :=
      congrArg (glueNumber T U).symm ((glueNumber T (U.switchAt c hc.1)).apply_symm_apply w)
    have hw : ∀ v : GlueCrossing T U, (e ((glueNumber T (U.switchAt c hc.1)).symm w) =
        (glueNumber T U).symm v ↔ w = v) := fun v => by
      rw [he]; exact (glueNumber T U).symm.apply_eq_iff_eq
    have hov : glueEquiv T U (e ((glueNumber T (U.switchAt c hc.1)).symm w), i) = glueSplit T U
        (w, i) := by
      rw [he]
      exact congrArg (fun v => glueSplit T U (v, i)) ((glueNumber T U).apply_symm_apply w)
    have hov' : glueEquiv T (U.switchAt c hc.1) ((glueNumber T
        (U.switchAt c hc.1)).symm w, i) = glueSplit T (U.switchAt c hc.1) (w, i) := by
      simp [glueEquiv]
    rcases w with x | p | x
    · refine (if_neg fun e' => Sum.inl_ne_inr ((hw _).1 e')).trans ?_
      show glueOver T U (glueEquiv T U _) = glueOver T (U.switchAt c hc.1) (glueEquiv T
          (U.switchAt c hc.1) _)
      refine (congrArg (glueOver T U) hov).trans (Eq.trans ?_ (congrArg (glueOver T
          (U.switchAt c hc.1)) hov').symm)
      simp [glueSplit, glueOver]
    · refine (if_neg fun e' => Sum.inl_ne_inr (Sum.inr.inj ((hw _).1 e'))).trans ?_
      have hp : U.mark p ≠ c := fun e' => hc.1 ⟨p, e'⟩
      show glueOver T U (glueEquiv T U _) = glueOver T (U.switchAt c hc.1) (glueEquiv T
          (U.switchAt c hc.1) _)
      refine (congrArg (glueOver T U) hov).trans (Eq.trans ?_ (congrArg (glueOver T
          (U.switchAt c hc.1)) hov').symm)
      by_cases hi : i = 2 <;> simp [glueSplit, glueOver, hi, hp]
    · by_cases hx : x.1 = c
      · refine (if_pos ((hw _).2 (congrArg (fun z => Sum.inr (Sum.inr z))
          (Subtype.ext hx)))).trans ?_
        show (!glueOver T U (glueEquiv T U _)) = glueOver T (U.switchAt c hc.1) (glueEquiv T
            (U.switchAt c hc.1) _)
        refine (congrArg (fun s => !glueOver T U s) hov).trans (Eq.trans ?_ (congrArg (glueOver T
            (U.switchAt c hc.1)) hov').symm)
        simp [glueSplit, glueOver, hx]
      · refine (if_neg fun e' => hx (congrArg Subtype.val
          (Sum.inr.inj (Sum.inr.inj ((hw _).1 e'))))).trans ?_
        show glueOver T U (glueEquiv T U _) = glueOver T (U.switchAt c hc.1) (glueEquiv T
            (U.switchAt c hc.1) _)
        refine (congrArg (glueOver T U) hov).trans (Eq.trans ?_ (congrArg (glueOver T
            (U.switchAt c hc.1)) hov').symm)
        simp [glueSplit, glueOver, hx]
  · show glueOut T U (glueEquiv T U (e y, i)) =
      glueOut T (U.switchAt c hc.1) (glueEquiv T (U.switchAt c hc.1) (y, i))
    rw [show glueEquiv T U (e y, i) = _ from hE (y, i)]
    rcases glueEquiv T (U.switchAt c hc.1) (y, i) with d | d <;> rfl

/-- The directions at the two darts that decide the smoothing. -/
theorem orientedState_glue_left {c : T.code.Crossing} (hc : T.OnSide true c) :
    (T.glue U h).code.orientedState (T.glue U h).ori (T.leftCrossing U h c hc) =
      T.code.orientedState T.ori c := by
  rw [PD.orientedState_apply, PD.orientedState_apply]
  simp [glue, gluePD, glueOri, leftCrossing, glueEquiv, glueSplit, glueOut, glueOver, PD.oddOver]

/-- The directions at the two darts that decide the smoothing. -/
theorem orientedState_glue_right {c : U.code.Crossing} (hc : U.OnSide false c) :
    (T.glue U h).code.orientedState (T.glue U h).ori (T.rightCrossing U h c hc) =
      U.code.orientedState U.ori c := by
  rw [PD.orientedState_apply, PD.orientedState_apply]
  simp [glue, gluePD, glueOri, rightCrossing, glueEquiv, glueSplit, glueOut, glueOver, PD.oddOver]

/-- An unmarked crossing of a smoothing comes from one. -/
theorem isMarked_smoothAt_iff {c : T.code.Crossing} (hc : ¬ T.IsMarked c)
    (x : (T.smoothAt c hc).code.Crossing) :
    (T.smoothAt c hc).IsMarked x ↔ T.IsMarked (PD.skip c x) := by
  refine exists_congr fun p => ⟨fun e => ?_, fun e => PD.skip_injective c ?_⟩
  · rw [← e, PD.skip_unskip]
  · rw [PD.skip_unskip, e]

/-- The sides after a smoothing. -/
theorem onSide_smoothAt_iff {c : T.code.Crossing} (hc : ¬ T.IsMarked c) (b : Bool)
    (x : (T.smoothAt c hc).code.Crossing) :
    (T.smoothAt c hc).OnSide b x ↔ T.OnSide b (PD.skip c x) :=
  and_congr (not_congr (T.isMarked_smoothAt_iff hc x)) Iff.rfl

/-- The region of a dart after a smoothing. -/
theorem region_smoothAt {c : T.code.Crossing} (hc : ¬ T.IsMarked c)
    (x : (T.smoothAt c hc).code.Dart) :
    (T.smoothAt c hc).region x =
      T.region (T.code.resolveDart c (T.code.orientedState T.ori c) x) := by
  by_cases hy : T.IsMarked (PD.skip c x.1)
  · exact (if_pos ((T.isMarked_smoothAt_iff hc x.1).2 hy)).trans (if_pos hy).symm
  · exact (if_neg (fun e => hy ((T.isMarked_smoothAt_iff hc x.1).1 e))).trans (if_neg hy).symm

/-- Reading the dart of a smoothing in the glued code. -/
theorem glueEquiv_symm_inl (d : {d : T.code.Dart // T.region d ≠ some false}) :
    (glueEquiv T U).symm (.inl d) = glueInner T U d.1 d.2 :=
  rfl

/-- An outside dart of the glued code is not at an inside crossing. -/
theorem glueOuter_fst_ne {c : T.code.Crossing} (hc : T.OnSide true c) (d : U.code.Dart)
    (hd : U.region d = some false) :
    (glueOuter T U d hd).1 ≠ T.leftCrossing U h c hc := by
  rcases U.outer_cases hd with hs | ⟨p, rfl⟩
  · simp [glueOuter_of_onSide T U hs, leftCrossing]
  · simp [glueOuter_mark, leftCrossing]

/-- An inside dart of the glued code is not at an outside crossing. -/
theorem glueInner_fst_ne {c : U.code.Crossing} (hc : U.OnSide false c) (d : T.code.Dart)
    (hd : T.region d ≠ some false) :
    (glueInner T U d hd).1 ≠ T.rightCrossing U h c hc := by
  rcases T.inner_cases hd with hs | ⟨p, -, hp⟩
  · simp [glueInner_of_onSide T U hs, rightCrossing]
  · obtain ⟨x, i⟩ := d
    obtain ⟨rfl, -⟩ := Prod.mk.inj hp
    simp [glueInner_mark, rightCrossing]

/-- **Gluing commutes with smoothing inside.** -/
theorem isoCarrying_glue_smoothAt_left {c : T.code.Crossing} (hc : T.OnSide true c) :
    PD.IsoCarrying ((T.smoothAt c hc.1).glue U (h.smoothAt_left c hc.1)).code
      (smoothed (T.glue U h).diagram (T.leftCrossing U h c hc)).1
      ((T.smoothAt c hc.1).glue U (h.smoothAt_left c hc.1)).ori.out
      (smoothed (T.glue U h).diagram (T.leftCrossing U h c hc)).2.out := by
  let T' := T.smoothAt c hc.1
  let G := (T.glue U h).code
  let lc : G.Crossing := T.leftCrossing U h c hc
  let b := T.code.orientedState T.ori c
  have hb : G.orientedState (T.glue U h).ori lc = b := orientedState_glue_left hc
  let ψ : GlueCrossing T' U → GlueCrossing T U :=
    Sum.map (fun x => ⟨PD.skip c x.1, (T.onSide_smoothAt_iff hc.1 true x.1).1 x.2⟩) id
  let φ : GlueDart T' U → GlueDart T U :=
    Sum.map (fun d => ⟨T.code.resolveDart c b d.1, by rw [← T.region_smoothAt hc.1]; exact d.2⟩) id
  have hψ : ∀ y i, glueSplit T U (ψ y, i) = φ (glueSplit T' U (y, i)) := by
    rintro (x | p | x) i
    · rfl
    · by_cases hi : i = 2 <;> simp [ψ, φ, T', glueSplit, hi, PD.resolveDart, PD.skip_unskip]
    · rfl
  have hne : ∀ y, relabel ψ y ≠ lc := fun y e => by
    have := (glueNumber T U).symm.injective e
    revert this
    rcases glueNumber T' U y with x | w
    · simp only [ψ, Sum.map_inl, Sum.inl.injEq, Subtype.mk.injEq]
      exact PD.skip_ne c x.1
    · simp [ψ]
  have hb' : Function.Bijective fun y => (PD.unskip lc (relabel ψ y) (hne y)) := by
    refine ⟨fun y y' e => ?_, fun z => ?_⟩
    · have e' := congrArg (PD.skip lc) e
      erw [PD.skip_unskip, PD.skip_unskip] at e'
      have e' := (glueNumber T U).symm.injective e'
      refine (glueNumber T' U).injective ?_
      revert e'
      rcases glueNumber T' U y with x | w <;> rcases glueNumber T' U y' with x' | w' <;>
        simp [ψ, Subtype.ext_iff]
      exact fun e => PD.skip_injective c e
    · obtain ⟨w, hw⟩ := (glueNumber T U).symm.surjective (PD.skip lc z)
      have hwc : w ≠ .inl ⟨c, hc⟩ := fun e => PD.skip_ne lc z (hw.symm.trans (e ▸ rfl))
      obtain ⟨v, rfl⟩ : ∃ v, ψ v = w := by
        rcases w with ⟨x, hx⟩ | w
        · have hxc : x ≠ c := fun e => hwc (by subst e; rfl)
          refine ⟨.inl ⟨PD.unskip c x hxc, (T.onSide_smoothAt_iff hc.1 true _).2 ?_⟩, ?_⟩
          · rw [PD.skip_unskip]; exact hx
          · simp [ψ, PD.skip_unskip]
        · exact ⟨.inr w, rfl⟩
      refine ⟨(glueNumber T' U).symm v, PD.skip_injective lc ?_⟩
      refine (PD.skip_unskip lc _ _).trans ?_
      simp only [relabel, Equiv.apply_symm_apply]
      exact hw
  let e := Equiv.ofBijective _ hb'
  have he : ∀ y i, G.resolveDart lc (G.orientedState (T.glue U h).ori lc) (e y, i) =
      (relabel ψ y, i) :=
    fun y i => Prod.ext (PD.skip_unskip lc _ (hne y)) rfl
  have hfst : ∀ (d : T.code.Dart) (hd : T.region d ≠ some false),
      (glueInner T U d hd).1 = lc ↔ d.1 = c := by
    intro d hd
    rcases T.inner_cases hd with hs | ⟨p, -, hp⟩
    · simp [lc, glueInner_of_onSide T U hs, leftCrossing]
    · obtain ⟨x, i⟩ := d
      obtain ⟨rfl, -⟩ := Prod.mk.inj hp
      simp only [lc, glueInner_mark, leftCrossing, Equiv.apply_eq_iff_eq, reduceCtorEq, false_iff]
      exact fun e' => hc.1 ⟨p, e'⟩
  have hcR : ∀ d : T.code.Dart, d.1 = c → T.region d ≠ some false := fun d hd => by
    rw [T.region_of_onSide (d := d) (b := true) (by rw [hd]; exact hc)]; simp
  have hat : ∀ i, glueInner T U (c, i) (hcR _ rfl) = (lc, i) := fun i =>
    glueInner_of_onSide T U (d := (c, i)) hc _
  have hsm : ∀ d (hd : d.1 = c),
      glueInner T U (T.code.smooth (fun _ => b) d) (hcR _ ((T.code.smooth_fst _ d).trans hd)) =
        G.smooth (fun _ => b) (glueInner T U d (hcR d hd)) := by
    rintro ⟨x, i⟩ (hx : x = c)
    subst x
    have hov : G.isOver (lc, i) = T.code.isOver (c, i) := by
      show glueOver T U (glueEquiv T U _) = _
      rw [← hat, glueInner, Equiv.apply_symm_apply]
      rfl
    simp only [PD.smooth, hat, hov]
    split_ifs <;> exact hat _
  have hedge : ∀ d, T.region d ≠ some false → T.region (T.code.edge d) ≠ some false :=
    fun d hd => by rwa [T.region_edge]
  refine ⟨?_, e, fun _ => 0, fun y i => ?_, fun y i => ?_, fun y i => ?_⟩ <;>
    (try simp only [add_zero])
  · show T.code.loops + T.code.resolveLoops c b + U.code.loops =
      T.code.loops + U.code.loops + G.resolveLoops lc (G.orientedState (T.glue U h).ori lc)
    rw [hb, resolveLoops_map (D := T.code) (D' := G) (c := c) (c' := lc) (b := b)
      (fun d hd => glueInner T U d hd) hedge
      (fun d hd => (glueEdge_inner T U d hd).symm) hcR hfst hsm
      (fun _ _ _ _ e => congrArg Subtype.val (Sum.inl.inj ((glueEquiv T U).symm.injective e)))
      (hat 0) (hat 2)]
    ring
  · refine G.resolveDart_injective lc (G.orientedState (T.glue U h).ori lc) ?_
    refine (G.resolveDart_edge _ _ _).trans ?_
    refine (congrArg (G.resolveEdge lc _) (he y i)).trans ?_
    refine Eq.trans ?_ (he _ _).symm
    rw [hb]
    obtain ⟨s, hs⟩ : ∃ s, glueEquiv T' U (y, i) = s := ⟨_, rfl⟩
    have e1 : (relabel ψ y, i) = (glueEquiv T U).symm (φ s) := by
      rw [Equiv.eq_symm_apply, ← hs]
      exact glueEquiv_relabel hψ (y, i)
    have e2 : (relabel ψ (glueEdge T' U (y, i)).1, (glueEdge T' U (y, i)).2) =
        (glueEquiv T U).symm (φ (glueArc T' U s)) := by
      rw [Equiv.eq_symm_apply, ← hs, ← glueEquiv_glueEdge]
      exact glueEquiv_relabel hψ (glueEdge T' U (y, i))
    show G.resolveEdge lc b (relabel ψ y, i) =
      (relabel ψ (glueEdge T' U (y, i)).1, (glueEdge T' U (y, i)).2)
    refine (congrArg (G.resolveEdge lc b) e1).trans (Eq.trans ?_ e2.symm)
    rcases s with d | d
    · have hd : T.region (T.code.resolveDart c b d.1) ≠ some false := by
        rw [← T.region_smoothAt hc.1]; exact d.2
      have hd0 : (T.code.resolveDart c b d.1).1 ≠ c := PD.skip_ne c _
      obtain ⟨h', hh⟩ := resolveEdge_map (D := T.code) (D' := G) (c := c) (c' := lc) (b := b)
        (fun d hd => glueInner T U d hd) hedge
        (fun d hd => (glueEdge_inner T U d hd).symm) hcR hfst hsm _ hd hd0
      refine hh.symm.trans ?_
      simp only [φ, glueArc, Sum.map_inl, glueEquiv_symm_inl]
      congr 1
      exact (T.code.resolveDart_edge c b d.1).symm
    · refine G.resolveEdge_of_ne _ _ _ (glueOuter_fst_ne hc d.1 d.2) ?_ |>.trans ?_
      · show (glueEdge T U (glueOuter T U d.1 d.2)).1 ≠ _
        rw [glueEdge_outer]
        exact glueOuter_fst_ne hc _ _
      · exact glueEdge_outer T U d.1 d.2
  · show G.isOver (PD.skip lc (e y), i) = glueOver T' U (glueEquiv T' U (y, i))
    show glueOver T U (glueEquiv T U _) = _
    refine (congrArg (fun x => glueOver T U (glueEquiv T U x)) (he y i)).trans ?_
    refine (congrArg (glueOver T U) (glueEquiv_relabel hψ (y, i))).trans ?_
    rcases glueEquiv T' U (y, i) with d | d <;> rfl
  · refine (out_smoothed (T.glue U h).diagram lc _).trans ?_
    show glueOut T U (glueEquiv T U (G.resolveDart lc _ (e y, i))) =
      glueOut T' U (glueEquiv T' U (y, i))
    refine (congrArg (fun x => glueOut T U (glueEquiv T U x)) (he y i)).trans ?_
    refine (congrArg (glueOut T U) (glueEquiv_relabel hψ (y, i))).trans ?_
    rcases glueEquiv T' U (y, i) with d | d
    · exact (out_smoothed T.diagram c d.1).symm
    · rfl

/-- **Gluing commutes with smoothing outside.** -/
theorem isoCarrying_glue_smoothAt_right {c : U.code.Crossing} (hc : U.OnSide false c) :
    PD.IsoCarrying (T.glue (U.smoothAt c hc.1) (h.smoothAt_right c hc.1)).code
      (smoothed (T.glue U h).diagram (T.rightCrossing U h c hc)).1
      (T.glue (U.smoothAt c hc.1) (h.smoothAt_right c hc.1)).ori.out
      (smoothed (T.glue U h).diagram (T.rightCrossing U h c hc)).2.out := by
  let U' := U.smoothAt c hc.1
  let G := (T.glue U h).code
  let rc : G.Crossing := T.rightCrossing U h c hc
  let b := U.code.orientedState U.ori c
  have hb : G.orientedState (T.glue U h).ori rc = b := orientedState_glue_right hc
  let ψ : GlueCrossing T U' → GlueCrossing T U :=
    Sum.map id (Sum.map id
      fun x => ⟨PD.skip c x.1, (U.onSide_smoothAt_iff hc.1 false x.1).1 x.2⟩)
  let φ : GlueDart T U' → GlueDart T U :=
    Sum.map id fun d => ⟨U.code.resolveDart c b d.1, by rw [← U.region_smoothAt hc.1]; exact d.2⟩
  have hψ : ∀ y i, glueSplit T U (ψ y, i) = φ (glueSplit T U' (y, i)) := by
    rintro (x | p | x) i
    · rfl
    · by_cases hi : i = 2 <;> simp [ψ, φ, U', glueSplit, hi, PD.resolveDart, PD.skip_unskip]
    · rfl
  have hne : ∀ y, relabel ψ y ≠ rc := fun y e => by
    have := (glueNumber T U).symm.injective e
    revert this
    rcases glueNumber T U' y with x | p | x
    · simp [ψ]
    · simp [ψ]
    · simp only [ψ, Sum.map_inr, Sum.inr.injEq, Subtype.mk.injEq]
      exact PD.skip_ne c x.1
  have hb' : Function.Bijective fun y => (PD.unskip rc (relabel ψ y) (hne y)) := by
    refine ⟨fun y y' e => ?_, fun z => ?_⟩
    · have e' := congrArg (PD.skip rc) e
      erw [PD.skip_unskip, PD.skip_unskip] at e'
      have e' := (glueNumber T U).symm.injective e'
      refine (glueNumber T U').injective ?_
      revert e'
      rcases glueNumber T U' y with x | p | x <;> rcases glueNumber T U' y' with x' | p' | x' <;>
        simp [ψ, Subtype.ext_iff]
      exact fun e => PD.skip_injective c e
    · obtain ⟨w, hw⟩ := (glueNumber T U).symm.surjective (PD.skip rc z)
      have hwc : w ≠ .inr (.inr ⟨c, hc⟩) := fun e => PD.skip_ne rc z (hw.symm.trans (e ▸ rfl))
      obtain ⟨v, rfl⟩ : ∃ v, ψ v = w := by
        rcases w with x | p | ⟨x, hx⟩
        · exact ⟨.inl x, rfl⟩
        · exact ⟨.inr (.inl p), rfl⟩
        · have hxc : x ≠ c := fun e => hwc (by subst e; rfl)
          refine ⟨.inr (.inr ⟨PD.unskip c x hxc, (U.onSide_smoothAt_iff hc.1 false _).2 ?_⟩), ?_⟩
          · rw [PD.skip_unskip]; exact hx
          · simp [ψ, PD.skip_unskip]
      refine ⟨(glueNumber T U').symm v, PD.skip_injective rc ?_⟩
      refine (PD.skip_unskip rc _ _).trans ?_
      simp only [relabel, Equiv.apply_symm_apply]
      exact hw
  let e := Equiv.ofBijective _ hb'
  have he : ∀ y i, G.resolveDart rc (G.orientedState (T.glue U h).ori rc) (e y, i) =
      (relabel ψ y, i) :=
    fun y i => Prod.ext (PD.skip_unskip rc _ (hne y)) rfl
  have hfst : ∀ (d : U.code.Dart) (hd : U.region d = some false),
      (glueOuter T U d hd).1 = rc ↔ d.1 = c := by
    intro d hd
    rcases U.outer_cases hd with hs | ⟨p, rfl⟩
    · simp [rc, glueOuter_of_onSide T U hs, rightCrossing]
    · simp only [rc, glueOuter_mark, rightCrossing, Equiv.apply_eq_iff_eq, Sum.inr.injEq,
        reduceCtorEq, false_iff]
      exact fun e' => hc.1 ⟨p, e'⟩
  have hcR : ∀ d : U.code.Dart, d.1 = c → U.region d = some false := fun d hd =>
    U.region_of_onSide (d := d) (b := false) (by rw [hd]; exact hc)
  have hat : ∀ i, glueOuter T U (c, i) (hcR _ rfl) = (rc, i) := fun i =>
    glueOuter_of_onSide T U (d := (c, i)) hc _
  have hsm : ∀ d (hd : d.1 = c),
      glueOuter T U (U.code.smooth (fun _ => b) d) (hcR _ ((U.code.smooth_fst _ d).trans hd)) =
        G.smooth (fun _ => b) (glueOuter T U d (hcR d hd)) := by
    rintro ⟨x, i⟩ (hx : x = c)
    subst x
    have hov : G.isOver (rc, i) = U.code.isOver (c, i) := by
      show glueOver T U (glueEquiv T U _) = _
      rw [← hat, glueOuter, Equiv.apply_symm_apply]
      rfl
    simp only [PD.smooth, hat, hov]
    split_ifs <;> exact hat _
  have hedge : ∀ d, U.region d = some false → U.region (U.code.edge d) = some false :=
    fun d hd => by rwa [U.region_edge]
  refine ⟨?_, e, fun _ => 0, fun y i => ?_, fun y i => ?_, fun y i => ?_⟩ <;>
    (try simp only [add_zero])
  · show T.code.loops + (U.code.loops + U.code.resolveLoops c b) =
      T.code.loops + U.code.loops + G.resolveLoops rc (G.orientedState (T.glue U h).ori rc)
    rw [hb, resolveLoops_map (D := U.code) (D' := G) (c := c) (c' := rc) (b := b)
      (fun d hd => glueOuter T U d hd) hedge
      (fun d hd => (glueEdge_outer T U d hd).symm) hcR hfst hsm
      (fun _ _ _ _ e => congrArg Subtype.val (Sum.inr.inj ((glueEquiv T U).symm.injective e)))
      (hat 0) (hat 2)]
    ring
  · refine G.resolveDart_injective rc (G.orientedState (T.glue U h).ori rc) ?_
    refine (G.resolveDart_edge _ _ _).trans ?_
    refine (congrArg (G.resolveEdge rc _) (he y i)).trans ?_
    refine Eq.trans ?_ (he _ _).symm
    rw [hb]
    obtain ⟨s, hs⟩ : ∃ s, glueEquiv T U' (y, i) = s := ⟨_, rfl⟩
    have e1 : (relabel ψ y, i) = (glueEquiv T U).symm (φ s) := by
      rw [Equiv.eq_symm_apply, ← hs]
      exact glueEquiv_relabel hψ (y, i)
    have e2 : (relabel ψ (glueEdge T U' (y, i)).1, (glueEdge T U' (y, i)).2) =
        (glueEquiv T U).symm (φ (glueArc T U' s)) := by
      rw [Equiv.eq_symm_apply, ← hs, ← glueEquiv_glueEdge]
      exact glueEquiv_relabel hψ (glueEdge T U' (y, i))
    show G.resolveEdge rc b (relabel ψ y, i) =
      (relabel ψ (glueEdge T U' (y, i)).1, (glueEdge T U' (y, i)).2)
    refine (congrArg (G.resolveEdge rc b) e1).trans (Eq.trans ?_ e2.symm)
    rcases s with d | d
    · refine G.resolveEdge_of_ne _ _ _ (glueInner_fst_ne hc d.1 d.2) ?_ |>.trans ?_
      · show (glueEdge T U (glueInner T U d.1 d.2)).1 ≠ _
        rw [glueEdge_inner]
        exact glueInner_fst_ne hc _ _
      · exact glueEdge_inner T U d.1 d.2
    · have hd : U.region (U.code.resolveDart c b d.1) = some false := by
        rw [← U.region_smoothAt hc.1]; exact d.2
      have hd0 : (U.code.resolveDart c b d.1).1 ≠ c := PD.skip_ne c _
      obtain ⟨h', hh⟩ := resolveEdge_map (D := U.code) (D' := G) (c := c) (c' := rc) (b := b)
        (fun d hd => glueOuter T U d hd) hedge
        (fun d hd => (glueEdge_outer T U d hd).symm) hcR hfst hsm _ hd hd0
      refine hh.symm.trans ?_
      refine congrArg (glueEquiv T U).symm ?_
      simp only [φ, glueArc, Sum.map_inr]
      exact congrArg Sum.inr (Subtype.ext (U.code.resolveDart_edge c b d.1).symm)
  · show G.isOver (PD.skip rc (e y), i) = glueOver T U' (glueEquiv T U' (y, i))
    show glueOver T U (glueEquiv T U _) = _
    refine (congrArg (fun x => glueOver T U (glueEquiv T U x)) (he y i)).trans ?_
    refine (congrArg (glueOver T U) (glueEquiv_relabel hψ (y, i))).trans ?_
    rcases glueEquiv T U' (y, i) with d | d <;> rfl
  · refine (out_smoothed (T.glue U h).diagram rc _).trans ?_
    show glueOut T U (glueEquiv T U (G.resolveDart rc _ (e y, i))) =
      glueOut T U' (glueEquiv T U' (y, i))
    refine (congrArg (fun x => glueOut T U (glueEquiv T U x)) (he y i)).trans ?_
    refine (congrArg (glueOut T U) (glueEquiv_relabel hψ (y, i))).trans ?_
    rcases glueEquiv T U' (y, i) with d | d
    · rfl
    · exact (out_smoothed U.diagram c d.1).symm

end MarkedCode

end Mutation

end LinkPoly
