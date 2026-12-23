/-
A crossing between two parallel arcs, pushed past a strand that lies over or under both of them.
-/
import Canon.Lemmas.Diagram.InsertCrossing
import Canon.Lemmas.Diagram.LensFlip
import Canon.Lemmas.LinkPoly.DescentInvariance

/-!
# A crossing between parallel arcs pushed past a strand

Two arcs of an oriented diagram are parallel if they run along one face and point the same way.
A crossing put between two parallel arcs keeps the directions.  Its HOMFLY value does not depend
on the ends of the arcs by which they are named, and it does not change when the crossing is
pushed past a strand that crosses both arcs next to the face and lies over both or under both.

## Main definitions

* `Diagram.PD.ParallelArcs`: two parallel arcs.
* `Diagram.PD.insertCrossingOrientation`: the orientation with a crossing between parallel arcs.
* `LinkPoly.Descent.inserted`: the oriented diagram with this crossing.

## Main statements

* `LinkPoly.Descent.homflyValue_inserted_reverse`: the arcs named by their other ends.
* `LinkPoly.Descent.homflyValue_inserted_push`: the push past a strand.
-/

open Equiv

namespace Diagram

namespace PD

/-- The arc leaving the dart `x` and the arc arriving at the dart `y` run along one face and have
the same direction at these two darts. -/
structure ParallelArcs (D : PD) (o : D.Orientation) (x y : D.Dart) : Prop where
  /-- The two darts are different. -/
  ne : x ≠ y
  /-- The two arcs run along one face. -/
  face : ∀ g : D.Dart → ℚ, (∀ d, g (D.rot (D.edge d)) = g d) → g x = g (D.edge y)
  /-- The two strands have the same direction. -/
  out_eq : o.out x = o.out y

namespace ParallelArcs

variable {D : PD} {o : D.Orientation} {x y : D.Dart}

/-- The two arcs do not form one arc. -/
theorem edge_ne (h : D.ParallelArcs o x y) : D.edge x ≠ y := by
  intro e
  have := o.out_edge x
  rw [e, ← h.out_eq] at this
  cases hx : o.out x <;> simp [hx] at this

/-- The arcs named by their other ends are parallel. -/
theorem reverse (h : D.ParallelArcs o x y) : D.ParallelArcs o (D.edge y) (D.edge x) where
  ne e := h.ne (D.edge_edge y ▸ e.symm ▸ (D.edge_edge x).symm)
  face g hg := by rw [D.edge_edge, h.face g hg]
  out_eq := by rw [o.out_edge, o.out_edge, h.out_eq]

/-- Beside a strand that crosses two arcs one after the other, the arcs are parallel on one side
if they point the same way there. -/
theorem of_edge_rot {b c : D.Dart} (hbc : b.1 ≠ c.1) (h₂ : D.edge (D.rot b) = c)
    (hout : o.out (D.rot c) = o.out b) : D.ParallelArcs o (D.rot c) b where
  ne e := have h' : (D.rot c).1 = b.1 := congrArg Prod.fst e; hbc h'.symm
  face g hg := by
    have e1 := hg (D.rot b)
    have e2 := hg (D.edge b)
    rw [h₂] at e1
    rw [D.edge_edge] at e2
    exact e1.trans e2
  out_eq := hout

/-- Beside a strand that crosses two arcs one after the other, the arcs are parallel on the other
side too. -/
theorem across {b c : D.Dart} (hbc : b.1 ≠ c.1) (h₂ : D.edge (D.rot b) = c)
    (hout : o.out (D.rot c) = o.out b) : D.ParallelArcs o (D.opp b) (D.opp (D.rot c)) where
  ne e := have h' : (D.opp b).1 = (D.opp (D.rot c)).1 := congrArg Prod.fst e; hbc h'
  face g hg := by
    have h4 : ∀ i : ZMod 4, i + 1 + 2 + 1 = i := by decide
    have e1 := hg c
    have e2 := hg (D.edge (D.opp (D.rot c)))
    have r1 : D.rot (D.rot b) = D.opp b := Prod.ext rfl (add_assoc b.2 1 1)
    have r2 : D.rot (D.opp (D.rot c)) = c := Prod.ext rfl (h4 c.2)
    rw [← h₂, D.edge_edge, r1, h₂] at e1
    rw [D.edge_edge, r2] at e2
    exact e1.trans e2
  out_eq := by rw [o.out_opp, o.out_opp, hout]

end ParallelArcs

/-- The directions at a crossing between two arcs with the direction `s` at the darts joined to
its darts `0` and `1`. -/
def insertOut (s : Bool) (i : ZMod 4) : Bool := decide (i = 2 ∨ i = 3) == s

/-- An orientation of a diagram, extended to the diagram with a crossing between two parallel
arcs. -/
def insertCrossingOrientation {D : PD} (o : D.Orientation) {x y : D.Dart}
    (h : D.ParallelArcs o x y) (ov : Bool) :
    (D.insertCrossing x y ov h.ne h.face).Orientation where
  out d := Fin.lastCases (motive := fun _ => Bool) (insertOut (o.out x) d.2)
    (fun c => o.out (c, d.2)) d.1
  out_edge d := by
    have hn : D.edge x ≠ y := h.edge_ne
    have hn' : D.edge y ≠ x := fun e => hn (e ▸ D.edge_edge y)
    have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    have hs : ∀ s : Bool, insertOut s 0 = !s ∧ insertOut s 1 = !s ∧ insertOut s 2 = s ∧
        insertOut s 3 = s := by decide
    obtain ⟨s0, s1, s2, s3⟩ := hs (o.out x)
    have L : ∀ d, Fin.lastCases (motive := fun _ => Bool) (insertOut (o.out x) (liftDart d).2)
        (fun c => o.out (c, (liftDart d).2)) (liftDart d).1 = o.out d := fun d =>
      Fin.lastCases_castSucc ..
    rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · rw [L]
      by_cases hdx : d = x
      · subst hdx
        rw [insertCrossing_edge_left, Fin.lastCases_last, s0]
      by_cases hdy : d = y
      · subst hdy
        rw [insertCrossing_edge_right, Fin.lastCases_last, s1, h.out_eq]
      rw [insertCrossing_edge_liftDart D x y ov h.ne h.face hdx hdy]
      split_ifs with h1 h2
      · rw [Fin.lastCases_last, s3, ← h1, o.out_edge]
      · rw [Fin.lastCases_last, s2, h.out_eq, ← h2, o.out_edge]
      · rw [L, o.out_edge]
    · rcases hi i with rfl | rfl | rfl | rfl
      · rw [insertCrossing_edge_last_zero, L, Fin.lastCases_last, s0, Bool.not_not]
      · rw [insertCrossing_edge_last_one, L, Fin.lastCases_last, s1, h.out_eq, Bool.not_not]
      · rw [insertCrossing_edge_last_two, if_neg hn', L, Fin.lastCases_last, s2, o.out_edge,
          h.out_eq]
      · rw [insertCrossing_edge_last_three, if_neg hn, L, Fin.lastCases_last, s3, o.out_edge]
  out_opp d := by
    have key : ∀ (s : Bool) (i : ZMod 4), insertOut s (i + 2) = !insertOut s i := by decide
    rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · simp only [liftDart, PD.opp, Fin.lastCases_castSucc]
      exact o.out_opp d
    · simp only [PD.opp, Fin.lastCases_last]
      exact key _ i
  loopDir := o.loopDir

variable {D : PD} {o : D.Orientation} {x y : D.Dart} (h : D.ParallelArcs o x y) (ov : Bool)

/-- The extended orientation keeps the directions at the old darts. -/
theorem insertCrossingOrientation_out_liftDart (d : D.Dart) :
    (insertCrossingOrientation o h ov).out (liftDart d) = o.out d := by
  simp [insertCrossingOrientation, liftDart]

/-- The extended orientation at the new crossing. -/
theorem insertCrossingOrientation_out_last (i : ZMod 4) :
    (insertCrossingOrientation o h ov).out (Fin.last D.numCrossings, i) =
      insertOut (o.out x) i := by
  simp [insertCrossingOrientation]

end PD

end Diagram

namespace LinkPoly

namespace Descent

open Diagram Diagram.PD

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R}

/-- The oriented diagram with a crossing between two parallel arcs. -/
@[reducible]
def inserted (X : Σ D : PD, D.Orientation) {x y : X.1.Dart} (h : X.1.ParallelArcs X.2 x y)
    (ov : Bool) : Σ D : PD, D.Orientation :=
  ⟨X.1.insertCrossing x y ov h.ne h.face, insertCrossingOrientation X.2 h ov⟩

/-- The diagram with the new crossing depends only on the two darts. -/
theorem inserted_congr (X : Σ D : PD, D.Orientation) {x y x' y' : X.1.Dart}
    (h : X.1.ParallelArcs X.2 x y) (h' : X.1.ParallelArcs X.2 x' y') (ov : Bool) (hx : x = x')
    (hy : y = y') : inserted X h ov = inserted X h' ov := by
  subst hx hy
  rfl

/-- **The arcs named by their other ends.** -/
theorem homflyValue_inserted_reverse (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    (X : Σ D : PD, D.Orientation) {x y : X.1.Dart} (h : X.1.ParallelArcs X.2 x y)
    (h' : X.1.ParallelArcs X.2 (X.1.edge y) (X.1.edge x)) (ov : Bool) :
    homflyValue a z δ (inserted X h ov) = homflyValue a z δ (inserted X h' ov) := by
  obtain ⟨D, o⟩ := X
  dsimp only at x y h h' ⊢
  refine (invariantUpTo hδ _).iso _ _ (PD.isPlanar _) le_rfl ⟨rfl, Equiv.refl _,
    Fin.lastCases (motive := fun _ => ZMod 4) 2 fun _ => 0, ?_, ?_, ?_⟩
  · have key : ∀ d : (D.insertCrossing x y ov h.ne h.face).Dart,
        (D.insertCrossing (D.edge y) (D.edge x) ov h'.ne h'.face).edge
            (d.1, d.2 + Fin.lastCases (motive := fun _ => ZMod 4) 2 (fun _ => 0) d.1) =
          (((D.insertCrossing x y ov h.ne h.face).edge d).1,
            ((D.insertCrossing x y ov h.ne h.face).edge d).2 +
              Fin.lastCases (motive := fun _ => ZMod 4) 2 (fun _ => 0)
                ((D.insertCrossing x y ov h.ne h.face).edge d).1) := by
      have hn : D.edge x ≠ y := h.edge_ne
      have hn' : D.edge y ≠ x := fun e => hn (e ▸ D.edge_edge y)
      have L : ∀ p : D.Dart, ((liftDart p).1, (liftDart p).2 +
          Fin.lastCases (motive := fun _ => ZMod 4) 2 (fun _ => 0) (liftDart p).1) = liftDart p :=
        fun p => by simp [liftDart]
      have Q : ∀ i : ZMod 4, ((Fin.last D.numCrossings, i + Fin.lastCases
          (motive := fun _ => ZMod 4) 2 (fun _ => 0) (Fin.last D.numCrossings)) :
            Fin (D.numCrossings + 1) × ZMod 4) = (Fin.last D.numCrossings, i + 2) :=
        fun i => by simp
      intro d
      rcases exists_liftDart_or_last d with ⟨p, rfl⟩ | ⟨i, rfl⟩
      · rw [L]
        by_cases hpx : p = x
        · subst hpx
          rw [insertCrossing_edge_left, Q,
            insertCrossing_edge_liftDart _ _ _ _ _ _ (fun e => hn' e.symm)
              (fun e => D.edge_ne p e.symm),
            if_neg fun e => h.ne (Function.LeftInverse.injective D.edge_edge e), if_pos rfl]
          rfl
        by_cases hpy : p = y
        · subst hpy
          rw [insertCrossing_edge_right, Q,
            insertCrossing_edge_liftDart _ _ _ _ _ _ (fun e => D.edge_ne p e.symm)
              (fun e => hn e.symm), if_pos rfl]
          rfl
        rw [insertCrossing_edge_liftDart D x y ov h.ne h.face hpx hpy]
        by_cases h1 : D.edge p = x
        · rw [if_pos h1, Q]
          obtain rfl : p = D.edge x := by rw [← h1, D.edge_edge]
          rw [insertCrossing_edge_right]
          rfl
        by_cases h2 : D.edge p = y
        · rw [if_neg h1, if_pos h2, Q]
          obtain rfl : p = D.edge y := by rw [← h2, D.edge_edge]
          rw [insertCrossing_edge_left]
          rfl
        rw [if_neg h1, if_neg h2, L]
        have e1 : p ≠ D.edge y := fun e => h2 (by rw [e, D.edge_edge])
        have e2 : p ≠ D.edge x := fun e => h1 (by rw [e, D.edge_edge])
        rw [insertCrossing_edge_liftDart _ _ _ _ _ _ e1 e2,
          if_neg fun e => hpy (Function.LeftInverse.injective D.edge_edge e),
          if_neg fun e => hpx (Function.LeftInverse.injective D.edge_edge e)]
      · rw [Q]
        have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
        rcases hi i with rfl | rfl | rfl | rfl
        · rw [show (0 : ZMod 4) + 2 = 2 by decide, insertCrossing_edge_last_two,
            insertCrossing_edge_last_zero, L, D.edge_edge, if_neg fun e => hn' e.symm]
        · rw [show (1 : ZMod 4) + 2 = 3 by decide, insertCrossing_edge_last_three,
            insertCrossing_edge_last_one, L, D.edge_edge, if_neg fun e => hn e.symm]
        · rw [show (2 : ZMod 4) + 2 = 0 by decide, insertCrossing_edge_last_zero,
            insertCrossing_edge_last_two, if_neg hn', L]
        · rw [show (3 : ZMod 4) + 2 = 1 by decide, insertCrossing_edge_last_one,
            insertCrossing_edge_last_three, if_neg hn, L]
    exact fun c i => key (c, i)
  · intro c i
    induction c using Fin.lastCases with
    | last =>
      have key : ∀ (i : ZMod 4) (t : Bool), (decide (i + 2 = 1 ∨ i + 2 = 3) == t) =
          (decide (i = 1 ∨ i = 3) == t) := by decide
      simp only [Equiv.refl_apply, Fin.lastCases_last]
      exact key i ov
    | cast c => simp only [Equiv.refl_apply, Fin.lastCases_castSucc, add_zero]
  · intro c i
    induction c using Fin.lastCases with
    | last =>
      have key : ∀ (i : ZMod 4) (s : Bool), insertOut (!s) (i + 2) = insertOut s i := by decide
      simp only [Equiv.refl_apply, Fin.lastCases_last, insertCrossingOrientation_out_last]
      rw [o.out_edge, ← h.out_eq, key]
    | cast c =>
      simp only [Equiv.refl_apply, Fin.lastCases_castSucc, add_zero]
      exact (insertCrossingOrientation_out_liftDart h' ov (c, i)).trans
        (insertCrossingOrientation_out_liftDart h ov (c, i)).symm

/-! ### The push -/

open StateCircles

/-- The identity between exchanges of the twelve darts of the standard triangle behind
`LinkPoly.Descent.homflyValue_inserted_push`. -/
theorem pushModel_key : ∀ z : Fin 3 × ZMod 4,
    triSwap
      ((fun z : Fin 3 × ZMod 4 => if z.1 = 0 then (z.1, z.2 + 2) else exchangeModel z)
        (swap ((1 : Fin 3), (1 : ZMod 4)) (0, 2) (swap ((2 : Fin 3), (2 : ZMod 4)) (0, 1) z))) =
      swap ((2 : Fin 3), (0 : ZMod 4)) (0, 2) (swap ((1 : Fin 3), (3 : ZMod 4)) (0, 1)
        (swap ((0 : Fin 3), (3 : ZMod 4)) (0, 2) (swap ((0 : Fin 3), (0 : ZMod 4)) (0, 1) z))) := by
  decide

/-- **A crossing pushed past a strand.**  Let a strand run from the dart after `b` to the dart `c`
over both or under both of the arcs through `b` and the dart after `c`, which point the same way.
Putting a crossing between the two arcs on one side of the strand or on the other gives one
HOMFLY value. -/
theorem homflyValue_inserted_push (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    (X : Σ D : PD, D.Orientation) {b c : X.1.Dart} (hbc : b.1 ≠ c.1)
    (h₂ : X.1.edge (X.1.rot b) = c) (hov : X.1.isOver b ≠ X.1.isOver c)
    (h : X.1.ParallelArcs X.2 (X.1.rot c) b)
    (h' : X.1.ParallelArcs X.2 (X.1.opp b) (X.1.opp (X.1.rot c))) (ov : Bool) :
    homflyValue a z δ (inserted X h ov) = homflyValue a z δ (inserted X h' ov) := by
  obtain ⟨D, o⟩ := X
  dsimp only at b c hbc h₂ hov h h' ⊢
  set E := D.insertCrossing (D.rot c) b ov h.ne h.face with hE
  set q : ZMod 4 → E.Dart := fun i => (Fin.last D.numCrossings, i) with hq
  have hA : (q 0).1 ≠ (liftDart b).1 := (Fin.castSucc_ne_last b.1).symm
  have hB : (liftDart b).1 ≠ (liftDart c).1 := fun e => hbc (Fin.castSucc_injective _ e)
  have hC : (q 0).1 ≠ (liftDart c).1 := (Fin.castSucc_ne_last c.1).symm
  have t₁ : E.edge (E.rot (q 0)) = liftDart b := insertCrossing_edge_last_one ..
  have t₃ : E.edge (E.rot (liftDart c)) = q 0 := insertCrossing_edge_left ..
  have t₂ : E.edge (E.rot (liftDart b)) = liftDart c := by
    change E.edge (liftDart (D.rot b)) = _
    have nb : ∀ k : D.Dart, k.1 = c.1 → k ≠ b ∧ k ≠ D.rot b := fun k hk =>
      ⟨fun e => hbc ((congrArg Prod.fst e).symm.trans hk), fun e =>
        hbc ((congrArg Prod.fst e : k.1 = (D.rot b).1).symm.trans hk)⟩
    have one : ∀ i : ZMod 4, i + 1 ≠ i := by decide
    have nr : D.rot b ≠ b := fun e => one b.2 (congrArg Prod.snd e)
    have nc : D.rot c ≠ c := fun e => one c.2 (congrArg Prod.snd e)
    rw [insertCrossing_edge_liftDart D _ _ ov h.ne h.face (nb (D.rot c) rfl).2.symm nr, h₂,
      if_neg nc.symm, if_neg (nb c rfl).1]
  have hleg : ¬ (E.isOver (q 0) = E.isOver (liftDart b) ∧
      E.isOver (liftDart b) = E.isOver (liftDart c)) := by
    rintro ⟨-, e⟩
    rw [insertCrossing_isOver_liftDart, insertCrossing_isOver_liftDart] at e
    exact hov e
  rw [(invariantUpTo hδ _).flip (inserted ⟨D, o⟩ h ov) (PD.isPlanar _) le_rfl (q 0) (liftDart b)
    (liftDart c) t₁ t₂ t₃ hA hB hC hleg]
  refine ((invariantUpTo hδ _).iso (inserted ⟨D, o⟩ h' ov) _ (PD.isPlanar _) le_rfl ?_).symm
  let φ : E.Dart → E.Dart := fun d => (swap b.1.castSucc c.1.castSucc d.1,
    d.2 + Fin.lastCases (motive := fun _ => ZMod 4) 2 (cornerShift D b c) d.1)
  have φl : ∀ i, φ (q i) = q (i + 2) := fun i => by
    simp [φ, hq, swap_apply_of_ne_of_ne (Fin.castSucc_ne_last b.1).symm
      (Fin.castSucc_ne_last c.1).symm]
  have φd : ∀ d, φ (liftDart d) = liftDart (cornerExchange D b c d) := fun d => by
    simp [φ, liftDart, cornerExchange, (Fin.castSucc_injective _).swap_apply]
  obtain ⟨μ, hμd⟩ : ∃ μ, μ = triDart E (q 0) (liftDart b) (liftDart c) := ⟨_, rfl⟩
  have hμ : Function.Injective μ := hμd ▸ triDart_injective hA hB hC
  have μ0 : ∀ t, μ (0, t) = q (t + 1) := fun t => by
    subst hμd
    exact Prod.ext rfl (show t + 0 + 1 = t + 1 by ring)
  have μ1 : ∀ t, μ (1, t) = liftDart (b.1, t + b.2 + 1) := fun _ => by subst hμd; rfl
  have μ2 : ∀ t, μ (2, t) = liftDart (c.1, t + c.2 + 1) := fun _ => by subst hμd; rfl
  have φμ : ∀ z, φ (μ z) = μ (if z.1 = 0 then (z.1, z.2 + 2) else exchangeModel z) := by
    rintro ⟨m, t⟩
    fin_cases m
    · change φ (μ (0, t)) = μ (0, t + 2)
      rw [μ0, μ0, φl, show t + 1 + 2 = t + 2 + 1 by ring]
    · change φ (μ (1, t)) = μ (2, t + 1)
      rw [μ1, μ2, φd, cornerExchange_left]
      exact congrArg liftDart (Prod.ext rfl (by ring))
    · change φ (μ (2, t)) = μ (1, t - 1)
      rw [μ1, μ2, φd, cornerExchange_right hbc]
      exact congrArg liftDart (Prod.ext rfl (by ring))
  have hτ : ∀ z, (E.trianglePerm (q 0) (liftDart b) (liftDart c)).symm (μ z) = μ (triSwap z) :=
    fun z => by rw [hμd, Equiv.symm_apply_eq, trianglePerm_triDart hA hB hC, triSwap_invol]
  have cd : ∀ i : ZMod 4, i + 2 = 1 + i + 1 ∧ i = 3 + i + 1 ∧ i + 1 = 0 + i + 1 ∧
      i + 1 + 2 = 2 + i + 1 := by decide
  have du : liftDart (D.opp b) = μ (1, 1) :=
    (congrArg liftDart (Prod.ext rfl (cd b.2).1 : D.opp b = (b.1, 1 + b.2 + 1))).trans (μ1 1).symm
  have db : liftDart b = μ (1, 3) :=
    (congrArg liftDart (Prod.ext rfl (cd b.2).2.1 : b = (b.1, 3 + b.2 + 1))).trans (μ1 3).symm
  have dc : liftDart (D.rot c) = μ (2, 0) :=
    (congrArg liftDart (Prod.ext rfl (cd c.2).2.2.1 : D.rot c = (c.1, 0 + c.2 + 1))).trans
      (μ2 0).symm
  have dv : liftDart (D.opp (D.rot c)) = μ (2, 2) :=
    (congrArg liftDart
      (Prod.ext rfl (cd c.2).2.2.2 : D.opp (D.rot c) = (c.1, 2 + c.2 + 1))).trans (μ2 2).symm
  have d0 : q 0 = μ (0, 3) := (congrArg q (by decide)).trans (μ0 3).symm
  have d1 : q 1 = μ (0, 0) := (congrArg q (by decide)).trans (μ0 0).symm
  have d2 : q 2 = μ (0, 1) := (congrArg q (by decide)).trans (μ0 1).symm
  have d3 : q 3 = μ (0, 2) := (congrArg q (by decide)).trans (μ0 2).symm
  -- the relabelling is, between the exchanges of darts, the exchange of the two smoothing arcs
  have K : ∀ w, (E.trianglePerm (q 0) (liftDart b) (liftDart c)).symm
      (φ (swap (liftDart (D.opp b)) (q 3) (swap (liftDart (D.opp (D.rot c))) (q 2) w))) =
      swap (liftDart (D.rot c)) (q 3) (swap (liftDart b) (q 2)
        (swap (q 0) (q 3) (swap (q 1) (q 2) w))) := by
    intro w
    have hT : ∀ p, p ∉ Set.range μ →
        (E.trianglePerm (q 0) (liftDart b) (liftDart c)).symm p = p := fun p hp =>
      (Equiv.symm_apply_eq _).2 (trianglePerm_of_notMem _ (hμd ▸ hp)).symm
    generalize (E.trianglePerm (q 0) (liftDart b) (liftDart c)).symm = T at hτ hT ⊢
    rw [du, db, dc, dv, d0, d1, d2, d3]
    by_cases hw : w ∈ Set.range μ
    · obtain ⟨p, rfl⟩ := hw
      rw [hμ.swap_apply, hμ.swap_apply, φμ, hτ]
      simp only [hμ.swap_apply]
      exact congrArg μ (pushModel_key p)
    · have hsw : ∀ p p', swap (μ p) (μ p') w = w := fun p p' =>
        swap_apply_of_ne_of_ne (fun e => hw ⟨p, e.symm⟩) (fun e => hw ⟨p', e.symm⟩)
      have hfst := mem_range_triDart.not.1 (hμd ▸ hw)
      push Not at hfst
      obtain ⟨p, rfl⟩ : ∃ p, liftDart p = w := by
        rcases exists_liftDart_or_last w with ⟨p, rfl⟩ | ⟨i, rfl⟩
        · exact ⟨p, rfl⟩
        · exact absurd rfl hfst.1
      simp only [hsw, φd]
      rw [cornerExchange_of_ne (fun e => hfst.2.1 (congrArg Fin.castSucc e))
          fun e => hfst.2.2 (congrArg Fin.castSucc e), hT _ hw]
  have hBB := insBase_insBase D.edge_edge
  have c03 : ∀ w, insBase D.edge (swap (q 0) (q 3) (swap (q 1) (q 2) w)) =
      swap (q 0) (q 3) (swap (q 1) (q 2) (insBase D.edge w)) := by
    intro w
    have p03 : insBase D.edge (q 0) = q 3 := insBase_last D.edge 0
    have p12 : insBase D.edge (q 1) = q 2 := insBase_last D.edge 1
    rw [apply_swap_comm_of_apply_eq hBB p03, apply_swap_comm_of_apply_eq hBB p12]
  refine ⟨rfl, swap b.1.castSucc c.1.castSucc,
    Fin.lastCases (motive := fun _ => ZMod 4) 2 (cornerShift D b c), fun x i => ?_, fun x i => ?_,
    fun x i => ?_⟩
  · change (E.flipTriangle _ _ _).edge (φ (x, i)) =
      φ ((D.insertCrossing (D.opp b) (D.opp (D.rot c)) ov h'.ne h'.face).edge (x, i))
    rw [flipTriangle_edge hA hB hC t₁ t₂ t₃, ← (Equiv.eq_symm_apply _)]
    change insEdge D.edge (D.rot c) b _ = (E.trianglePerm _ _ _).symm
      (φ (insEdge D.edge (D.opp b) (D.opp (D.rot c)) (x, i)))
    unfold insEdge rewire
    obtain ⟨w, hw⟩ : ∃ w, swap (liftDart (D.opp (D.rot c))) (q 2)
        (swap (liftDart (D.opp b)) (q 3) (x, i)) = w := ⟨_, rfl⟩
    have hx : ((x, i) : E.Dart) =
        swap (liftDart (D.opp b)) (q 3) (swap (liftDart (D.opp (D.rot c))) (q 2) w) := by
      rw [← hw, swap_apply_self, swap_apply_self]
    rw [hx, K, swap_apply_self, swap_apply_self, swap_apply_self, swap_apply_self, c03, K]
  · change E.isOver (φ (x, i)) =
      (D.insertCrossing (D.opp b) (D.opp (D.rot c)) ov h'.ne h'.face).isOver (x, i)
    rcases exists_liftDart_or_last ((x, i) : E.Dart) with ⟨p, hp⟩ | ⟨j, hp⟩
    · rw [hp, φd, insertCrossing_isOver_liftDart, insertCrossing_isOver_liftDart,
        isOver_cornerExchange hbc hov]
    · rw [hp]
      change E.isOver (φ (q j)) = _
      rw [φl, insertCrossing_isOver_last, insertCrossing_isOver_last]
      have key : ∀ (j : ZMod 4) (t : Bool), (decide (j + 2 = 1 ∨ j + 2 = 3) == t) =
          (decide (j = 1 ∨ j = 3) == t) := by decide
      exact key j ov
  · change (insertCrossingOrientation o h ov).out (φ (x, i)) =
      (insertCrossingOrientation o h' ov).out (x, i)
    rcases exists_liftDart_or_last ((x, i) : E.Dart) with ⟨p, hp⟩ | ⟨j, hp⟩
    · rw [hp, φd, insertCrossingOrientation_out_liftDart, insertCrossingOrientation_out_liftDart]
      have key₀ : ∀ F : ZMod 4 → Bool, (∀ k, F (k + 2) = !F k) → ∀ k, F k =
          (if k = 0 then F 0 else if k = 1 then F 1 else if k = 2 then !F 0 else !F 1) := by decide
      refine apply_cornerExchange hbc (fun i => ?_) p
      have e := key₀ (fun k => o.out (c.1, c.2 + 1 + k))
        (fun k => by rw [← add_assoc]; exact o.out_opp (c.1, c.2 + 1 + k)) (i - b.2)
      have e' := key₀ (fun k => o.out (b.1, b.2 + k))
        (fun k => by rw [← add_assoc]; exact o.out_opp (b.1, b.2 + k)) (i - b.2)
      have g0 : o.out (c.1, c.2 + 1 + 0) = o.out (b.1, b.2 + 0) := by
        rw [add_zero, add_zero]; exact h.out_eq
      have g1 : o.out (c.1, c.2 + 1 + 1) = o.out (b.1, b.2 + 1) := by
        change o.out (c.1, c.2 + 1 + 1) = o.out (D.rot b)
        rw [show c.2 + 1 + 1 = c.2 + 2 by ring]
        change o.out (D.opp c) = _
        rw [o.out_opp, ← h₂, o.out_edge, Bool.not_not]
      simp only [g0, g1] at e
      rw [← e', show c.2 + 1 + (i - b.2) = i + (c.2 + 1 - b.2) by ring,
        show b.2 + (i - b.2) = i by ring] at e
      exact e
    · rw [hp]
      change (insertCrossingOrientation o h ov).out (φ (q j)) = _
      rw [φl, insertCrossingOrientation_out_last, insertCrossingOrientation_out_last,
        o.out_opp, h.out_eq]
      have key : ∀ (j : ZMod 4) (s : Bool), insertOut s (j + 2) = insertOut (!s) j := by decide
      exact key j _

end Descent

end LinkPoly
