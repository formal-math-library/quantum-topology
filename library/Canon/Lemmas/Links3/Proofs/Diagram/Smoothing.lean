import Canon.Bridge.Proofs.Diagram.Code
import Canon.Diagram.Resolve
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.LoopsAtCrossing

/-!
# One smoothed crossing and one more circle in the two codes of link diagrams

A planar code `Canon.UnorientedDiagram` is read as a code with labelled darts by
`Diagram.PD.ofUnoriented`.  This reading carries the smoothing of one crossing to the official
smoothing, and the diagram with one more circle to the official one.

## Main results

* `Published3.Links.CodeSmoothing.ofUnoriented_addCircle`, `toUnoriented_addLoop`: one more circle.
* `Published3.Links.CodeSmoothing.ofUnoriented_smooth`: the smoothing of one crossing.
-/

namespace Published3.Links.CodeSmoothing

open Diagram Diagram.PD

variable (D : Canon.UnorientedDiagram)

/-! ### One more circle -/

/-- A code is planar exactly when it is planar with one more circle that meets nothing. -/
theorem isPlanar_addCircle_iff : D.addCircle.IsPlanar ↔ D.IsPlanar := Iff.rfl

/-- **One more circle**: on planar codes `Canon.UnorientedDiagram.addCircle` is the official
`Diagram.PD.addLoop`. -/
theorem ofUnoriented_addCircle (h : D.IsPlanar) :
    ofUnoriented D.addCircle ((isPlanar_addCircle_iff D).2 h) = (ofUnoriented D h).addLoop := rfl

/-- **One more circle**: the official `Diagram.PD.addLoop`, read with the over strands on the odd
slots, is `Canon.UnorientedDiagram.addCircle`. -/
theorem toUnoriented_addLoop (P : PD) : P.addLoop.toUnoriented = P.toUnoriented.addCircle := rfl

/-! ### The smoothing of one crossing -/

/-- The arcs that replace a smoothed crossing join the same ends in the two kinds of code. -/
theorem smooth_ofUnoriented (h : D.IsPlanar) (b : Bool) :
    (ofUnoriented D h).smooth (fun _ => b) = D.arcPartner b := by
  funext x
  obtain ⟨c, s⟩ := x
  have key : ∀ (b : Bool) (s : Fin 4),
      (if (decide (s = 1 ∨ s = 3) == true) = b then s + 1 else s - 1) =
        if b = true then (![3, 2, 1, 0] : Fin 4 → Fin 4) s
          else (![1, 0, 3, 2] : Fin 4 → Fin 4) s := by
    decide
  refine (apply_ite (Prod.mk c) _ _ _).symm.trans (congrArg (Prod.mk c) ((key b s).trans ?_))
  cases b
  · exact (if_neg Bool.false_ne_true).trans (if_neg (Finset.notMem_empty c)).symm
  · exact (if_pos rfl).trans (if_pos (Finset.mem_univ c)).symm

/-- From an end away from the smoothed crossing the new edge leads to the same end in the two kinds
of code. -/
theorem resolveEdge_ofUnoriented (h : D.IsPlanar) (c : Fin D.numCrossings) (b : Bool)
    (x : Fin D.numCrossings × Fin 4) (hx : x.1 ≠ c) :
    (ofUnoriented D h).resolveEdge c b x = D.bypass c b x :=
  (if_neg hx).trans (congrArg
    (fun g : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 =>
      if (D.edge x).1 ≠ c then D.edge x
      else if (D.edge (g (D.edge x))).1 ≠ c then D.edge (g (D.edge x))
      else D.edge (g (D.edge (g (D.edge x))))) (smooth_ofUnoriented D h b))

/-- As many circles close up at a smoothed crossing in the two kinds of code. -/
theorem resolveLoops_ofUnoriented (h : D.IsPlanar) (c : Fin D.numCrossings) (b : Bool) :
    (ofUnoriented D h).resolveLoops c b = D.loopsAt c b := by
  have h1 : (ofUnoriented D h).resolveLoops c b =
      (if D.edge (c, 0) = D.arcPartner b (c, 0) then 1 else 0) +
      (if D.edge (c, 2) = D.arcPartner b (c, 2) then 1 else 0) +
      (if (D.edge (c, 0)).1 = c ∧ (D.edge (D.arcPartner b (c, 0))).1 = c ∧
        D.edge (c, 0) ≠ D.arcPartner b (c, 0) then 1 else 0) :=
    congrArg (fun g : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 =>
      (if D.edge (c, 0) = g (c, 0) then 1 else 0) +
      (if D.edge (c, 2) = g (c, 2) then 1 else 0) +
      (if (D.edge (c, 0)).1 = c ∧ (D.edge (g (c, 0))).1 = c ∧
        D.edge (c, 0) ≠ g (c, 0) then 1 else 0)) (smooth_ofUnoriented D h b)
  have hne : ((c, 2) : Fin D.numCrossings × Fin 4) ≠ (c, 0) := fun h => by
    simpa using congrArg Prod.snd h
  have hne' : ((c, 2) : Fin D.numCrossings × Fin 4) ≠ D.arcPartner b (c, 0) := by
    cases b <;> simp [Canon.UnorientedDiagram.arcPartner, Canon.UnorientedDiagram.smoothPartner]
  rw [h1, Canon.UnorientedDiagram.loopsAt_eq (c := c) (u := (c, 0)) (v := (c, 2)) rfl rfl hne hne']
  have hu : ((c, 0) : Fin D.numCrossings × Fin 4).1 = c := rfl
  have hv : ((c, 2) : Fin D.numCrossings × Fin 4).1 = c := rfl
  generalize ((c, 0) : Fin D.numCrossings × Fin 4) = u at hu hne hne' ⊢
  generalize ((c, 2) : Fin D.numCrossings × Fin 4) = v at hv hne hne' ⊢
  have hgu : (D.arcPartner b u).1 = c := hu
  have hgg := D.arcPartner_arcPartner b
  have hcases : ∀ x : Fin D.numCrossings × Fin 4, x.1 = c →
      x = u ∨ x = D.arcPartner b u ∨ x = v ∨ x = D.arcPartner b v := fun x hx =>
    D.eq_of_fst_eq b (hv.trans hu.symm) (hx.trans hu.symm) hne hne'
  by_cases hP : D.edge u = D.arcPartner b u
  · simp [hP]
  have hR : (D.edge u).1 = c → D.edge v ≠ D.arcPartner b v := fun h1 hR => by
    rcases hcases _ h1 with h | h | h | h
    · exact D.edge_ne u h
    · exact hP h
    · exact hne' (by rw [← hgg v, ← hR, ← h, D.edge_edge])
    · exact hne (D.edge.injective (h.trans hR.symm)).symm
  by_cases hR' : D.edge v = D.arcPartner b v
  · have h1 : (D.edge u).1 ≠ c := fun h1 => hR h1 hR'
    simp [hP, hR', h1]
  · have key : ((D.edge u).1 = c ∧ (D.edge (D.arcPartner b u)).1 = c) ↔
        ∀ x : Fin D.numCrossings × Fin 4, x.1 = c → (D.edge x).1 = c := by
      refine ⟨fun ⟨h1, h2⟩ x hx => ?_, fun h => ⟨h _ hu, h _ hgu⟩⟩
      have hback : ∀ y z : Fin D.numCrossings × Fin 4, z.1 = c → D.edge z = y →
          (D.edge y).1 = c := fun y z hz hy => by rw [← hy, D.edge_edge, hz]
      have a1 : D.edge u = v ∨ D.edge u = D.arcPartner b v :=
        (hcases _ h1).elim (fun h => absurd h (D.edge_ne u)) fun h => h.resolve_left hP
      have a2 : D.edge (D.arcPartner b u) = v ∨ D.edge (D.arcPartner b u) = D.arcPartner b v :=
        (hcases _ h2).elim
          (fun h => absurd ((congrArg D.edge h).symm.trans (D.edge_edge _)) hP) fun h =>
          h.resolve_left (D.edge_ne _)
      have hug : u ≠ D.arcPartner b u := (D.arcPartner_ne b u).symm
      rcases hcases x hx with rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · rcases a1 with a1 | a1
        · exact hback _ u hu a1
        · exact hback _ _ hgu (a2.resolve_right fun a2 => hug (D.edge.injective (a1.trans a2.symm)))
      · rcases a1 with a1 | a1
        · exact hback _ _ hgu (a2.resolve_left fun a2 => hug (D.edge.injective (a1.trans a2.symm)))
        · exact hback _ u hu a1
    rw [if_neg hP, if_neg hR', zero_add, zero_add]
    exact if_congr ⟨fun h => ⟨rfl, key.1 ⟨h.1, h.2.1⟩⟩,
      fun h => ⟨(key.2 h.2).1, (key.2 h.2).2, hP⟩⟩ rfl rfl

/-- The crossings other than `c` are renumbered in the same way in the two kinds of code. -/
theorem unskip_eq_skipEquiv {n : ℕ} (c i : Fin n) (h : i ≠ c) :
    unskip c i h = Canon.skipEquiv c ⟨i, h⟩ := Fin.ext (unskip_val c i h)

/-- The edges of the diagram with one crossing smoothed are the same in the two kinds of code. -/
theorem dartEdge_smooth (h : D.IsPlanar) (c : Fin D.numCrossings) (b : Bool) :
    (D.smooth c b).dartEdge = ((ofUnoriented D h).resolve c b).edge := by
  funext x
  have hy : ((D.slotsAway c).symm x).1 = (skip c x.1, x.2) :=
    Prod.ext (Fin.ext (skip_val c x.1)).symm rfl
  have h1 : D.bypass c b ((D.slotsAway c).symm x).1 =
      (ofUnoriented D h).resolveEdge c b (skip c x.1, x.2) :=
    (congrArg (D.bypass c b) hy).trans
      (resolveEdge_ofUnoriented D h c b (skip c x.1, x.2) (skip_ne c x.1)).symm
  have h2 := congrArg Prod.snd h1
  have h3 : (⟨(D.bypass c b ((D.slotsAway c).symm x).1).1,
      (D.bypassPerm c b ((D.slotsAway c).symm x)).2⟩ : {i // i ≠ c}) =
      ⟨((ofUnoriented D h).resolveEdge c b (skip c x.1, x.2)).1,
        (ofUnoriented D h).resolveEdge_fst_ne c b _ (skip_ne c x.1)⟩ :=
    Subtype.ext (congrArg Prod.fst h1)
  exact Prod.ext ((congrArg (Canon.skipEquiv c) h3).trans (unskip_eq_skipEquiv c _ _).symm) h2

/-- A planar code stays planar when one of its crossings is smoothed. -/
theorem isPlanar_smooth (h : D.IsPlanar) (c : Fin D.numCrossings) (b : Bool) :
    (D.smooth c b).IsPlanar := by
  rw [Canon.UnorientedDiagram.isPlanar_iff_isPlanarPairing, dartEdge_smooth D h c b]
  exact ((ofUnoriented D h).resolve c b).planar.out

/-- Codes with labelled darts are equal when their arcs, labels and loops are. -/
theorem mk_congr {n l l' : ℕ} {e e' : Fin n × ZMod 4 → Fin n × ZMod 4}
    {o o' : Fin n × ZMod 4 → Bool} {h₁ h₂ h₃ h₄ h₁' h₂' h₃' h₄'} (he : e = e') (ho : o = o')
    (hl : l = l') :
    @PD.mk n e h₁ h₂ o h₃ l h₄ = @PD.mk n e' h₁' h₂' o' h₃' l' h₄' := by
  subst he ho hl
  rfl

/-- **The smoothing of one crossing**: on planar codes `Canon.UnorientedDiagram.smooth` is the
official `Diagram.PD.resolve`, the `B`-smoothing for `b = true` and the `A`-smoothing for
`b = false`. -/
theorem ofUnoriented_smooth (h : D.IsPlanar) (c : Fin D.numCrossings) (b : Bool) :
    ofUnoriented (D.smooth c b) (isPlanar_smooth D h c b) = (ofUnoriented D h).resolve c b :=
  mk_congr (dartEdge_smooth D h c b) rfl
    (congrArg (D.numFreeCircles + ·) (resolveLoops_ofUnoriented D h c b).symm)

end Published3.Links.CodeSmoothing
