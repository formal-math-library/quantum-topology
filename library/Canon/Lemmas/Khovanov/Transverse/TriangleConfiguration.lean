/-
A braid relation with one negative letter in Lee's position of the third Reidemeister move.
-/
import Canon.Diagram.Skein
import Canon.Diagram.TriangleMove
import Canon.Lemmas.Braid.ClosureDiagram.Letter
import Canon.Lemmas.Braid.ClosureDiagram.Triangle
import Canon.Lemmas.Diagram.FlipTriangle
import Canon.Lemmas.Diagram.LoopsAmong
import Canon.Lemmas.Diagram.SkeinWrithe
import Canon.Lemmas.Diagram.TriangleOriented
import Canon.Lemmas.Khovanov.Transverse.Renumber

/-!
# A braid relation as a third move at the last three crossings

Let `i + 1 = j`.  The closure diagrams of `w ++ [(i, true), (j, true), (i, false)]` and of
`w ++ [(j, false), (i, true), (j, true)]`, with their last three crossings renumbered, are in
the position of Lee's third move: the crossing on the over strand that both other corners follow
is the last but one, the negative crossing the last.  They are obtained from the closure diagrams
of the all-positive words by changing the negative crossing, which does not move an arc.

## Main definitions and results

* `Diagram.PD.trianglePerm_renumber`, `Diagram.PD.IsOmega3At.flipsAtCarrying`.
* `Braid.triangleDiagram`, `Braid.triangleDiagram'`, `Braid.triangleEquiv`: the two diagrams
  and the correspondence of their crossings.
* `Braid.isOmega3At_triangleDiagram`, `Braid.isOrientedReidemeisterMove_triangleDiagram`.
-/

namespace Diagram.PD

/-- The exchange of passages at a triangle of a renumbered code. -/
theorem trianglePerm_renumber (D : PD) (σ : Equiv.Perm D.Crossing) (a b c d : D.Dart) :
    (D.renumber σ).trianglePerm (σ a.1, a.2) (σ b.1, b.2) (σ c.1, c.2) (σ d.1, d.2) =
      (σ (D.trianglePerm a b c d).1, (D.trianglePerm a b c d).2) := by
  have hinj := D.renumber_dart_injective σ
  have key : ∀ (p q u : D.Dart) (v : (D.renumber σ).Dart), v = (σ u.1, u.2) →
      Equiv.swap ((σ p.1, p.2) : (D.renumber σ).Dart) (σ q.1, q.2) v =
        (σ (Equiv.swap p q u).1, (Equiv.swap p q u).2) := by
    rintro p q u _ rfl
    exact hinj.swap_apply p q u
  simp only [trianglePerm, Equiv.Perm.mul_apply]
  exact key (D.rot a) (D.opp b) _ _ (key (D.opp (D.rot a)) b _ _ (key (D.rot b) (D.opp c) _ _
    (key (D.opp (D.rot b)) c _ _ (key (D.rot c) (D.opp a) _ _
      (key (D.opp (D.rot c)) a d _ rfl)))))

variable {D D' : PD} {x y z : D.Dart} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}
  {Ψ : D.Dart → D'.Dart}

/-- A third move at a named triangle moves a strand across it, with any directions that the
correspondence of the crossings and darts carries to each other. -/
theorem IsOmega3At.flipsAtCarrying (h : D.IsOmega3At D' x y z e r Ψ) {dir : D.Dart → Bool}
    {dir' : D'.Dart → Bool} (hdir : ∀ c i, dir' (e c, i + r c) = dir (c, i)) :
    D.FlipsAtCarrying x y z D' dir dir' := by
  obtain ⟨-, -, -, -, -, -, -, hover, hΨ, hedge, hl⟩ := h
  refine ⟨hl.symm, e, r, fun c i => ?_, fun c i => hover (c, i), hdir⟩
  have h1 := hedge ((D.trianglePerm x y z).symm (c, i))
  rw [hΨ, hΨ, Equiv.apply_symm_apply] at h1
  exact h1

end Diagram.PD

namespace Braid

open Diagram

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) (i j : Fin (n - 1))

/-- The closure diagram of `w ++ [(i, true), (j, true), (i, true)]` with its last crossing
changed, the first two of the three last crossings being exchanged. -/
noncomputable def triangleDiagram : PD :=
  ((closureDiagram (w ++ [(i, true), (j, true), (i, true)])).crossingChange
    (Triple.third w i j i)).renumber (Equiv.swap (Triple.first w i j i) (Triple.second w i j i))

/-- The closure diagram of `w ++ [(j, true), (i, true), (j, true)]` with the first of the three
last crossings changed and exchanged with the last one. -/
noncomputable def triangleDiagram' : PD :=
  ((closureDiagram (w ++ [(j, true), (i, true), (j, true)])).crossingChange
    (Triple.first w j i j)).renumber (Equiv.swap (Triple.first w j i j) (Triple.third w j i j))

/-- The directions of the strands down the braid. -/
noncomputable def triangleOrientation : (triangleDiagram w i j).Orientation :=
  ((closureDiagram _).crossingChange _).renumberOrientation _
    ((closureOrientation _).crossingChange _)

/-- The directions of the strands down the braid. -/
noncomputable def triangleOrientation' : (triangleDiagram' w i j).Orientation :=
  ((closureDiagram _).crossingChange _).renumberOrientation _
    ((closureOrientation _).crossingChange _)

/-- The correspondence of the crossings: the last two but one are exchanged. -/
noncomputable def triangleEquiv :
    (triangleDiagram w i j).Crossing ≃ (triangleDiagram' w i j).Crossing :=
  (Equiv.swap (Triple.first w i j i) (Triple.second w i j i)).trans
    (finCongr (Triangle.length_eq w i j))

/-- The corner on the over strand, at the crossing last but one. -/
noncomputable def triangleOver : (triangleDiagram w i j).Dart := (Triple.second w i j i, 3)

/-- The corner after it, at the crossing last but two. -/
noncomputable def triangleUnder : (triangleDiagram w i j).Dart := (Triple.first w i j i, 2)

/-- The third corner, at the last crossing. -/
noncomputable def triangleUnder' : (triangleDiagram w i j).Dart := (Triple.third w i j i, 1)

/-- The correspondence of the ends of arcs. -/
noncomputable def triangleDart (u : (triangleDiagram w i j).Dart) :
    (triangleDiagram' w i j).Dart :=
  (triangleEquiv w i j ((triangleDiagram w i j).trianglePerm (triangleOver w i j)
      (triangleUnder w i j) (triangleUnder' w i j) u).1,
    ((triangleDiagram w i j).trianglePerm (triangleOver w i j) (triangleUnder w i j)
      (triangleUnder' w i j) u).2 + 0)

/-- The correspondence of the crossings, through the correspondence of the braid relation. -/
theorem triangleEquiv_swap (k : Fin (w ++ [(i, true), (j, true), (i, true)]).length) :
    triangleEquiv w i j (Equiv.swap (Triple.first w i j i) (Triple.second w i j i) k) =
      Equiv.swap (Triple.first w j i j) (Triple.third w j i j) (Triangle.flipCrossing w i j k) := by
  refine (congrArg (fun k' => Fin.cast (Triangle.length_eq w i j) k')
    (Equiv.swap_apply_self _ _ k)).trans ?_
  by_cases hk : k.val < w.length
  · rw [(Triple.isWordPrefix w i j i).eq_head_of_lt hk, Triangle.flipCrossing_head,
      Equiv.swap_apply_of_ne_of_ne (Triple.head_ne_first w j i j _)
        (Triple.head_ne_third w j i j _)]
    exact Fin.ext rfl
  · rcases Triple.eq_of_le w i j i k (not_lt.1 hk) with rfl | rfl | rfl
    · rw [Triangle.flipCrossing_first, Equiv.swap_apply_right]
      exact Fin.ext rfl
    · rw [Triangle.flipCrossing_second,
        Equiv.swap_apply_of_ne_of_ne (Triple.first_ne_second w j i j).symm
          (Triple.second_ne_third w j i j)]
      exact Fin.ext rfl
    · rw [Triangle.flipCrossing_third, Equiv.swap_apply_left]
      exact Fin.ext rfl

/-- The correspondence of the ends of arcs, through the correspondence of the braid relation. -/
theorem triangleDart_swap (d : Fin (w ++ [(i, true), (j, true), (i, true)]).length × ZMod 4) :
    triangleDart w i j (Equiv.swap (Triple.first w i j i) (Triple.second w i j i) d.1, d.2) =
      (Equiv.swap (Triple.first w j i j) (Triple.third w j i j)
        (Triangle.flipDart w i j d).1, (Triangle.flipDart w i j d).2) := by
  have hperm : (closureDiagram (w ++ [(i, true), (j, true), (i, true)])).trianglePerm
      (Triple.first w i j i, 3) (Triple.second w i j i, 2) (Triple.third w i j i, 1) =
      Triangle.passPerm w i j :=
    PD.trianglePerm_rotate (closureDiagram (w ++ [(i, true), (j, true), (i, true)]))
      (a := (Triple.third w i j i, 1)) (b := (Triple.first w i j i, 3))
      (c := (Triple.second w i j i, 2)) (Triple.first_ne_third w i j i).symm
      (Triple.first_ne_second w i j i) (Triple.second_ne_third w i j i).symm
  have h := PD.trianglePerm_renumber
    ((closureDiagram (w ++ [(i, true), (j, true), (i, true)])).crossingChange
      (Triple.third w i j i)) (Equiv.swap (Triple.first w i j i) (Triple.second w i j i))
    (Triple.first w i j i, 3) (Triple.second w i j i, 2) (Triple.third w i j i, 1) d
  have hσ : ∀ (a b c a' b' c' : Fin (w ++ [(i, true), (j, true), (i, true)]).length),
      a = a' → b = b' → c = c' →
      (triangleDiagram w i j).trianglePerm (a, 3) (b, 2) (c, 1) =
        (triangleDiagram w i j).trianglePerm (a', 3) (b', 2) (c', 1) := by
    rintro a b c _ _ _ rfl rfl rfl
    rfl
  have h2 : (triangleDiagram w i j).trianglePerm (triangleOver w i j) (triangleUnder w i j)
      (triangleUnder' w i j)
        (Equiv.swap (Triple.first w i j i) (Triple.second w i j i) d.1, d.2) =
      (Equiv.swap (Triple.first w i j i) (Triple.second w i j i)
        (Triangle.passPerm w i j d).1, (Triangle.passPerm w i j d).2) := by
    rw [← hperm]
    exact (congrArg (fun π : Equiv.Perm _ =>
      π ((Equiv.swap (Triple.first w i j i) (Triple.second w i j i) d.1, d.2) : Fin _ × ZMod 4))
      (hσ _ _ _ _ _ _ (Equiv.swap_apply_left _ _).symm (Equiv.swap_apply_right _ _).symm
        (Equiv.swap_apply_of_ne_of_ne (Triple.first_ne_third w i j i).symm
          (Triple.second_ne_third w i j i).symm).symm)).trans h
  unfold triangleDart Triangle.flipDart
  rw [h2]
  exact Prod.ext (triangleEquiv_swap w i j _) (add_zero _)

/-- The labels of over strands correspond. -/
theorem isOver_triangleEquiv (u : (triangleDiagram w i j).Dart) :
    (triangleDiagram' w i j).isOver (triangleEquiv w i j u.1, u.2 + 0) =
      (triangleDiagram w i j).isOver u := by
  obtain ⟨k, t⟩ := u
  obtain ⟨k, rfl⟩ := (Equiv.swap (Triple.first w i j i) (Triple.second w i j i)).surjective k
  rw [add_zero, triangleEquiv_swap]
  refine (PD.isOver_renumber ((closureDiagram _).crossingChange _) _
    (Triangle.flipCrossing w i j k) t).trans (Eq.trans ?_
      (PD.isOver_renumber ((closureDiagram _).crossingChange _)
        (Equiv.swap (Triple.first w i j i) (Triple.second w i j i)) k t).symm)
  show (if Triangle.flipCrossing w i j k = Triple.first w j i j then
        !(closureDiagram _).isOver (Triangle.flipCrossing w i j k, t)
      else (closureDiagram _).isOver (Triangle.flipCrossing w i j k, t)) =
    (if k = Triple.third w i j i then !(closureDiagram _).isOver (k, t)
      else (closureDiagram _).isOver (k, t))
  have h : (closureDiagram (w ++ [(j, true), (i, true), (j, true)])).isOver
      (Triangle.flipCrossing w i j k, t) =
      (closureDiagram (w ++ [(i, true), (j, true), (i, true)])).isOver (k, t) :=
    congrArg (fun b => decide (t = 1 ∨ t = 3) == b) (Triangle.get_flipCrossing_snd w i j k)
  rw [h]
  exact if_congr ⟨fun e => (Triangle.flipCrossing w i j).injective
    (e.trans (Triangle.flipCrossing_third w i j).symm),
    fun e => e ▸ Triangle.flipCrossing_third w i j⟩ rfl rfl

/-- The over strand at its corner. -/
theorem isOver_triangleOver :
    (triangleDiagram w i j).isOver (triangleOver w i j) = true := by
  have h := PD.isOver_renumber
    ((closureDiagram (w ++ [(i, true), (j, true), (i, true)])).crossingChange
      (Triple.third w i j i)) (Equiv.swap (Triple.first w i j i) (Triple.second w i j i))
    (Triple.first w i j i) 3
  refine ((congrArg (fun k : Fin _ => (triangleDiagram w i j).isOver (k, 3))
    (Equiv.swap_apply_left _ _).symm).trans h).trans ?_
  exact ((if_neg (Triple.first_ne_third w i j i)).trans
    (Triangle.isOver_first_three w i j))

/-- The under strand at the second corner. -/
theorem isOver_triangleUnder :
    (triangleDiagram w i j).isOver (triangleUnder w i j) = false := by
  have h := PD.isOver_renumber
    ((closureDiagram (w ++ [(i, true), (j, true), (i, true)])).crossingChange
      (Triple.third w i j i)) (Equiv.swap (Triple.first w i j i) (Triple.second w i j i))
    (Triple.second w i j i) 2
  refine ((congrArg (fun k : Fin _ => (triangleDiagram w i j).isOver (k, 2))
    (Equiv.swap_apply_right _ _).symm).trans h).trans ?_
  exact ((if_neg (Triple.second_ne_third w i j i)).trans
    (Triangle.isOver_second_two w i j))

/-- The under strand at the third corner, whose crossing is changed. -/
theorem isOver_triangleUnder' :
    (triangleDiagram w i j).isOver (triangleUnder' w i j) = false := by
  have h := PD.isOver_renumber
    ((closureDiagram (w ++ [(i, true), (j, true), (i, true)])).crossingChange
      (Triple.third w i j i)) (Equiv.swap (Triple.first w i j i) (Triple.second w i j i))
    (Triple.third w i j i) 1
  refine ((congrArg (fun k : Fin _ => (triangleDiagram w i j).isOver (k, 1))
    (Equiv.swap_apply_of_ne_of_ne (Triple.first_ne_third w i j i).symm
      (Triple.second_ne_third w i j i).symm).symm).trans h).trans ?_
  exact ((if_pos rfl).trans (congrArg (! ·) (Triangle.isOver_third_one w i j)))

/-- The third move at the three last crossings. -/
theorem isOmega3At_triangleDiagram (hij : i.val + 1 = j.val) :
    (triangleDiagram w i j).IsOmega3At (triangleDiagram' w i j) (triangleOver w i j)
      (triangleUnder w i j) (triangleUnder' w i j) (triangleEquiv w i j) (fun _ => 0)
      (triangleDart w i j) := by
  set σ := Equiv.swap (Triple.first w i j i) (Triple.second w i j i) with hσ
  have h1 : σ (Triple.first w i j i) = Triple.second w i j i := Equiv.swap_apply_left _ _
  have h2 : σ (Triple.second w i j i) = Triple.first w i j i := Equiv.swap_apply_right _ _
  have h3 : σ (Triple.third w i j i) = Triple.third w i j i :=
    Equiv.swap_apply_of_ne_of_ne (Triple.first_ne_third w i j i).symm
      (Triple.second_ne_third w i j i).symm
  have hedge : ∀ (k k' : Fin (w ++ [(i, true), (j, true), (i, true)]).length) (t t' : ZMod 4),
      closureEdge (w ++ [(i, true), (j, true), (i, true)]) (k, t) = (k', t') →
      (triangleDiagram w i j).edge (σ k, t) = (σ k', t') := fun k k' t t' h =>
    (PD.edge_renumber ((closureDiagram _).crossingChange _) _ k t).trans
      (congrArg (fun d : Fin _ × ZMod 4 => (σ d.1, d.2)) h)
  have he : ∀ d d' : Fin (w ++ [(j, true), (i, true), (j, true)]).length × ZMod 4,
      closureEdge (w ++ [(j, true), (i, true), (j, true)]) d = d' →
      (triangleDiagram' w i j).edge
          (Equiv.swap (Triple.first w j i j) (Triple.third w j i j) d.1, d.2) =
        (Equiv.swap (Triple.first w j i j) (Triple.third w j i j) d'.1, d'.2) := fun d d' h =>
    (PD.edge_renumber ((closureDiagram _).crossingChange _) _ d.1 d.2).trans
      (congrArg (fun d : Fin _ × ZMod 4 =>
        (Equiv.swap (Triple.first w j i j) (Triple.third w j i j) d.1, d.2)) h)
  refine ⟨(Triple.first_ne_second w i j i).symm, Triple.first_ne_third w i j i,
    Triple.second_ne_third w i j i, ?_, ?_, ?_, ?_, isOver_triangleEquiv w i j, fun _ => rfl,
    fun u => ?_, (Triangle.loops_eq w i j).symm⟩
  · show (triangleDiagram w i j).edge (Triple.second w i j i, 3 + 1) = (Triple.first w i j i, 2)
    have := hedge _ _ _ _ (Triangle.iji_edge_first_zero w i j hij)
    rwa [h1, h2] at this
  · show (triangleDiagram w i j).edge (Triple.first w i j i, 2 + 1) = (Triple.third w i j i, 1)
    have := hedge _ _ _ _ (Triangle.iji_edge_second_three w i j hij)
    rwa [h2, h3] at this
  · show (triangleDiagram w i j).edge (Triple.third w i j i, 1 + 1) = (Triple.second w i j i, 3)
    have := hedge _ _ _ _ (closureEdge_symm (Triangle.iji_edge_first_three w i j hij))
    rwa [h3, h1] at this
  · exact fun h => Bool.false_ne_true (((isOver_triangleUnder w i j).symm.trans h.1.symm).trans
      (isOver_triangleOver w i j))
  · obtain ⟨k, t⟩ := u
    obtain ⟨k, rfl⟩ := σ.surjective k
    exact ((congrArg (triangleDiagram' w i j).edge (triangleDart_swap w i j (k, t))).trans
      (he (Triangle.flipDart w i j (k, t))
        (Triangle.flipDart w i j (closureEdge (w ++ [(i, true), (j, true), (i, true)]) (k, t)))
        (Triangle.closureEdge_flipDart w i j hij (k, t)))).trans
      ((congrArg (triangleDart w i j) (hedge k
          (closureEdge (w ++ [(i, true), (j, true), (i, true)]) (k, t)).1 t
          (closureEdge (w ++ [(i, true), (j, true), (i, true)]) (k, t)).2 rfl)).trans
        (triangleDart_swap w i j
          (closureEdge (w ++ [(i, true), (j, true), (i, true)]) (k, t)))).symm

/-- The signs of the three last crossings. -/
theorem sign_triangleDiagram :
    (triangleDiagram w i j).sign (triangleOrientation w i j) (Triple.first w i j i) = 1 ∧
      (triangleDiagram w i j).sign (triangleOrientation w i j) (Triple.second w i j i) = 1 ∧
      (triangleDiagram w i j).sign (triangleOrientation w i j) (Triple.third w i j i) = -1 := by
  have hs : ∀ k, (triangleDiagram w i j).sign (triangleOrientation w i j)
      (Equiv.swap (Triple.first w i j i) (Triple.second w i j i) k) =
      ((closureDiagram (w ++ [(i, true), (j, true), (i, true)])).crossingChange
        (Triple.third w i j i)).sign
        ((closureOrientation _).crossingChange (Triple.third w i j i)) k :=
    fun k => PD.sign_renumber ((closureDiagram _).crossingChange _) _ _ k
  have hpos : ∀ k, ((w ++ [(i, true), (j, true), (i, true)]).get k).2 = true →
      (closureDiagram (w ++ [(i, true), (j, true), (i, true)])).sign
        (closureOrientation _) k = 1 :=
    fun k hk => (sign_closureOrientation_eq_one_iff _ k).2 hk
  refine ⟨?_, ?_, ?_⟩
  · have h := hs (Triple.second w i j i)
    rw [Equiv.swap_apply_right] at h
    exact h.trans ((PD.sign_crossingChange_of_ne _ _ (Triple.second_ne_third w i j i)).trans
      (hpos _ (by rw [Triple.get_second])))
  · have h := hs (Triple.first w i j i)
    rw [Equiv.swap_apply_left] at h
    exact h.trans ((PD.sign_crossingChange_of_ne _ _ (Triple.first_ne_third w i j i)).trans
      (hpos _ (by rw [Triple.get_first])))
  · have h := hs (Triple.third w i j i)
    rw [Equiv.swap_apply_of_ne_of_ne (Triple.first_ne_third w i j i).symm
      (Triple.second_ne_third w i j i).symm] at h
    exact h.trans ((PD.sign_crossingChange_self _ _ _).trans
      (congrArg Neg.neg (hpos _ (by rw [Triple.get_third]))))

/-- The move in the form that Lee's statement takes: the crossing of the top with the middle
strand is negative, the other two are positive. -/
theorem isOrientedReidemeisterMove_triangleDiagram (hij : i.val + 1 = j.val) :
    PD.IsOrientedReidemeisterMove (.inr (.inr (false, true, true)))
      ⟨triangleDiagram w i j, triangleOrientation w i j⟩
      ⟨triangleDiagram' w i j, triangleOrientation' w i j⟩ := by
  have h := isOmega3At_triangleDiagram w i j hij
  have hdir : ∀ c t, (triangleOrientation' w i j).out (triangleEquiv w i j c, t + 0) =
      (triangleOrientation w i j).out (c, t) := fun c t => by
    show decide (t + 0 = 0 ∨ t + 0 = 3) = decide (t = 0 ∨ t = 3)
    rw [add_zero]
  have hflip := h.flipsAtCarrying hdir
  obtain ⟨h12, h23, h13, e1, e2, e3, -, -⟩ := h
  obtain ⟨s1, s2, s3⟩ := sign_triangleDiagram w i j
  refine Or.inl ⟨⟨triangleOver w i j, triangleUnder w i j, triangleUnder' w i j, h12, h23, h13,
    e1, e2, e3, isOver_triangleOver w i j, isOver_triangleUnder' w i j, ?_, ?_, ?_, hflip⟩, ?_⟩
  · simp only [isOver_triangleUnder]
    exact iff_of_false Bool.false_ne_true (fun e => absurd (s3.symm.trans e) (by decide))
  · simp only [isOver_triangleUnder]
    exact iff_of_true (by trivial) s2
  · exact iff_of_true rfl s1
  · have hl : (triangleDiagram' w i j).loops = (triangleDiagram w i j).loops :=
      (Triangle.loops_eq w i j).symm
    exact PD.loopsAmong_of_injective (Fin.cast hl) (Fin.cast_injective hl) fun _ => rfl

end Braid
