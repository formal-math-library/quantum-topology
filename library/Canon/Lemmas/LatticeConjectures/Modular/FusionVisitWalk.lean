/-
The matrix of a visit of a plaquette curve at a fusion vertex.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.FusionVisit
import Canon.Lemmas.LatticeConjectures.Modular.VisitWalk

/-!
# A visit of a plaquette curve at a fusion vertex as a walk run backwards

At a fusion vertex the moves of a visit are, run backwards, the mirrors of the steps of a walk
round a splitting vertex, from the mirror of the exit to the mirror of the entry. The matrix of
the visit is the scalar of its turns and the twist of that walk times the matrix of the walk of
the dual string, between bent junctions.

## Main results

* `LatticeConjectures.exists_fusionVisitWalk`: the walk of a visit at a fusion vertex.
* `LatticeConjectures.visitMatrix_place`: the matrix of a visit at a fusion vertex.
* `LatticeConjectures.exists_place_of_visitMatrix_ne_zero`: it has no other entries between fitting
  pairs.
-/

open CombinatorialMapB FusionTheory FusionTheory.SplittingVertex Matrix
  LatticeConjectures.PlaquetteCurves

universe u

namespace LatticeConjectures

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {T : FusionTheory M} (B : T.Braiding)

variable {r : D} (hΓ : Γ.IsTrivalent)
include hΓ

omit [DecidableEq D] in
/-- A position is what is seen of its mirror. -/
theorem mirrorPos_injective (r : D) : Function.Injective (FusionVertex.seenPos Γ r) := by
  have n1 := hΓ.rot_ne r
  have n2 := hΓ.rot_rot_ne r
  have n3 := hΓ.rot_rot_ne_rot r
  rintro ⟨l, c⟩ ⟨l', c'⟩ h
  cases l <;> cases l' <;> cases c <;> cases c' <;>
    simp_all [FusionVertex.seenPos, FusionVertex.dart, eq_comm]

omit [DecidableEq D] in
/-- Moves that follow each other at a fusion vertex mirror, run backwards, the steps of a walk. -/
theorem exists_mirrorWalk_of_isEndWalk : ∀ (l : List (LoopStep D)) (P Q : Pos),
    IsEndWalk Γ (FusionVertex.seenPos Γ r P) (FusionVertex.seenPos Γ r Q) l →
      ∃ w : Walk Q P,
        (w.steps.map (FusionVertex.mirrorStep Γ r)).reverse = l.filterMap Sum.getLeft?
  | [], P, Q, h => by
    obtain rfl := mirrorPos_injective hΓ r h
    exact ⟨.nil P, rfl⟩
  | Sum.inl (Sum.inl d) :: l, P, Q, h => by
    obtain ⟨hP, h⟩ := h
    obtain ⟨st, rfl, hsrc, hst⟩ : ∃ st : Step, P = st.tgt ∧
        FusionVertex.seenPos Γ r st.src = (Γ.rot d, false) ∧
          FusionVertex.mirrorStep Γ r st = Sum.inl d := by
      rcases P with ⟨_ | _ | _, _ | _⟩ <;>
        simp only [FusionVertex.seenPos, Prod.mk.injEq, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, and_false, and_true] at hP <;> subst hP
      · exact ⟨.slide .fst, rfl, rfl, rfl⟩
      · exact ⟨.slide .snd, rfl, rfl, rfl⟩
      · exact ⟨.slide .root, rfl, by simp [FusionVertex.seenPos, FusionVertex.dart, Step.src,
          hΓ.rot_rot_rot], rfl⟩
    rw [← hsrc] at h
    obtain ⟨w, hw⟩ := exists_mirrorWalk_of_isEndWalk l _ _ h
    refine ⟨w.append (.cons st (.nil _)), ?_⟩
    rw [Walk.steps_append, List.map_append, List.reverse_append, hw]
    simp [Walk.steps, hst]
  | Sum.inl (Sum.inr (d, o, back)) :: l, P, Q, h => by
    obtain ⟨hP, h⟩ := h
    obtain ⟨st, rfl, hsrc, hst⟩ : ∃ st : Step, P = st.tgt ∧
        FusionVertex.seenPos Γ r st.src = (d, true) ∧
          FusionVertex.mirrorStep Γ r st = Sum.inr (d, o, back) := by
      rcases P with ⟨_ | _ | _, _ | _⟩ <;>
        simp only [FusionVertex.seenPos, Prod.mk.injEq, Bool.not_true, Bool.not_false,
          Bool.true_eq_false, and_false, and_true] at hP <;> subst hP
      · exact ⟨.swing .root o back, rfl, rfl, rfl⟩
      · exact ⟨.swing .fst o back, rfl, rfl, rfl⟩
      · exact ⟨.swing .snd o back, rfl, rfl, rfl⟩
    rw [← hsrc] at h
    obtain ⟨w, hw⟩ := exists_mirrorWalk_of_isEndWalk l _ _ h
    refine ⟨w.append (.cons st (.nil _)), ?_⟩
    rw [Walk.steps_append, List.map_append, List.reverse_append, hw]
    simp [Walk.steps, hst]
  | Sum.inr (Sum.inl _) :: l, P, Q, h => by
    obtain ⟨w, hw⟩ := exists_mirrorWalk_of_isEndWalk l P Q h
    exact ⟨w, hw.trans (List.filterMap_cons_none rfl).symm⟩
  | Sum.inr (Sum.inr _) :: _, _, _, h => h.elim

variable {b : {dir : E → D // Γ.IsBranching dir}}
  {P : Type*} {L : PlaquetteCurves Γ P} (hr : Γ.IsRoot b.1 r) (ho : b.1 (Γ.edge r) = r)
include hr ho

/-- The position of an end on the middle of an edge at a fusion vertex. -/
theorem mirrorPos_leg {d : D} (hd : Γ.vert d = Γ.vert r) :
    FusionVertex.seenPos Γ r (FusionVertex.leg Γ r d, true) =
      (d, decide (b.1 (Γ.edge d) = d)) := by
  have o1 : ¬ b.1 (Γ.edge (Γ.rot r)) = Γ.rot r := hr.1.1 ho
  have o2 : ¬ b.1 (Γ.edge (Γ.rot (Γ.rot r))) = Γ.rot (Γ.rot r) := hr.2.1 ho
  have n1 := hΓ.rot_ne r
  have n2 := hΓ.rot_rot_ne r
  have n3 := hΓ.rot_rot_ne_rot r
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq hd with rfl | rfl | rfl <;>
    simp [FusionVertex.leg, FusionVertex.seenPos, FusionVertex.dart, ho, o1, o2, n1, n2, n3]

variable {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false) (hxv : Γ.vert x.1 = Γ.vert r)
include hx hxv

/-- The moves of a visit at a fusion vertex mirror, run backwards, the steps of a walk from the
exit to the entry. -/
theorem exists_fusionVisitWalk :
    ∃ w : Walk (FusionVertex.leg Γ r (L.exitPoint x).1, true) (FusionVertex.leg Γ r x.1, true),
      (w.steps.map (FusionVertex.mirrorStep Γ r)).reverse =
        (L.visitSteps b x).filterMap Sum.getLeft? := by
  refine exists_mirrorWalk_of_isEndWalk hΓ _ _ _ ?_
  rw [mirrorPos_leg hΓ hr ho hxv, mirrorPos_leg hΓ hr ho ((L.vert_exitPoint hx).trans hxv)]
  exact visitSteps_isEndWalk hΓ hx

omit hxv in
/-- **The matrix of a visit at a fusion vertex**, between trees with the same labels outside the
end: the scalar of its turns and the twist of its walk times the matrix of the walk of the dual
string between bent junctions. -/
theorem visitMatrix_place {s s' : M} (q : T.V s' s T.one)
    {w : Walk (FusionVertex.leg Γ r (L.exitPoint x).1, true) (FusionVertex.leg Γ r x.1, true)}
    (hw : (w.steps.map (FusionVertex.mirrorStep Γ r)).reverse =
      (L.visitSteps b x).filterMap Sum.getLeft?)
    {u a c : M} (t : FusionVertex.Tree T s (FusionVertex.leg Γ r x.1, true) u a c)
    (t' : FusionVertex.Tree T s (FusionVertex.leg Γ r (L.exitPoint x).1, true) u a c) :
    L.visitMatrix T B b s x (FusionVertex.place T s t') (FusionVertex.place T s t) =
      turnFactor B s (L.visitSteps b x) * FusionVertex.walkScalar B s w *
        (FusionVertex.bendTree q (FusionVertex.leg Γ r (L.exitPoint x).1, true) u a c *
          w.coeff B s' u a c *
            (FusionVertex.bendTree q (FusionVertex.leg Γ r x.1, true) u a c)ᴴ) t' t := by
  let K : M × M × M := (u, a, c)
  let bend : ∀ (Q : Pos) (K : M × M × M), Matrix (FusionVertex.Tree T s Q K.1 K.2.1 K.2.2)
      (SplittingVertex.Tree T s' Q K.1 K.2.1 K.2.2) ℂ := fun Q K =>
    FusionVertex.bendTree q Q K.1 K.2.1 K.2.2
  have h := congrArg (fun N => N * (blockDiagonal' fun K => (bend _ K)ᴴ))
    (FusionVertex.prod_localStep_mul_trees hΓ hr ho B q w)
  simp only [Matrix.mul_assoc, Matrix.smul_mul, ← blockDiagonal'_mul, bend,
    FusionVertex.bendTree_mul_conjTranspose] at h
  erw [blockDiagonal'_one, Matrix.mul_one] at h
  have h' := congrFun (congrFun h (FusionVertex.place T s t')) ⟨K, t⟩
  rw [PlaquetteCurves.visitMatrix, prod_localStep_eq B s _ _ _ (visitSteps_isEndWalk hΓ hx),
    ← hw, List.map_reverse, List.reverse_reverse, List.map_map, Matrix.smul_apply, smul_eq_mul,
    mul_assoc]
  congr 1
  rw [Matrix.mul_apply, Finset.sum_eq_single (FusionVertex.place T s t) (fun Y _ hY => by
    rw [FusionVertex.submatrix_one_right_apply]
    erw [if_neg hY]
    rw [mul_zero]) (by simp), FusionVertex.submatrix_one_right_apply] at h'
  erw [if_pos rfl, mul_one] at h'
  refine h'.trans ?_
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.sum_eq_single ⟨K, t'⟩,
    FusionVertex.submatrix_one_right_apply]
  · erw [if_pos rfl]
    rw [one_mul, blockDiagonal'_apply_eq, Matrix.mul_assoc]
  · intro k _ hk
    rw [FusionVertex.submatrix_one_right_apply]
    erw [if_neg fun e : FusionVertex.place T s t' = FusionVertex.placeAll T s _ k =>
      hk (FusionVertex.placeAll_injective _ (a₁ := ⟨K, t'⟩) e).symm]
    rw [zero_mul]
  · simp

/-- A non-zero entry of a visit at a fusion vertex from a pair that fits at the entry is between
trees with the same labels outside the end. -/
theorem exists_place_of_visitMatrix_ne_zero {s : M} {X X' : FusionVertex.Pairs T}
    (hf : T.Fits Γ b s (x.1, decide (b.1 (Γ.edge x.1) = x.1)) X)
    (h : L.visitMatrix T B b s x X' X ≠ 0) :
    ∃ (u a c : M) (t : FusionVertex.Tree T s (FusionVertex.leg Γ r x.1, true) u a c)
      (t' : FusionVertex.Tree T s (FusionVertex.leg Γ r (L.exitPoint x).1, true) u a c),
      FusionVertex.place T s t = X ∧ FusionVertex.place T s t' = X' := by
  obtain ⟨g1, -, g3⟩ := fits_of_visitMatrix_ne_zero hΓ hx h
  have hf' := g1.1 hf
  rw [← mirrorPos_leg hΓ hr ho hxv] at hf g3
  rw [← mirrorPos_leg hΓ hr ho ((L.vert_exitPoint hx).trans hxv)] at hf' g3
  have hl : ∀ d, Γ.vert d = Γ.vert r → Γ.vert d = Γ.vert x.1 := fun d hd => hd.trans hxv.symm
  obtain ⟨t, ht⟩ := FusionVertex.exists_place_eq hΓ hr ho hf (_, _, _) rfl rfl rfl
  obtain ⟨t', ht'⟩ := FusionVertex.exists_place_eq hΓ hr ho hf' (_, _, _) (g3 r (hl _ rfl))
    (g3 (Γ.rot r) (hl _ (Γ.vert_rot_apply r)))
    (g3 (Γ.rot (Γ.rot r)) (hl _ ((Γ.vert_rot_apply _).trans (Γ.vert_rot_apply r))))
  exact ⟨_, _, _, t, t', ht, ht'⟩

end LatticeConjectures
