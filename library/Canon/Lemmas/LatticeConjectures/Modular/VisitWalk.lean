/-
The matrix of a visit of a plaquette curve at a splitting vertex.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingVisit
import Canon.Lemmas.LatticeConjectures.Modular.VisitBend
import Canon.Lemmas.LatticeConjectures.Modular.VisitSupport

/-!
# A visit of a plaquette curve as a walk round a splitting vertex

Whatever the cellulation, the moves of a visit at a splitting vertex follow each other from the
left of the edge of the entry to the left of the edge of the exit, so they are the steps of a walk
round the vertex; the turns on the middles contribute a scalar. The matrix of the visit is that
scalar times the matrix of the walk, and so an amplitude of the natural family of the walk. A
visit that only turns has the walk without steps.

## Main definitions

* `LatticeConjectures.turnFactor`: the scalar of the turns among some steps.

## Main results

* `LatticeConjectures.exists_visitWalk`: the walk of a visit.
* `LatticeConjectures.visitMatrix_treePair`: the matrix of a visit in trees.
* `LatticeConjectures.exists_treePair_of_visitMatrix_ne_zero`: it has no other entries between
  fitting pairs.
* `LatticeConjectures.smul_visitFamily_amplitude`: it is the amplitude of the family of its walk.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB FusionTheory FusionTheory.SplittingVertex
  LatticeConjectures.PlaquetteCurves LatticeConjectures.Modular

universe u

namespace LatticeConjectures

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {T : FusionTheory M} (B : T.Braiding)

/-- The scalar of the turns among some steps: a turn gives the conjugate twist in the top sheet
and the twist in the bottom one. -/
noncomputable def turnFactor (s : M) : List (LoopStep D) → ℂ
  | [] => 1
  | Sum.inr (Sum.inl top) :: l =>
    (if top then star (T.topologicalSpin B s) else T.topologicalSpin B s) * turnFactor s l
  | _ :: l => turnFactor s l

omit [Fintype D] [DecidableEq D] in
/-- The scalar of the turns is multiplicative. -/
theorem turnFactor_append (s : M) : ∀ l l' : List (LoopStep D),
    turnFactor B s (l ++ l') = turnFactor B s l * turnFactor B s l'
  | [], _ => (one_mul _).symm
  | Sum.inr (Sum.inl _) :: l, l' => by
    simp [turnFactor, turnFactor_append s l l', mul_assoc]
  | Sum.inl _ :: l, l' => by simp [turnFactor, turnFactor_append s l l']
  | Sum.inr (Sum.inr _) :: l, l' => by simp [turnFactor, turnFactor_append s l l']

omit [DecidableEq D] in
/-- A slide leaves a dart at its left, seen from the vertex. -/
theorem seenPos_slide_src (r : D) (l : Leg) :
    seenPos Γ r (Step.slide l).src = (dartOf Γ r l, true) := by
  cases l <;> rfl

omit [DecidableEq D] in
/-- A swing leaves a dart at its right and reaches it at its left. -/
theorem seenPos_swing (r : D) (l : Leg) (o back : Bool) :
    seenPos Γ r (Step.swing l o back).src = (dartOf Γ r l, false) ∧
      seenPos Γ r (Step.swing l o back).tgt = (dartOf Γ r l, true) := by
  cases l <;> exact ⟨rfl, rfl⟩

variable {r : D} (hΓ : Γ.IsTrivalent)
include hΓ

omit [DecidableEq D] in
/-- A slide reaches the next dart at its right. -/
theorem seenPos_slide_tgt (r : D) (l : Leg) :
    seenPos Γ r (Step.slide l).tgt = (Γ.rot (dartOf Γ r l), false) := by
  rw [rot_dartOf hΓ]
  cases l <;> rfl

omit [DecidableEq D] in
/-- A position is what is seen of it. -/
theorem seenPos_injective (r : D) : Function.Injective (seenPos Γ r) := by
  rintro ⟨l, c⟩ ⟨l', c'⟩ h
  obtain rfl := dartOf_injective hΓ r (congrArg Prod.fst h)
  have h' := congrArg Prod.snd h
  cases l <;> simp_all [seenPos]

omit [DecidableEq D] in
/-- Moves that follow each other at a vertex are the steps of a walk round it. -/
theorem exists_walk_of_isEndWalk : ∀ (l : List (LoopStep D)) (P Q : Pos),
    IsEndWalk Γ (seenPos Γ r P) (seenPos Γ r Q) l →
      ∃ w : Walk P Q, w.steps.map (localOf Γ r) = l.filterMap Sum.getLeft?
  | [], P, Q, h => by
    obtain rfl := seenPos_injective hΓ r h
    exact ⟨.nil P, rfl⟩
  | Sum.inl (Sum.inl d) :: l, P, Q, h => by
    obtain ⟨hP, h⟩ := h
    have hd : dartOf Γ r P.1 = d := congrArg Prod.fst hP
    obtain ⟨k, hk⟩ : ∃ k, k = P.1 := ⟨_, rfl⟩
    rw [← hk] at hd
    obtain rfl : P = (Step.slide k).src := seenPos_injective hΓ r
      (hP.trans (by rw [seenPos_slide_src, hd]))
    rw [← hd, ← seenPos_slide_tgt hΓ] at h
    obtain ⟨w, hw⟩ := exists_walk_of_isEndWalk l _ _ h
    exact ⟨.cons _ w, by simp [Walk.steps, hw, localOf, ← hd]⟩
  | Sum.inl (Sum.inr (d, o, back)) :: l, P, Q, h => by
    obtain ⟨hP, h⟩ := h
    have hd : dartOf Γ r P.1 = d := congrArg Prod.fst hP
    obtain ⟨k, hk⟩ : ∃ k, k = P.1 := ⟨_, rfl⟩
    rw [← hk] at hd
    obtain rfl : P = (Step.swing k o back).src := seenPos_injective hΓ r
      (hP.trans (by rw [(seenPos_swing r _ o back).1, hd]))
    rw [← hd, ← (seenPos_swing (Γ := Γ) r _ o back).2] at h
    obtain ⟨w, hw⟩ := exists_walk_of_isEndWalk l _ _ h
    exact ⟨.cons _ w, by simp [Walk.steps, hw, localOf, ← hd]⟩
  | Sum.inr (Sum.inl _) :: l, P, Q, h => by
    obtain ⟨w, hw⟩ := exists_walk_of_isEndWalk l P Q h
    exact ⟨w, hw.trans (List.filterMap_cons_none rfl).symm⟩
  | Sum.inr (Sum.inr _) :: _, _, _, h => h.elim

variable {b : {dir : E → D // Γ.IsBranching dir}}

omit hΓ in
/-- The product of the matrices of steps without passages is the scalar of their turns times the
product of the matrices of the moves. -/
theorem prod_localStep_eq (s : M) : ∀ (l : List (LoopStep D)) (P Q : D × Bool),
    IsEndWalk Γ P Q l →
      ((l.map (PlaquetteCurves.localStep (Γ := Γ) T B b s)).reverse).prod =
        turnFactor B s l •
          (((l.filterMap Sum.getLeft?).map (T.localStep B Γ b s)).reverse).prod
  | [], _, _, _ => by simp [turnFactor]
  | Sum.inl (Sum.inl d) :: l, _, Q, h => by
    simp [turnFactor, prod_localStep_eq s l _ Q h.2, PlaquetteCurves.localStep,
      FusionTheory.localStep]
  | Sum.inl (Sum.inr (d, o, back)) :: l, _, Q, h => by
    simp [turnFactor, prod_localStep_eq s l _ Q h.2, PlaquetteCurves.localStep,
      FusionTheory.localStep]
  | Sum.inr (Sum.inl top) :: l, P, Q, h => by
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
      prod_localStep_eq s l P Q h, List.filterMap_cons_none rfl]
    cases top <;>
      simp [turnFactor, PlaquetteCurves.localStep, smul_smul, mul_comm]
  | Sum.inr (Sum.inr _) :: _, _, _, h => h.elim

variable {P : Type*} {L : PlaquetteCurves Γ P}
  (hr : Γ.IsRoot b.1 r) (hin : b.1 (Γ.edge r) ≠ r)
include hr hin

/-- The position of an end on the middle of an edge at the vertex. -/
theorem seenPos_legOf {d : D} (hd : Γ.vert d = Γ.vert r) :
    seenPos Γ r (legOf Γ r d, true) = (d, decide (b.1 (Γ.edge d) = d)) := by
  obtain ⟨l, rfl⟩ := exists_dartOf_eq hΓ hd
  cases l <;> simp [seenPos, legOf_dartOf hΓ, dir_dartOf_iff hr hin]

variable {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false) (hxv : Γ.vert x.1 = Γ.vert r)
include hx hxv

/-- The moves of a visit are the steps of a walk. -/
theorem exists_visitWalk :
    ∃ w : Walk (legOf Γ r x.1, true) (legOf Γ r (L.exitPoint x).1, true),
      w.steps.map (localOf Γ r) = (L.visitSteps b x).filterMap Sum.getLeft? := by
  refine exists_walk_of_isEndWalk hΓ _ _ _ ?_
  rw [seenPos_legOf hΓ hr hin hxv, seenPos_legOf hΓ hr hin ((L.vert_exitPoint hx).trans hxv)]
  exact visitSteps_isEndWalk hΓ hx

variable {w : Walk (legOf Γ r x.1, true) (legOf Γ r (L.exitPoint x).1, true)}
  (hw : w.steps.map (localOf Γ r) = (L.visitSteps b x).filterMap Sum.getLeft?)

omit hxv in
include hw in
/-- **The matrix of a visit in trees** is the scalar of its turns times the matrix of its walk. -/
theorem visitMatrix_treePair {s u a c : M} (t : Tree T s (legOf Γ r x.1, true) u a c)
    (t' : Tree T s (legOf Γ r (L.exitPoint x).1, true) u a c) :
    L.visitMatrix T B b s x (treePair t') (treePair t) =
      turnFactor B s (L.visitSteps b x) * w.coeff B s u a c t t' := by
  rw [PlaquetteCurves.visitMatrix, prod_localStep_eq B s _ _ _ (visitSteps_isEndWalk hΓ hx),
    ← hw, Matrix.smul_apply, smul_eq_mul, prod_localStep_treePair hΓ hr hin B]

/-- A non-zero entry from a pair that fits at the entry is between trees with the same labels
outside the end. -/
theorem exists_treePair_of_visitMatrix_ne_zero {s : M}
    {X X' : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)}
    (hf : T.Fits Γ b s (x.1, decide (b.1 (Γ.edge x.1) = x.1)) X)
    (h : L.visitMatrix T B b s x X' X ≠ 0) :
    ∃ (u a c : M) (t : Tree T s (legOf Γ r x.1, true) u a c)
      (t' : Tree T s (legOf Γ r (L.exitPoint x).1, true) u a c),
      treePair t = X ∧ treePair t' = X' := by
  obtain ⟨g1, -, g3⟩ := fits_of_visitMatrix_ne_zero hΓ hx h
  have hf' := g1.1 hf
  rw [← seenPos_legOf hΓ hr hin hxv] at hf g3
  rw [← seenPos_legOf hΓ hr hin ((L.vert_exitPoint hx).trans hxv)] at hf' g3
  have hl : ∀ l, Γ.vert (dartOf Γ r l) = Γ.vert x.1 := fun l => by
    cases l <;> simp [dartOf, Γ.vert_rot_apply, hxv]
  obtain ⟨t, ht⟩ := exists_treePair_eq hΓ hr hin hf rfl rfl rfl
  obtain ⟨t', ht'⟩ := exists_treePair_eq hΓ hr hin hf' (g3 _ (hl .root)) (g3 _ (hl .fst))
    (g3 _ (hl .snd))
  exact ⟨_, _, _, t, t', ht, ht'⟩

omit hxv in
include hw in
/-- **The matrix of a visit is an amplitude of the family of its walk**, the scalars of the turns
and the twist of the walk taken to the family, the weights of the two ends to the matrix. -/
theorem smul_visitFamily_amplitude {s u a c : M} (t : Tree T s (legOf Γ r x.1, true) u a c)
    (t' : Tree T s (legOf Γ r (L.exitPoint x).1, true) u a c) :
    (turnFactor B s (L.visitSteps b x) * w.phase B s) •
      ((exitVec .root t' ≫ exitObj T s (legOf Γ r (L.exitPoint x).1) .root ◁ entryVec .root t ≫
          (α_ _ _ _).inv) ≫
        (exitObj T s (legOf Γ r (L.exitPoint x).1) .root ⊗ entryObj T s (legOf Γ r x.1) .root) ◁
          splitting (t.state T).2.2.2 ≫
        (visitFamily B s w).app (simpleObj T (t.state T).1) (simpleObj T (t.state T).2.1) ≫
        (((α_ _ _ _).hom ≫ exitObj T s (legOf Γ r (L.exitPoint x).1) .fst ◁
              adjointHom (entryVec .fst t) ≫ adjointHom (exitVec .fst t')) ⊗ₘ
          ((α_ _ _ _).hom ≫ exitObj T s (legOf Γ r (L.exitPoint x).1) .snd ◁
              adjointHom (entryVec .snd t) ≫ adjointHom (exitVec .snd t'))) ≫
        adjointHom (splitting (t'.state T).2.2.2)) =
      (entryWeight t * L.visitMatrix T B b s x (treePair t') (treePair t) *
          exitWeight t') • 𝟙 (simpleObj T (t'.state T).2.2.1) := by
  refine (mul_smul _ _ _).trans
    ((congrArg (_ • ·) (visitFamily_amplitude B w t t')).trans ?_)
  rw [smul_smul, visitMatrix_treePair B hΓ hr hin hx hw]
  congr 1
  ring

end LatticeConjectures
