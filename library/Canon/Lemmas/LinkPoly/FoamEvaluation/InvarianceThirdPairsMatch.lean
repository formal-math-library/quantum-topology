/-
The upper pairs and the lower corners of the two cubes in the ambient diagram.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdPairsSplit
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdPlaces

/-!
# Matching the pairs of the two cubes

Among five local crossings `p`, `q`, `r`, `s`, `t` the lower cube stands on `p`, `q`, `r` and the
upper one on `q`, `r`, `s`.  The pair `q`, `r` and the corners `r` and none are the same choices in
both.  The turn from `q` to `s` matches the other lower corner and the two turns, first from `q`
to `s` and then from `p` to `r`, match the other pair.  These are natural isomorphisms, and when
the sections are those of the two splittings they commute with the steps out of the pairs and out
of the lower corners.

* `GlFoam.DrawnDiagram.PairTurns`: the turns, with the isomorphisms `b`, `ab`, `c`, `bc`, `none`.
* `GlFoam.DrawnDiagram.PairTurns.ab_step`, `GlFoam.DrawnDiagram.PairTurns.bc_step`,
  `GlFoam.DrawnDiagram.PairTurns.bot_step`: the six equations.
* `GlFoam.DrawnDiagram.PairTurns.isNatural_pairs`,
  `GlFoam.DrawnDiagram.PairTurns.isNatural_singles`, `GlFoam.DrawnDiagram.PairTurns.symm_part`:
  naturality.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace BraidCorner

/-- The choice of a corner of the lower cube among five crossings. -/
theorem choice_lowerThree (x : BraidCorner) :
    x.choice lowerThree = ![x.mask 0, x.mask 1, x.mask 2, 0, 0] := by
  funext A
  fin_cases A
  · exact x.choice_apply lowerThree 0
  · exact x.choice_apply lowerThree 1
  · exact x.choice_apply lowerThree 2
  · exact x.choice_of_forall_ne lowerThree (by decide)
  · exact x.choice_of_forall_ne lowerThree (by decide)

/-- The choice of a corner of the upper cube among five crossings. -/
theorem choice_upperThree (x : BraidCorner) :
    x.choice upperThree = ![0, x.mask 0, x.mask 1, x.mask 2, 0] := by
  funext A
  fin_cases A
  · exact x.choice_of_forall_ne upperThree (by decide)
  · exact x.choice_apply upperThree 0
  · exact x.choice_apply upperThree 1
  · exact x.choice_apply upperThree 2
  · exact x.choice_of_forall_ne upperThree (by decide)

end BraidCorner

namespace DrawnDiagram

variable {p : ℕ} {D : DrawnDiagram} (hD : ∀ x, D.colour x = 1)
  (g : Fin p ⊕ Fin 5 ≃ Fin D.numCrossings) (N : ℕ) (k : Type) [CommRing k]

/-- The turns from the second to the fourth and from the first to the third crossing, with maps
back. -/
structure PairTurns where
  /-- The four crossings are positive. -/
  positive : ∀ A : Fin 5, A ≠ 4 → D.IsPositive (g (.inr A))
  /-- The sections from the second to the fourth crossing. -/
  upper : NaturalSection D N k (g (.inr 1)) (g (.inr 2)) (g (.inr 3))
  /-- Their maps back. -/
  upperBack : upper.TurnBack
  /-- The sections from the first to the third crossing. -/
  lower : NaturalSection D N k (g (.inr 0)) (g (.inr 1)) (g (.inr 2))
  /-- Their maps back. -/
  lowerBack : lower.TurnBack

variable {hD g N k}

/-- The state of local choices over outer ones. -/
noncomputable abbrev localState (hD : ∀ x, D.colour x = 1)
    (g : Fin p ⊕ Fin 5 ≃ Fin D.numCrossings) (o : Fin p → Fin 2) (l : Fin 5 → Fin 2) :
    D.State :=
  splitState hD g (o, l)

namespace PairTurns

variable (P : PairTurns g N k) (o o' : Fin p → Fin 2)

open BraidCorner

include P

/-- A step between local choices. -/
theorem step {l l' : Fin 5 → Fin 2} (A : Fin 5)
    (h : A ≠ 4 ∧ l A = 1 ∧ l' A = 0 ∧ ∀ B, B ≠ A → l' B = l B) :
    D.IsStepAt (g (.inr A)) (localState hD g o l) (localState hD g o l') :=
  isStepAt_local o (P.positive A h.1) h.2.1 h.2.2.1 h.2.2.2

/-- The step from `p`, `q`, `s` to the pair `p`, `q`. -/
theorem step_pqs : D.IsStepAt (g (.inr 3)) (localState hD g o ![1, 1, 0, 1, 0])
    (localState hD g o (ab.choice lowerThree)) :=
  P.step o 3 (by rw [choice_lowerThree]; decide)

/-- The step from `p`, `r`, `s` to the pair `r`, `s`. -/
theorem step_prs : D.IsStepAt (g (.inr 0)) (localState hD g o ![1, 0, 1, 1, 0])
    (localState hD g o (bc.choice upperThree)) :=
  P.step o 0 (by rw [choice_upperThree]; decide)

/-- The step from `q`, `s` to `q` of the lower cube. -/
theorem step_qs : D.IsStepAt (g (.inr 3)) (localState hD g o (ac.choice upperThree))
    (localState hD g o (BraidCorner.b.choice lowerThree)) :=
  P.step o 3 (by rw [choice_upperThree, choice_lowerThree]; decide)

/-- The step from `q`, `s` to `s`. -/
theorem step_qs' : D.IsStepAt (g (.inr 1)) (localState hD g o (ac.choice upperThree))
    (localState hD g o (BraidCorner.c.choice upperThree)) :=
  P.step o 1 (by rw [choice_upperThree, choice_upperThree]; decide)

omit P in
/-- The thick crossings of the middle states of the turns. -/
theorem val_middle :
    ((localState hD g o (ac.choice upperThree) (g (.inr 1)) : ℕ) = 1 ∧
      (localState hD g o (ac.choice upperThree) (g (.inr 2)) : ℕ) = 0) ∧
    ((localState hD g o ![1, 1, 0, 1, 0] (g (.inr 1)) : ℕ) = 1 ∧
      (localState hD g o ![1, 1, 0, 1, 0] (g (.inr 2)) : ℕ) = 0) ∧
    ((localState hD g o ![1, 0, 1, 1, 0] (g (.inr 0)) : ℕ) = 1 ∧
      (localState hD g o ![1, 0, 1, 1, 0] (g (.inr 1)) : ℕ) = 0) :=
  ⟨⟨val_local o (v := 1) (by rw [choice_upperThree]; decide),
    val_local o (v := 0) (by rw [choice_upperThree]; decide)⟩,
    ⟨val_local o (v := 1) (by decide), val_local o (v := 0) (by decide)⟩,
    ⟨val_local o (v := 1) (by decide), val_local o (v := 0) (by decide)⟩⟩

omit P in
/-- The choices that both cubes share. -/
theorem choice_eq : bc.choice lowerThree = ab.choice upperThree ∧
    BraidCorner.c.choice lowerThree = BraidCorner.b.choice upperThree ∧
    BraidCorner.none.choice lowerThree = BraidCorner.none.choice upperThree := by
  simp only [choice_lowerThree, choice_upperThree]
  decide

/-- The lower corner `q` goes to `s` by a turn. -/
noncomputable def b : CornerSpace hD g lowerThree N k o .b ≃ₗ[SymPoly N k]
    CornerSpace hD g upperThree N k o .c :=
  P.upperBack.equiv (P.step_qs o) (P.step_qs' o) (val_middle o).1.1 (val_middle o).1.2

/-- The pair `p`, `q` goes to `r`, `s` by two turns. -/
noncomputable def ab : CornerSpace hD g lowerThree N k o .ab ≃ₗ[SymPoly N k]
    CornerSpace hD g upperThree N k o .bc :=
  (P.upperBack.equiv (P.step_pqs o)
    (P.step o 1 (l' := ![1, 0, 0, 1, 0]) (by decide)) (val_middle o).2.1.1
    (val_middle o).2.1.2).trans
  (P.lowerBack.equiv (P.step o 2 (l := ![1, 0, 1, 1, 0]) (by decide)) (P.step_prs o)
    (val_middle o).2.2.1 (val_middle o).2.2.2)

variable (hD g N k) in
omit P in
/-- The pair `q`, `r` is shared. -/
noncomputable def bc : CornerSpace hD g lowerThree N k o .bc ≃ₗ[SymPoly N k]
    CornerSpace hD g upperThree N k o .ab :=
  stateCast N k (congrArg (localState hD g o) choice_eq.1)

variable (hD g N k) in
omit P in
/-- The corner `r` is shared. -/
noncomputable def c : CornerSpace hD g lowerThree N k o .c ≃ₗ[SymPoly N k]
    CornerSpace hD g upperThree N k o .b :=
  stateCast N k (congrArg (localState hD g o) choice_eq.2.1)

variable (hD g N k) in
omit P in
/-- The corner without thick edges is shared. -/
noncomputable def none : CornerSpace hD g lowerThree N k o .none ≃ₗ[SymPoly N k]
    CornerSpace hD g upperThree N k o .none :=
  stateCast N k (congrArg (localState hD g o) choice_eq.2.2)

variable {hpos : ∀ i, D.IsPositive (g (.inr (lowerThree i)))}
  {hpos' : ∀ i, D.IsPositive (g (.inr (upperThree i)))}
  (S : CubeSplitting (hD := hD) N k hpos) (S' : CubeSplitting (hD := hD) N k hpos')

/-- **The pair `p`, `q` downwards.** -/
theorem ab_step
    (hG : ∀ h ha hb, S.G o = P.lower.G
      (z := localState hD g o (BraidCorner.ac.choice lowerThree))
      (z' := localState hD g o (BraidCorner.a.choice lowerThree)) h ha hb) :
    (∀ x, (S'.cube o).bcB (P.ab o x) = P.b o ((S.cube o).abA x)) ∧
      ∀ x, (S'.cube o).bcC (P.ab o x) =
        c hD g N k o
          ((S.cube o).acA ((S.cube o).G ((S.cube o).abB x))) := by
  have hne : ∀ {A B : Fin 5}, A ≠ B → g (.inr A) ≠ g (.inr B) := fun h e =>
    h (Sum.inr.inj (g.injective e))
  obtain ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, ⟨a₃, b₃⟩⟩ := val_middle (hD := hD) (g := g) o
  constructor <;> intro x
  · exact P.upper.step_pair_first P.lower (hne (by decide)) (hne (by decide)) _ _ _ _
      (isStepAt_drop hpos' (show IsDrop 1 BraidCorner.bc BraidCorner.c by decide))
      (isStepAt_drop hpos (show IsDrop 0 BraidCorner.ab BraidCorner.b by decide)) _ _
      (P.step o 0 (by rw [choice_upperThree]; decide))
      (P.step o 0 (by rw [choice_upperThree]; decide)) a₂ b₂ a₃ b₃ a₁ b₁ x
  · have e := P.upper.step_pair_second P.lower (hne (by decide)) (hne (by decide))
      (hne (by decide)) (P.step_pqs o) (P.step o 1 (l' := ![1, 0, 0, 1, 0]) (by decide))
      (P.step o 2 (l := ![1, 0, 1, 1, 0]) (by decide)) (P.step_prs o)
      (isStepAt_drop hpos' (show IsDrop 2 BraidCorner.bc BraidCorner.b by decide))
      (isStepAt_drop hpos (show IsDrop 1 BraidCorner.ab BraidCorner.a by decide))
      (zPR := localState hD g o (BraidCorner.ac.choice lowerThree))
      (P.step o 2 (by rw [choice_lowerThree, choice_lowerThree]; decide))
      (P.step o 0 (by rw [choice_lowerThree, choice_upperThree]; decide))
      (P.step o 3 (by rw [choice_lowerThree]; decide))
      (P.step o 3 (by rw [choice_lowerThree]; decide)) a₂ b₂ a₃ b₃
      (val_local o (v := 1) (by rw [choice_lowerThree]; decide))
      (val_local o (v := 0) (by rw [choice_lowerThree]; decide)) x
    refine e.trans ?_
    show _ = c hD g N k o (cubeMap N k hpos
      (show IsDrop 0 BraidCorner.ac BraidCorner.c by decide)
      (S.G o (cubeMap N k hpos (show IsDrop 1 BraidCorner.ab BraidCorner.a by decide) x)))
    rw [hG (P.step o 2 (by rw [choice_lowerThree, choice_lowerThree]; decide))
      (val_local o (v := 1) (by rw [choice_lowerThree]; decide))
      (val_local o (v := 0) (by rw [choice_lowerThree]; decide))]
    simp only [NaturalSection.turn, LinearMap.comp_apply]
    exact foamMap_eq_stateCast (congrArg (localState hD g o) choice_eq.2.1) _ _ _

/-- **The pair `q`, `r` downwards.** -/
theorem bc_step
    (hG : ∀ h ha hb, S'.G o = P.upper.G
      (z := localState hD g o (BraidCorner.ac.choice upperThree))
      (z' := localState hD g o (BraidCorner.a.choice upperThree)) h ha hb) :
    (∀ x, (S'.cube o).acA ((S'.cube o).G ((S'.cube o).abB (bc hD g N k o x))) =
        P.b o ((S.cube o).bcC x)) ∧
      ∀ x, (S'.cube o).abA (bc hD g N k o x) = c hD g N k o ((S.cube o).bcB x) := by
  constructor <;> intro x
  · have hq : BraidCorner.b.choice lowerThree = BraidCorner.a.choice upperThree := by
      simp only [choice_lowerThree, choice_upperThree]; decide
    show cubeMap N k hpos' (show IsDrop 0 BraidCorner.ac BraidCorner.c by decide)
      (S'.G o (cubeMap N k hpos' (show IsDrop 1 BraidCorner.ab BraidCorner.a by decide)
        (bc hD g N k o x))) = _
    rw [hG (P.step o 3 (by rw [choice_upperThree, choice_upperThree]; decide))
      (val_middle o).1.1 (val_middle o).1.2]
    rw [show cubeMap N k hpos' (show IsDrop 1 BraidCorner.ab BraidCorner.a by decide)
        (bc hD g N k o x) = stateCast N k (congrArg (localState hD g o) hq)
          (cubeMap N k hpos (show IsDrop 2 BraidCorner.bc BraidCorner.b by decide) x) from
      foamMap_stateCast _ _ _ _ x]
    exact P.upper.turn_stateCast rfl _ rfl (P.step_qs o) (P.step_qs' o) _ _ _ _ _ _ _
  · exact foamMap_stateCast _ _ _ _ x

/-- **The lower corners downwards.** -/
theorem bot_step :
    (∀ x, (S'.cube o).cC (P.b o x) = none hD g N k o ((S.cube o).bB x)) ∧
      ∀ x, (S'.cube o).bB (c hD g N k o x) = none hD g N k o ((S.cube o).cC x) := by
  constructor <;> intro x
  · refine (P.upper.step_turn (P.step_qs o) (P.step_qs' o) (val_middle o).1.1 (val_middle o).1.2
      (isStepAt_drop hpos' (show IsDrop 2 BraidCorner.c BraidCorner.none by decide))
      (P.step o 1 (by rw [choice_lowerThree, choice_upperThree]; decide)) x).trans ?_
    exact foamMap_stateCast rfl (congrArg (localState hD g o) choice_eq.2.2) _ _ x
  · exact foamMap_stateCast _ _ _ _ x

omit P in
/-- A step at an outer crossing is one at every local choice. -/
theorem step_outer {o o' : Fin p → Fin 2} {c : Fin p} {l : Fin 5 → Fin 2}
    (h : D.IsStepAt (g (.inl c)) (localState hD g o l) (localState hD g o' l))
    (l' : Fin 5 → Fin 2) :
    D.IsStepAt (g (.inl c)) (localState hD g o l') (localState hD g o' l') :=
  (isStepAt_outer_iff hD g).2 ((isStepAt_outer_iff hD g).1 h)

omit P in
/-- An outer crossing is no local one. -/
theorem inl_ne (c : Fin p) (A : Fin 5) : g (.inl c) ≠ g (.inr A) := fun h =>
  Sum.inl_ne_inr (g.injective h)

/-- **The turned pair is natural.** -/
theorem isNatural_ab : IsNaturalPart (cubeFamily hD g lowerThree N k)
    (cubeFamily hD g upperThree N k) (cubeStep hD g lowerThree N k)
    (cubeStep hD g upperThree N k) fun o => (P.ab (hD := hD) o).toLinearMap := by
  refine isNaturalPart_of_steps hD g lowerThree N k (fun o => (P.ab (hD := hD) o).toLinearMap)
    (fun o j a ha => ?_) fun c o o' h h' a => ?_
  · exact P.lower.turn_mem_part _ _ _ _ (P.upper.turn_mem_part _ _ _ _ ha)
  · have e₁ := P.upper.turn_step (inl_ne c 1) (inl_ne c 2) (inl_ne c 3) (P.step_pqs o)
      (P.step o 1 (l' := ![1, 0, 0, 1, 0]) (by decide)) (P.step_pqs o')
      (P.step o' 1 (by decide)) (val_middle o).2.1.1 (val_middle o).2.1.2
      (val_middle o').2.1.1 (val_middle o').2.1.2 (step_outer h _) h
      (step_outer h ![1, 0, 0, 1, 0]) a
    have e₂ := P.lower.turn_step (inl_ne c 0) (inl_ne c 1) (inl_ne c 2)
      (P.step o 2 (l := ![1, 0, 1, 1, 0]) (l' := ![1, 0, 0, 1, 0]) (by decide)) (P.step_prs o)
      (P.step o' 2 (by decide)) (P.step_prs o') (val_middle o).2.2.1 (val_middle o).2.2.2
      (val_middle o').2.2.1 (val_middle o').2.2.2 (step_outer h _) (step_outer h _) h'
      (P.upper.turn (P.step_pqs o) (P.step o 1 (by decide)) (val_middle o).2.1.1
        (val_middle o).2.1.2 a)
    exact (congrArg _ e₁).trans e₂

/-- **The turned corner is natural.** -/
theorem isNatural_b : IsNaturalPart (cubeFamily hD g lowerThree N k)
    (cubeFamily hD g upperThree N k) (cubeStep hD g lowerThree N k)
    (cubeStep hD g upperThree N k) fun o => (P.b (hD := hD) o).toLinearMap := by
  refine isNaturalPart_of_steps hD g lowerThree N k (fun o => (P.b (hD := hD) o).toLinearMap)
    (fun o j a ha => ?_) fun c o o' h h' a => ?_
  · exact P.upper.turn_mem_part _ _ _ _ ha
  · exact P.upper.turn_step (inl_ne c 1) (inl_ne c 2) (inl_ne c 3) (P.step_qs o) (P.step_qs' o)
      (P.step_qs o') (P.step_qs' o') (val_middle o).1.1 (val_middle o).1.2
      (val_middle o').1.1 (val_middle o').1.2 (step_outer h _) h h' a

omit P in
/-- The identification of a choice that both cubes share is natural. -/
theorem isNatural_stateCast {x y : BraidCorner} (hl : x.choice lowerThree = y.choice upperThree) :
    IsNaturalPart (cubeFamily hD g lowerThree N k) (cubeFamily hD g upperThree N k)
      (cubeStep hD g lowerThree N k) (cubeStep hD g upperThree N k)
      fun o => (stateCast N k (congrArg (localState hD g o) hl)).toLinearMap := by
  refine isNaturalPart_of_steps hD g lowerThree N k
    (fun o => (stateCast N k (congrArg (localState hD g o) hl)).toLinearMap)
    (fun o j a ha => (stateCast_mem_part_iff _).2 ha) fun c o o' h h' a => ?_
  exact (foamMap_stateCast _ _ h h' a).symm

/-- **The maps of the upper pairs are natural.** -/
theorem isNatural_pairs :
    IsNaturalPart (cubeFamily hD g lowerThree N k) (cubeFamily hD g upperThree N k)
        (cubeStep hD g lowerThree N k) (cubeStep hD g upperThree N k)
        (fun o => (P.ab (hD := hD) o).toLinearMap) ∧
      IsNaturalPart (cubeFamily hD g lowerThree N k) (cubeFamily hD g upperThree N k)
        (cubeStep hD g lowerThree N k) (cubeStep hD g upperThree N k)
        fun o => (bc hD g N k o).toLinearMap :=
  ⟨P.isNatural_ab, isNatural_stateCast choice_eq.1⟩

/-- **The maps of the lower corners are natural.** -/
theorem isNatural_singles :
    IsNaturalPart (cubeFamily hD g lowerThree N k) (cubeFamily hD g upperThree N k)
        (cubeStep hD g lowerThree N k) (cubeStep hD g upperThree N k)
        (fun o => (P.b (hD := hD) o).toLinearMap) ∧
      IsNaturalPart (cubeFamily hD g lowerThree N k) (cubeFamily hD g upperThree N k)
        (cubeStep hD g lowerThree N k) (cubeStep hD g upperThree N k)
        (fun o => (c hD g N k o).toLinearMap) ∧
      IsNaturalPart (cubeFamily hD g lowerThree N k) (cubeFamily hD g upperThree N k)
        (cubeStep hD g lowerThree N k) (cubeStep hD g upperThree N k)
        fun o => (none hD g N k o).toLinearMap :=
  ⟨P.isNatural_b, isNatural_stateCast choice_eq.2.1, isNatural_stateCast choice_eq.2.2⟩

omit P in
/-- The inverse of the identification of a shared choice keeps the parts. -/
theorem stateCast_symm_mem_part {x y : BraidCorner}
    (hl : x.choice lowerThree = y.choice upperThree) (o : Fin p → Fin 2) (j : ℤ)
    (v : CornerSpace hD g upperThree N k o y)
    (hv : v ∈ (cubeFamily hD g upperThree N k).part o y j) :
    (stateCast N k (congrArg (localState hD g o) hl)).symm v ∈
      (cubeFamily hD g lowerThree N k).part o x j :=
  (stateCast_mem_part_iff _).1 (by rwa [LinearEquiv.apply_symm_apply])

/-- **Their inverses keep the parts.** -/
theorem symm_part :
    (∀ o j y, y ∈ (cubeFamily hD g upperThree N k).part o .bc j →
        (P.ab o).symm y ∈ (cubeFamily hD g lowerThree N k).part o .ab j) ∧
      (∀ o j y, y ∈ (cubeFamily hD g upperThree N k).part o .ab j →
        (bc hD g N k o).symm y ∈ (cubeFamily hD g lowerThree N k).part o .bc j) ∧
      (∀ o j y, y ∈ (cubeFamily hD g upperThree N k).part o .c j →
        (P.b o).symm y ∈ (cubeFamily hD g lowerThree N k).part o .b j) ∧
      (∀ o j y, y ∈ (cubeFamily hD g upperThree N k).part o .b j →
        (c hD g N k o).symm y ∈ (cubeFamily hD g lowerThree N k).part o .c j) ∧
      ∀ o j y, y ∈ (cubeFamily hD g upperThree N k).part o .none j →
        (none hD g N k o).symm y ∈ (cubeFamily hD g lowerThree N k).part o .none j := by
  refine ⟨fun o j y hy => ?_, stateCast_symm_mem_part choice_eq.1, fun o j y hy => ?_,
    stateCast_symm_mem_part choice_eq.2.1, stateCast_symm_mem_part choice_eq.2.2⟩
  · rw [ab, LinearEquiv.symm_trans_apply]
    exact P.upperBack.symm_mem_part _ _ _ _ (P.lowerBack.symm_mem_part _ _ _ _ hy)
  · exact P.upperBack.symm_mem_part _ _ _ _ hy

end PairTurns

end DrawnDiagram

end GlFoam
