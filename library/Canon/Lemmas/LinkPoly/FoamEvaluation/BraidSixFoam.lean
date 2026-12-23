/-
The six-valent foam and its colourings.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidBigonColouring
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidSixFrame
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidSixLevels
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidWebStates
import Canon.Lemmas.LinkPoly.FoamEvaluation.LocalWalkContraction

/-!
# The six-valent foam

At a six-valent frame the program is a stack of five steps from the one resolution to the other.
Colourings of the two resolutions are joined by a colouring of the stack exactly if they agree
outside the frame and their three colours there are different, and then by one, whose pigments are
those of the chain of the roles.

* `GlFoam.BraidDrawing.IsSixFrame.exists_sixFoam`: the foam.
* `GlFoam.BraidDrawing.IsSixFrame.history_roles`: the histories between two colourings.
* `GlFoam.BraidDrawing.IsSixFrame.exists_colouring`,
  `GlFoam.BraidDrawing.IsSixFrame.colouring_unique`: the colourings.
-/

namespace GlFoam

namespace DrawnDiagram

open Triangulation

variable {D : DrawnDiagram} {N : ℕ} {ι : Type*} {c : ι → Fin D.numCrossings}
  {P : List (ChainStep ι)} {r r' : D.State} {g g' : D.Piece → ℕ} {hg : D.IsThinning r g}
  {hg' : D.IsThinning r' g'} {W : SlabFoam (D.pieceWeb hg) (D.pieceWeb hg')}

/-- A stack of steps has no decorations. -/
theorem IsChainFoam.numerator_eq_one (hW : IsChainFoam c hg hg' P W) :
    ∀ y : Colouring N W.toFoam, W.numerator y = 1 := by
  induction hW with
  | single s hs => exact (isPieceStep_slab _ _ hs).numerator
  | cons s hs hW ih =>
    intro y
    rw [SlabFoam.numerator_stack, (isPieceStep_slab _ _ hs).numerator, ih, one_mul]

end DrawnDiagram

namespace BraidSix

/-- Two colours are a renaming of two. -/
theorem exists_two_of_not_injective {C : Type*} {f : Fin 3 → C} (hf : ¬ Function.Injective f)
    {q q' : Fin 3} (hne : f q ≠ f q') :
    ∃ (g : Fin 3 → Fin 2) (f' : Fin 2 → C), Function.Injective f' ∧ f = f' ∘ g := by
  classical
  refine ⟨fun k => if f k = f q then 0 else 1, ![f q, f q'], ?_, funext fun k => ?_⟩
  · intro u v e
    fin_cases u <;> fin_cases v <;> simp_all
  · by_cases hk : f k = f q
    · simp [hk]
    simp only [Function.comp_apply, hk, if_false, Matrix.cons_val_one, Matrix.cons_val_zero]
    by_contra hk'
    refine hf fun u v e => ?_
    have key : ∀ u v k q q' : Fin 3, u ≠ v → k ≠ q → q ≠ q' → k ≠ q' →
        u = k ∧ v = q ∨ u = q ∧ v = k ∨ u = k ∧ v = q' ∨ u = q' ∧ v = k ∨ u = q ∧ v = q' ∨
          u = q' ∧ v = q := by
      decide
    by_contra huv
    rcases key u v k q q' huv (fun e => hk (congrArg f e)) (fun e => hne (congrArg f e))
      (fun e => hk' (congrArg f e)) with h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;>
      first | exact hk e | exact hk e.symm | exact hk' e | exact hk' e.symm | exact hne e |
        exact hne e.symm

end BraidSix

namespace BraidDrawing

open ChainStep LocalStep

namespace IsSixFrame

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {N : ℕ} {r r' : (diagram w).State}
  {c : Fin 4 → Fin w.length} {a p : ℕ} {back : Bool} (h : IsSixFrame w c a p back r r')

include h

/-- The frame is a frame of arcs. -/
theorem isArcFrame : (diagram w).IsArcFrame c BraidSix.next BraidSix.inner :=
  isArcFrame_six h.index h.letter

/-- The thicknesses at the frame. -/
theorem pieceThickness_inr (x : Fin 4) (k : Fin 8) :
    (diagram w).pieceThickness r (.inr (c x, k)) = BraidSix.thickness back x k := by
  rw [thickness_ladder, h.start, BraidSix.thickness]
  cases BraidSix.wideAt back x <;> fin_cases k <;> rfl

/-- **The six-valent foam.** -/
theorem exists_sixFoam : ∃ (r'' : (diagram w).State)
    (hg' : (diagram w).IsThinning r'' ((diagram w).pieceThickness r'))
    (W : SlabFoam ((diagram w).resolution r) ((diagram w).resolution r')),
      DrawnDiagram.IsChainFoam c ((diagram w).isThinning_pieceThickness r) hg'
        (BraidSix.program back) W := by
  have e := h.isArcFrame.chainThickness_eq_pieceThickness (rT := r') (r := r)
    (BraidSix.isProgram back) h.pieceThickness_inr
    (fun d hd => Fin.ext (by
      have hw := h.outside d hd
      rw [state_val w r' d, state_val w r d, hw]))
    (b := BraidSix.wideAt (!back))
    (fun x k => BraidSix.thicknessAt_length back x k)
    (fun x => by rw [state_val w r' (c x), h.finish]; cases BraidSix.wideAt (!back) x <;> rfl)
  obtain ⟨r'', hg', W, hW⟩ := DrawnDiagram.exists_chainFoam h.isArcFrame
    (BraidSix.isProgram back) ((diagram w).isThinning_pieceThickness r) h.pieceThickness_inr
    (List.ne_nil_of_length_pos (by rw [BraidSix.length_program]; omega))
  revert hg' W hW
  rw [e]
  intro hg' W hW
  exact ⟨r'', hg', W, hW⟩

/-- The colours at the frame as images of the tables. -/
theorem pieceColour_table (α : LevelColouring w N r) :
    (fun x k => pieceColour w N r α.1 (.inr (c x, k))) =
      fun x k => (BraidSix.table back (sixChoice c back α) x k).image (h.roles α) :=
  funext fun x => funext fun k => h.pieceColour_inr α x k

variable {α : LevelColouring w N r} {β : LevelColouring w N r'} {A : List (Fin N)}
  {κ : ℕ → (diagram w).Piece → Finset (Fin N)}
  (hκ : DrawnDiagram.IsPigmentHistory c ((diagram w).pieceThickness r) (BraidSix.program back) A κ)
  (h₀ : κ 0 = pieceColour w N r α.1) (h₅ : κ 5 = pieceColour w N r' β.1)

include hκ h₀ h₅

/-- A history keeps the colouring outside the frame. -/
theorem isMatched_of_history : IsMatched p α β :=
  fun l hl => levels_eq_of_history_six h.index h.letter hκ h₀ h₅ l hl

/-- The pigments of a history move the roles. -/
theorem canShiftAll_of_history :
    CanShiftAll (BraidSix.program back) A
        (fun x k => (BraidSix.table back (sixChoice c back α) x k).image (h.roles α)) ∧
      colourAt (BraidSix.program back) A
          (fun x k => (BraidSix.table back (sixChoice c back α) x k).image (h.roles α)) 5 =
        fun x k => (BraidSix.table (!back) (sixChoice c (!back) β) x k).image (h.roles α) := by
  obtain ⟨hs, hat⟩ := hκ.colourAt_eq h.isArcFrame (BraidSix.isProgram back)
    ((diagram w).isThinning_pieceThickness r) h.pieceThickness_inr
  have e := hat 5 (BraidSix.length_program back).ge
  rw [h₀, h.pieceColour_table] at hs e
  rw [h₅, h.symm.pieceColour_table,
    IsMatched.roles_eq h (h.isMatched_of_history hκ h₀ h₅)] at e
  exact ⟨hs, e.symm⟩

/-- A history needs three colours at the frame. -/
theorem injective_of_history : Function.Injective (h.roles α) := by
  obtain ⟨hs, -⟩ := h.canShiftAll_of_history hκ h₀ h₅
  by_contra hf
  obtain ⟨x, hx⟩ : ∃ x, BraidSix.wideAt back x = true := ⟨1, by cases back <;> rfl⟩
  obtain ⟨g, f', hf', e⟩ := BraidSix.exists_two_of_not_injective hf (h.roles_ne α x hx)
  have hvalid : BraidSix.IsValid back g (sixChoice c back α) := fun y hy e' =>
    h.roles_ne α y hy (by
      simp only [e, Function.comp_apply]
      exact congrArg f' e')
  obtain ⟨s, P, hP⟩ : ∃ s P, BraidSix.program back = s :: P :=
    List.exists_cons_of_length_eq_add_one (BraidSix.length_program back)
  obtain ⟨b, A', rfl⟩ : ∃ b A', A = b :: A' :=
    List.exists_cons_of_length_eq_add_one (hκ.length_eq.trans (BraidSix.length_program back))
  simp only [hP, e, ← Finset.image_image, CanShiftAll] at hs
  obtain ⟨i, k, hik⟩ := BraidSix.exists_against back s (by simp [hP])
  obtain ⟨b₀, -, rfl⟩ := Finset.mem_image.1 ((hs.1 i k).2 hik)
  exact BraidSix.not_canShift_of_two back g _ hvalid b₀ s (by simp [hP])
    ((canShift_image s.walk hf' b₀ _).1 hs.1)

/-- **The histories between two colourings**: they agree outside, the choices are linked and the
pigments are those of the roles. -/
theorem history_roles :
    BraidSix.IsLinked back (sixChoice c back α) (sixChoice c (!back) β) ∧
      A = (BraidSix.pigments back (sixChoice c back α) (sixChoice c (!back) β)).map
        (h.roles α) := by
  obtain ⟨hs, he⟩ := h.canShiftAll_of_history hκ h₀ h₅
  have hf := h.injective_of_history hκ h₀ h₅
  obtain ⟨A₀, rfl⟩ := exists_map_of_canShiftAll hf _ (BraidSix.exists_against back) A _ hs
  rw [canShiftAll_image hf] at hs
  rw [colourAt_image hf] at he
  have hlen : A₀.length = 5 := by
    simpa using hκ.length_eq.trans (BraidSix.length_program back)
  obtain ⟨v, rfl⟩ : ∃ v : Fin 5 → Fin 3, A₀ = List.ofFn v :=
    ⟨fun i => A₀[(i : ℕ)]'(by omega), List.ext_getElem (by simp [hlen])
      fun i _ _ => by rw [List.getElem_ofFn]⟩
  obtain ⟨hl, hv⟩ := BraidSix.eq_pigments back _ v hs _ fun x k =>
    Finset.image_injective hf (congrFun (congrFun he x) k)
  exact ⟨hl, congrArg _ hv⟩

omit hκ h₀ h₅

/-- Colourings with the same levels outside and in the frame the same choices are equal. -/
theorem eq_of_matched {β β' : LevelColouring w N r'} (hm : IsMatched p α β)
    (hm' : IsMatched p α β') (he : sixChoice c (!back) β = sixChoice c (!back) β') : β = β' := by
  obtain ⟨e₀, eA, eB⟩ := (h.matched_iff α β).1 hm
  obtain ⟨e₀', eA', eB'⟩ := (h.matched_iff α β').1 hm'
  refine Subtype.ext (Vinyl.eq_of_choicesOf _ _ (letter_lt w) _ _
    (fun d => (isStep_iff w N r' d _ _).2 (β.2.2 d))
    (fun d => (isStep_iff w N r' d _ _).2 (β'.2.2 d)) (e₀.symm.trans e₀') ?_)
  rw [h.symm.choicesOf_eq, h.symm.choicesOf_eq, h.before_after.1, h.before_after.2, ← eA, ← eB,
    eA', eB', he]

variable {r'' : (diagram w).State}
  {hg' : (diagram w).IsThinning r'' ((diagram w).pieceThickness r')}
  {W : SlabFoam ((diagram w).resolution r) ((diagram w).resolution r')}
  (hW : DrawnDiagram.IsChainFoam c ((diagram w).isThinning_pieceThickness r) hg'
    (BraidSix.program back) W)

include hW

/-- **Above a colouring with three colours there is one for each linked choice.** -/
theorem exists_above (hf : Function.Injective (h.roles α)) {e' : Fin 3 → Bool}
    (hl : BraidSix.IsLinked back (sixChoice c back α) e') :
    ∃ (β : LevelColouring w N r') (y : Colouring N W.toFoam), IsMatched p α β ∧
      sixChoice c (!back) β = e' ∧ W.bottomPigments y = (levelColouringEquiv w N r α).1 ∧
        W.topPigments y = (levelColouringEquiv w N r' β).1 := by
  classical
  obtain ⟨hs, hend⟩ := BraidSix.canShiftAll_pigments back _ _ hl
  have hs' : CanShiftAll (BraidSix.program back)
      ((BraidSix.pigments back (sixChoice c back α) e').map (h.roles α))
      (fun x k => pieceColour w N r α.1 (.inr (c x, k))) := by
    rw [h.pieceColour_table]
    exact (canShiftAll_image hf _ _ _).2 hs
  obtain ⟨κ, hκ, h₀⟩ := DrawnDiagram.exists_history_of_canShiftAll h.isArcFrame
    (BraidSix.isProgram back) ((diagram w).isThinning_pieceThickness r) h.pieceThickness_inr
    (isPieceColouring_levels α) hs'
  obtain ⟨y, hb, ht⟩ := hW.exists_colouring h.isArcFrame (BraidSix.isProgram back)
    h.pieceThickness_inr hκ
  obtain ⟨γ, hγ⟩ : ∃ γ, levelColouringEquiv w N r α = γ := ⟨_, rfl⟩
  obtain ⟨β', hβ'⟩ := (levelColouringEquiv w N r').surjective ⟨W.topPigments y,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, W.isColouring_topPigments y⟩⟩
  have eb : W.bottomPigments y = (levelColouringEquiv w N r α).1 :=
    DrawnDiagram.webColour_injective (hb.trans (h₀.trans (webColour_toColouring α).symm))
  have h₅ : κ 5 = pieceColour w N r' β'.1 := by
    rw [← BraidSix.length_program back, ← ht, ← webColour_toColouring β']
    exact congrArg _ (congrArg Subtype.val hβ').symm
  obtain ⟨-, he⟩ := h.canShiftAll_of_history hκ h₀ h₅
  rw [colourAt_image hf] at he
  exact ⟨β', y, h.isMatched_of_history hκ h₀ h₅,
    (BraidSix.table_injective _ _ _ fun x k =>
      (hend x k).symm.trans (Finset.image_injective hf (congrFun (congrFun he x) k))).symm,
    eb, (congrArg Subtype.val hβ').symm⟩

/-- **Colourings that agree outside with linked choices and three colours are joined.** -/
theorem exists_colouring (hf : Function.Injective (h.roles α)) (hm : IsMatched p α β)
    (hl : BraidSix.IsLinked back (sixChoice c back α) (sixChoice c (!back) β)) :
    ∃ y : Colouring N W.toFoam, W.bottomPigments y = (levelColouringEquiv w N r α).1 ∧
      W.topPigments y = (levelColouringEquiv w N r' β).1 := by
  obtain ⟨β', y, hm', he, hy⟩ := h.exists_above hW hf hl
  obtain rfl := h.eq_of_matched hm' hm he
  exact ⟨y, hy⟩

/-- A colouring of the foam has a history between its ends. -/
theorem exists_history {y : Colouring N W.toFoam}
    (hb : W.bottomPigments y = (levelColouringEquiv w N r α).1)
    (ht : W.topPigments y = (levelColouringEquiv w N r' β).1) :
    ∃ A κ, DrawnDiagram.IsPigmentHistory c ((diagram w).pieceThickness r) (BraidSix.program back)
        A κ ∧ κ 0 = pieceColour w N r α.1 ∧ κ 5 = pieceColour w N r' β.1 ∧
      (∀ i, 2 * eulerChar W.vertex (y.monochrome i) =
        monoSum (BraidSix.program back) A (fun x k => κ 0 (.inr (c x, k))) i) ∧
      (∀ i j, 2 * eulerChar W.vertex (y.bichrome i j) =
        biSum (BraidSix.program back) A (fun x k => κ 0 (.inr (c x, k))) i j) ∧
      ∀ i j, SlabFoam.HasArcs y i j (Relation.Map
        (SlabFoam.LevelArc (DrawnDiagram.IsPartedPoint κ i j)
          (DrawnDiagram.IsPartedSide c (BraidSix.program back) A κ i j) 5)
        (SlabFoam.levelPoint 4) (SlabFoam.levelPoint 4)) := by
  obtain ⟨A, κ, hκ, h₀, h₅, hm, hbi, harcs⟩ := hW.exists_history h.isArcFrame
    (BraidSix.isProgram back) h.pieceThickness_inr y
  rw [BraidSix.length_program] at h₅ harcs
  exact ⟨A, κ, hκ, h₀.trans ((congrArg _ hb).trans (webColour_toColouring α)),
    h₅.trans ((congrArg _ ht).trans (webColour_toColouring β)), hm, hbi, harcs⟩

/-- **There is one colouring at most.** -/
theorem colouring_unique {y y' : Colouring N W.toFoam}
    (hb : W.bottomPigments y = (levelColouringEquiv w N r α).1)
    (ht : W.topPigments y = (levelColouringEquiv w N r' β).1)
    (hb' : W.bottomPigments y' = (levelColouringEquiv w N r α).1)
    (ht' : W.topPigments y' = (levelColouringEquiv w N r' β).1) : y = y' := by
  refine hW.colouring_ext h.isArcFrame (BraidSix.isProgram back) h.pieceThickness_inr
    (hb.trans hb'.symm) (ht.trans ht'.symm) fun A A' κ κ' hκ hκ' e₀ e₀' e₅ e₅' => ?_
  rw [BraidSix.length_program] at e₅ e₅'
  have e₀ : κ 0 = pieceColour w N r α.1 :=
    e₀.trans ((congrArg _ hb).trans (webColour_toColouring α))
  have e₅ : κ 5 = pieceColour w N r' β.1 :=
    e₅.trans ((congrArg _ ht).trans (webColour_toColouring β))
  rw [(h.history_roles hκ e₀ e₅).2, (h.history_roles hκ' (e₀'.trans e₀) (e₅'.trans e₅)).2]

end IsSixFrame

end BraidDrawing

end GlFoam
