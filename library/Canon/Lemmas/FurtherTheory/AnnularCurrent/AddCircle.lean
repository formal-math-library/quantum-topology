/-
The action of the current algebra and the births and deaths of circles.
-/
import Canon.Khovanov.BirthDeath
import Canon.Lemmas.FurtherTheory.AnnularCurrent.CurrentMap
import Canon.Lemmas.Khovanov.AddLoop

/-!
# Births and deaths on sutured annular chains

A circle that is born in an annular diagram bounds a disc which the path from one boundary of the
annulus to the other avoids; so it is trivial.  The chain maps of births and deaths commute with all
parts of the cube of resolutions and with the operators of `sl₂`.

## Main definitions and results

* `FurtherTheory.AnnularCurrent.addCircle`: an annular diagram with a circle added.
* `FurtherTheory.AnnularCurrent.isCurrentMap_birthMap`,
  `FurtherTheory.AnnularCurrent.isCurrentMap_deathMap`: births and deaths give maps of
  representations.
-/

noncomputable section

namespace FurtherTheory.AnnularCurrent

open KhovanovB Diagram TensorProduct

/-- A record of a path stays one under a map of the sides that respects faces and pieces. -/
theorem isPuncturePath_map {D E : PD} (φ : D.Side → E.Side)
    (hf : ∀ a b, E.SameFace (φ a) (φ b) ↔ D.SameFace a b)
    (hp : ∀ a b, E.SamePiece (φ a) (φ b) ↔ D.SamePiece a b)
    (ho : ∀ a, E.otherSide (φ a) = φ (D.otherSide a)) {γ : List D.Side}
    (h : D.IsPuncturePath γ) : E.IsPuncturePath (γ.map φ) := by
  have hl : (γ.map φ).length = γ.length := List.length_map φ
  have hg : ∀ i, (γ.map φ).get i = φ (γ.get (finCongr hl i)) := fun i => by simp
  intro i j hij hpij hno
  rw [hg, hg, hp] at hpij
  obtain ⟨h1, h2⟩ := h (finCongr hl i) (finCongr hl j) hij hpij fun l hil hlj hs =>
    hno ((finCongr hl).symm l) hil hlj (by
      rw [hg, hg, hp, Equiv.apply_symm_apply]
      exact hs)
  refine ⟨by rw [hg, hg, ho, hf]; exact h1, fun k m hik hkm hmj hs hl' => ?_⟩
  rw [hg, hg, ho, hf]
  rw [hg, hg, hp] at hs
  refine h2 (finCongr hl k) (finCongr hl m) hik hkm hmj hs fun l hil hlj hkl =>
    hl' ((finCongr hl).symm l) hil hlj (by
      rw [hg, hg, hp, Equiv.apply_symm_apply]
      exact hkl)

/-- A side of an arc of a diagram as a side of an arc of the diagram with a circle added. -/
def addLoopSide (D : PD) : D.Side → D.addLoop.Side :=
  Sum.map id (Prod.map Fin.castSucc id)

/-- The pieces of a diagram are pieces of the diagram with a circle added. -/
theorem ball_addLoop (D : PD) (c : D.Crossing) (k : ℕ) : D.addLoop.ball c k = D.ball c k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change D.addLoop.ball c k ∪ (D.addLoop.ball c k).biUnion _ = _
    rw [ih]
    rfl

/-- The annular diagram with a small circle added, which the path does not meet. -/
abbrev addCircle (A : AnnularPD) : AnnularPD where
  toPD := A.toPD.addLoop
  gamma := A.gamma.map (addLoopSide A.toPD)
  isPuncturePath := isPuncturePath_map _
    (by
      rintro (a | ⟨a, x⟩) (b | ⟨b, y⟩)
      · exact Iff.rfl
      · exact Iff.rfl
      · exact Iff.rfl
      · change (a.castSucc, x) = (b.castSucc, y) ↔ (a, x) = (b, y)
        simp)
    (by
      rintro (a | ⟨a, x⟩) (b | ⟨b, y⟩)
      · change b.1 ∈ A.toPD.addLoop.ball a.1 A.toPD.numCrossings ↔ _
        rw [ball_addLoop]
        rfl
      · exact Iff.rfl
      · exact Iff.rfl
      · change a.castSucc = b.castSucc ↔ a = b
        simp)
    (by
      rintro (a | ⟨a, x⟩) <;> rfl) A.isPuncturePath

variable {A : AnnularPD}

/-- Different circles stay different when a circle is added. -/
theorem addLoopCircle_injective (D : PD) (s : D.State) :
    Function.Injective (addLoopCircle D s) := by
  intro C C' h
  rcases D.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨d, rfl⟩ | ⟨l, rfl⟩ <;>
    rcases D.exists_eq_dartCircle_or_eq_loopCircle s C' with ⟨d', rfl⟩ | ⟨l', rfl⟩
  · rw [addLoopCircle_dartCircle, addLoopCircle_dartCircle] at h
    exact (dartCircle_addLoop_eq_iff s d d').1 h
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · exact congrArg (D.loopCircle s) (Fin.castSucc_injective _ (Sum.inr_injective h))

/-- The added circle is a new one. -/
theorem addLoopCircle_ne_last (D : PD) (s : D.State) (C : D.Circle s) :
    addLoopCircle D s C ≠ D.addLoop.loopCircle s (Fin.last D.loops) := by
  rcases D.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨d, rfl⟩ | ⟨l, rfl⟩
  · exact Sum.inl_ne_inr
  · exact fun h => (Fin.castSucc_lt_last l).ne (Sum.inr_injective h)

/-- The number of meetings of the path does not change. -/
theorem length_addCircle (A : AnnularPD) : (addCircle A).gamma.length = A.gamma.length :=
  List.length_map _

/-- The path meets the same circles. -/
theorem meetingCircle_addCircle (s : A.toPD.State) (i : Fin (addCircle A).gamma.length) :
    (addCircle A).meetingCircle s i =
      addLoopCircle A.toPD s (A.meetingCircle s (finCongr (length_addCircle A) i)) := by
  have h : ∀ a : A.toPD.Side, A.toPD.addLoop.circleOf s
      (A.toPD.addLoop.sideEdge (addLoopSide A.toPD a)) =
        addLoopCircle A.toPD s (A.toPD.circleOf s (A.toPD.sideEdge a)) := by
    rintro (d | ⟨l, x⟩)
    · exact (addLoopCircle_dartCircle s d).symm
    · rfl
  have hg : ∀ i : Fin (A.gamma.map (addLoopSide A.toPD)).length,
      (A.gamma.map (addLoopSide A.toPD)).get i =
        addLoopSide A.toPD (A.gamma.get (finCongr (length_addCircle A) i)) := fun i => by
    rw [List.get_eq_getElem, List.getElem_map]
    rfl
  exact (congrArg (fun a => A.toPD.addLoop.circleOf s (A.toPD.addLoop.sideEdge a)) (hg i)).trans
    (h _)

/-- The circles of the diagram stay essential or trivial. -/
theorem isEssential_addCircle_iff (s : A.toPD.State) (C : A.toPD.Circle s) :
    (addCircle A).IsEssential s (addLoopCircle A.toPD s C) ↔ A.IsEssential s C := by
  unfold AnnularPD.IsEssential
  rw [Finset.card_equiv (finCongr (length_addCircle A)) (t := Finset.univ.filter fun i =>
    A.meetingCircle s i = C) fun i => ?_]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [meetingCircle_addCircle]
  exact (addLoopCircle_injective A.toPD s).eq_iff

/-- The added circle is trivial. -/
theorem not_isEssential_addCircle (s : (addCircle A).toPD.State) :
    ¬ (addCircle A).IsEssential s
      ((addCircle A).toPD.loopCircle s (Fin.last A.toPD.loops)) := by
  intro h
  obtain ⟨i, hi⟩ := Finset.card_pos.1 h.pos
  exact addLoopCircle_ne_last A.toPD s _
    ((meetingCircle_addCircle (A := A) s i).symm.trans (Finset.mem_filter.1 hi).2)

/-- The essential circles on the side of the inner boundary. -/
theorem mem_innerEssentialCircles (B : AnnularPD) (s : B.toPD.State) (C C' : B.toPD.Circle s) :
    C' ∈ B.innerEssentialCircles s C ↔ B.IsEssential s C' ∧ C' ≠ C ∧
      ∃ i, B.meetingCircle s i = C' ∧ ∀ j, B.meetingCircle s j = C → i < j := by
  simp [AnnularPD.innerEssentialCircles]

/-- The path meets the circles of the diagram in the same order. -/
theorem mem_innerEssentialCircles_addCircle (s : A.toPD.State) (C C' : A.toPD.Circle s) :
    addLoopCircle A.toPD s C' ∈ (addCircle A).innerEssentialCircles s (addLoopCircle A.toPD s C) ↔
      C' ∈ A.innerEssentialCircles s C := by
  have hi := addLoopCircle_injective A.toPD s
  have hm : ∀ i C, (addCircle A).meetingCircle s i = addLoopCircle A.toPD s C ↔
      A.meetingCircle s (finCongr (length_addCircle A) i) = C := fun i C => by
    rw [meetingCircle_addCircle]
    exact hi.eq_iff
  refine (mem_innerEssentialCircles (addCircle A) s _ _).trans
    (Iff.trans ?_ (mem_innerEssentialCircles A s C C').symm)
  refine and_congr (isEssential_addCircle_iff s C') (and_congr (not_congr hi.eq_iff) ?_)
  refine (finCongr (length_addCircle A)).exists_congr fun i => and_congr (hm i C') ?_
  exact (finCongr (length_addCircle A)).forall_congr fun j => imp_congr (hm j C) Iff.rfl

/-- A circle of the diagram with a circle added is one of the diagram or the new one. -/
theorem exists_eq_addLoopCircle (D : PD) (s : D.State) (C : D.addLoop.Circle s) :
    (∃ C', addLoopCircle D s C' = C) ∨ C = D.addLoop.loopCircle s (Fin.last D.loops) := by
  rcases D.addLoop.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨d, rfl⟩ | ⟨l, rfl⟩
  · exact .inl ⟨_, addLoopCircle_dartCircle s d⟩
  · induction l using Fin.lastCases with
    | last => exact .inr rfl
    | cast l => exact .inl ⟨D.loopCircle s l, rfl⟩

/-- The circles of the diagram keep their signs. -/
theorem circleSign_addCircle (s : A.toPD.State) (C : A.toPD.Circle s) :
    (addCircle A).circleSign s (addLoopCircle A.toPD s C) = A.circleSign s C := by
  unfold AnnularPD.circleSign
  refine congrArg _ (Finset.card_bij (fun C' _ => addLoopCircle A.toPD s C')
    (fun C' h => (mem_innerEssentialCircles_addCircle s C C').2 h)
    (fun _ _ _ _ h => addLoopCircle_injective A.toPD s h) fun C'' h => ?_).symm
  rcases exists_eq_addLoopCircle A.toPD s C'' with ⟨C', rfl⟩ | rfl
  · exact ⟨C', (mem_innerEssentialCircles_addCircle s C C').1 h, rfl⟩
  · exact absurd ((mem_innerEssentialCircles (addCircle A) s _ _).1 h).1
      (not_isEssential_addCircle s)

/-- The annular degree as a sum over the circles. -/
theorem kDegree_eq_sum (B : AnnularPD) (S : EnhancedState B.toPD) :
    kDegree B S = ∑ C : B.toPD.Circle S.state,
      if B.IsEssential S.state C then (if S.label C = true then -1 else 1 : ℤ) else 0 := by
  unfold kDegree
  simp only [Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun C _ => ?_
  by_cases h : B.IsEssential S.state C <;> cases hb : S.label C <;> simp [h]

/-- The annular degree does not count the added circle. -/
theorem kDegree_addCircle (S : EnhancedState A.toPD.addLoop) :
    kDegree (addCircle A) S = kDegree A S.removeLoop := by
  rw [kDegree_eq_sum, kDegree_eq_sum]
  refine (EnhancedState.sum_circle_eq_removeLoop S _).trans ?_
  rw [if_neg (not_isEssential_addCircle S.state), add_zero]
  refine Finset.sum_congr rfl fun C _ => ?_
  have h := isEssential_addCircle_iff S.removeLoop.state C
  by_cases hC : A.IsEssential S.removeLoop.state C
  · exact (if_pos (h.2 hC)).trans (if_pos hC).symm
  · exact (if_neg fun h' => hC (h.1 h')).trans (if_neg hC).symm

/-- The operators of `sl₂` do not see the added circle. -/
theorem evenMatrix_addCircle (M : Matrix (Fin 2) (Fin 2) ℂ) (S T : EnhancedState A.toPD.addLoop) :
    evenMatrix ℂ (addCircle A) M S T =
      if T.loopLabel = S.loopLabel then evenMatrix ℂ A M S.removeLoop T.removeLoop else 0 := by
  simp only [evenMatrix, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  refine (EnhancedState.sum_circle_eq_removeLoop S _).trans ?_
  have hlast : ∀ C' : A.toPD.Circle S.removeLoop.state, ∀ b : Bool,
      (T = ⟨S.state, Function.update S.label (addLoopCircle A.toPD S.removeLoop.state C') b⟩ ↔
        T.loopLabel = S.loopLabel ∧ T.removeLoop =
          ⟨S.removeLoop.state, Function.update S.removeLoop.label C' b⟩) := by
    intro C' b
    set U : EnhancedState A.toPD.addLoop :=
      ⟨S.state, Function.update S.label (addLoopCircle A.toPD S.removeLoop.state C') b⟩ with hU
    have hK : A.toPD.addLoop.loopCircle S.state (Fin.last A.toPD.loops) ≠
        (addLoopCircle A.toPD S.removeLoop.state C' : A.toPD.addLoop.Circle S.state) :=
      (addLoopCircle_ne_last A.toPD S.removeLoop.state C').symm
    have h1 : U.loopLabel = S.loopLabel := by
      simp only [EnhancedState.loopLabel]
      exact Function.update_of_ne hK b S.label
    have h2 : U.removeLoop = ⟨S.removeLoop.state, Function.update S.removeLoop.label C' b⟩ :=
      congrArg (EnhancedState.mk _) (Function.update_comp_eq_of_injective S.label
        (addLoopCircle_injective A.toPD S.removeLoop.state) C' b)
    rw [← h1, ← h2]
    refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => ?_⟩
    rw [← EnhancedState.addLoop_removeLoop T, ← EnhancedState.addLoop_removeLoop U, h.1, h.2]
  have h0 : (∑ b : Bool, if (addCircle A).IsEssential S.state
      ((addCircle A).toPD.loopCircle S.state (Fin.last A.toPD.loops)) ∧ T = ⟨S.state,
        Function.update S.label ((addCircle A).toPD.loopCircle S.state (Fin.last A.toPD.loops)) b⟩
      then circleEntry ℂ ((addCircle A).circleSign S.state
        ((addCircle A).toPD.loopCircle S.state (Fin.last A.toPD.loops))) b
          (S.label ((addCircle A).toPD.loopCircle S.state (Fin.last A.toPD.loops))) M
      else 0) = 0 :=
    Finset.sum_eq_zero fun b _ => if_neg fun h => not_isEssential_addCircle S.state h.1
  refine (congrArg (_ + ·) h0).trans ?_
  rw [add_zero]
  by_cases hl : T.loopLabel = S.loopLabel
  · rw [if_pos hl]
    refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun b _ => ?_
    have he := isEssential_addCircle_iff S.removeLoop.state C
    by_cases hC : A.IsEssential S.removeLoop.state C ∧ T.removeLoop =
        ⟨S.removeLoop.state, Function.update S.removeLoop.label C b⟩
    · refine (if_pos ⟨he.2 hC.1, (hlast C b).2 ⟨hl, hC.2⟩⟩).trans (Eq.trans ?_ (if_pos hC).symm)
      exact congrArg (fun ε => circleEntry ℂ ε b (S.removeLoop.label C) M)
        (circleSign_addCircle S.removeLoop.state C)
    · exact (if_neg fun h => hC ⟨he.1 h.1, ((hlast C b).1 h.2).2⟩).trans (if_neg hC).symm
  · rw [if_neg hl]
    exact Finset.sum_eq_zero fun C _ => Finset.sum_eq_zero fun b _ =>
      if_neg fun h => hl ((hlast C b).1 h.2).1

/-- The parts of the cube of resolutions do not see the added circle. -/
theorem partMatrix_addCircle (m Δ : Bool → Bool → Bool → ℤ) (r : ℤ)
    (S T : EnhancedState A.toPD.addLoop) :
    partMatrix m Δ (addCircle A) r S T =
      if T.loopLabel = S.loopLabel then partMatrix m Δ A r S.removeLoop T.removeLoop else 0 := by
  have h : cubeIncidence m Δ A.toPD.addLoop S T = if T.loopLabel = S.loopLabel then
      cubeIncidence m Δ A.toPD S.removeLoop T.removeLoop else 0 := by
    unfold cubeIncidence
    by_cases hl : T.loopLabel = S.loopLabel
    · rw [if_pos hl]
      exact Finset.sum_congr rfl fun c _ => congrArg _
        ((edgeIncidence_addLoop (D := A.toPD) m Δ c S T).trans (if_pos hl))
    · rw [if_neg hl]
      exact Finset.sum_eq_zero fun c _ => by
        rw [(edgeIncidence_addLoop (D := A.toPD) m Δ c S T).trans (if_neg hl), mul_zero]
  simp only [partMatrix, Matrix.of_apply]
  rw [kDegree_addCircle, kDegree_addCircle, h]
  split_ifs <;> simp

/-- The chain map of a birth: the new circle gets the label `v₊`. -/
theorem birthMap_apply (D : PD) (y : EnhancedState D → ℂ) (S : EnhancedState D.addLoop) :
    birthMap ℂ D y S = if S.loopLabel = true then 0 else y S.removeLoop := by
  have h : birthMap ℂ D y = circleTensor ℂ D (y ⊗ₜ[ℂ] (1 : DualNumber ℂ)) := by
    simp [birthMap]
  rw [h, circleTensor_tmul_one_apply]

/-- The chain map of a death: the part where the circle has the label `v₋`. -/
theorem deathMap_apply (D : PD) (f : EnhancedState D.addLoop → ℂ) (x : EnhancedState D) :
    deathMap ℂ D f x = f (x.addLoop true) := by
  obtain ⟨t, rfl⟩ := (circleTensor_bijective ℂ D).2 f
  obtain ⟨y, z, rfl⟩ := exists_eq_tmul_one_add_tmul_eps ℂ t
  have h : (circleTensorEquiv ℂ D).symm (circleTensor ℂ D
      (y ⊗ₜ[ℂ] 1 + z ⊗ₜ[ℂ] DualNumber.eps)) = y ⊗ₜ[ℂ] 1 + z ⊗ₜ[ℂ] DualNumber.eps :=
    (circleTensorEquiv ℂ D).symm_apply_apply _
  rw [circleTensor_add_apply_addLoop, if_pos rfl]
  simp only [deathMap, LinearMap.comp_apply, LinearEquiv.coe_coe, h]
  simp [counit]

section VecMul

variable {D : PD} {M : Matrix (EnhancedState D) (EnhancedState D) ℂ}
  {M' : Matrix (EnhancedState D.addLoop) (EnhancedState D.addLoop) ℂ}
  (h : ∀ S T, M' S T = if T.loopLabel = S.loopLabel then M S.removeLoop T.removeLoop else 0)

include h

/-- A birth commutes with a matrix that does not see the new circle. -/
theorem birthMap_vecMul (y : EnhancedState D → ℂ) :
    birthMap ℂ D (Matrix.vecMul y M) = Matrix.vecMul (birthMap ℂ D y) M' := by
  funext T
  have hT : Matrix.vecMul (birthMap ℂ D y) M' T = ∑ S, birthMap ℂ D y S * M' S T := rfl
  rw [birthMap_apply, hT, EnhancedState.sum_addLoop]
  simp only [birthMap_apply, h, EnhancedState.loopLabel_addLoop, EnhancedState.removeLoop_addLoop]
  cases T.loopLabel
  · simp [Matrix.vecMul, dotProduct]
  · simp

/-- A death commutes with a matrix that does not see the circle. -/
theorem deathMap_vecMul (f : EnhancedState D.addLoop → ℂ) :
    deathMap ℂ D (Matrix.vecMul f M') = Matrix.vecMul (deathMap ℂ D f) M := by
  funext x
  have hx : Matrix.vecMul f M' (x.addLoop true) = ∑ S, f S * M' S (x.addLoop true) := rfl
  rw [deathMap_apply, hx, EnhancedState.sum_addLoop]
  simp [h, EnhancedState.loopLabel_addLoop, EnhancedState.removeLoop_addLoop, Matrix.vecMul,
    dotProduct, deathMap_apply]

end VecMul

/-- **A birth gives a map of representations of `sl₂(∧)`.** -/
theorem isCurrentMap_birthMap (A : AnnularPD) :
    IsCurrentMap A (addCircle A) (birthMap ℂ A.toPD) := by
  have hk := fun m Δ r => birthMap_vecMul (partMatrix_addCircle (A := A) m Δ r)
  refine ⟨hk _ _ 0, fun M _ => birthMap_vecMul (evenMatrix_addCircle M), fun z _ => ?_,
    fun z _ => ?_⟩
  · exact (sub_eq_zero.2 (hk mulCoeff comulCoeff (-2) z)) ▸ zero_mem _
  · exact (sub_eq_zero.2 (hk phiMulCoeff phiComulCoeff 2 z)) ▸ zero_mem _

/-- **A death gives a map of representations of `sl₂(∧)`.** -/
theorem isCurrentMap_deathMap (A : AnnularPD) :
    IsCurrentMap (addCircle A) A (deathMap ℂ A.toPD) := by
  have hk := fun m Δ r => deathMap_vecMul (partMatrix_addCircle (A := A) m Δ r)
  refine ⟨hk _ _ 0, fun M _ => deathMap_vecMul (evenMatrix_addCircle M), fun z _ => ?_,
    fun z _ => ?_⟩
  · exact (sub_eq_zero.2 (hk mulCoeff comulCoeff (-2) z)) ▸ zero_mem _
  · exact (sub_eq_zero.2 (hk phiMulCoeff phiComulCoeff 2 z)) ▸ zero_mem _

end FurtherTheory.AnnularCurrent

end
