/-
The webs and steps of a side of a third move with some of its crossings switched.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveStandard
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.SwitchedCube
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.SwitchedSide
import Canon.Lemmas.FurtherProofs.LasagnaBraid.SameWebs
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Switch.Resolution

/-!
# The webs of switched sides

A side of the standard third move with some of its three crossings switched has the resolutions
of the side; its steps at those crossings are the membranes read the other way.

* `KhovanovStudies.LasagnaBraid.switchedSide`: the side switched, with `switchedSplit` and
  `switchedState`.
* `KhovanovStudies.LasagnaBraid.resolution_switched`: its resolutions.
* `KhovanovStudies.LasagnaBraid.isStepAt_switched`: its steps.
* `KhovanovStudies.LasagnaBraid.riseMap_stateSpaceEquiv`: the step up commutes with subdivisions.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram GlFoam.BraidCorner GlFoam.BraidModel FoamCat
open FloerLinks FloerLinks.ThirdMove FurtherProofs.LasagnaBraid

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
-- the chains are products of state spaces, whose instances are slow to unify

variable {N : ℕ}

/-- The cast of the classes of equal webs is invertible. -/
theorem exists_castEquiv {Γ Γ' : PlaneWeb} (h : Γ' = Γ) :
    ∃ e : StateSpace N ℤ Γ ≃ₗ[SymPoly N ℤ] StateSpace N ℤ Γ', ∀ x, e x = spaceCast h x := by
  subst h
  exact ⟨LinearEquiv.refl _ _, fun _ => rfl⟩

/-- The classes of equal webs, both ways, chosen so that the two webs are never compared by
computing them; `castEquiv_apply` says what it is. -/
def castEquiv {Γ Γ' : PlaneWeb} (h : Γ' = Γ) :
    StateSpace N ℤ Γ ≃ₗ[SymPoly N ℤ] StateSpace N ℤ Γ' :=
  (exists_castEquiv h).choose

/-- It is the cast. -/
theorem castEquiv_apply {Γ Γ' : PlaneWeb} (h : Γ' = Γ) (x : StateSpace N ℤ Γ) :
    castEquiv h x = spaceCast h x :=
  (exists_castEquiv h).choose_spec x

/-- Between one web it is the identity. -/
@[simp]
theorem castEquiv_rfl {Γ : PlaneWeb} :
    castEquiv (N := N) (rfl : Γ = Γ) = LinearEquiv.refl _ _ := by
  ext x
  rw [castEquiv_apply]
  rfl

/-- The classes of equal webs have the same degrees. -/
theorem castEquiv_mem_part_iff {Γ Γ' : PlaneWeb} (h : Γ' = Γ) {j : ℤ} {x : StateSpace N ℤ Γ} :
    castEquiv h x ∈ StateSpace.part N ℤ Γ' j ↔ x ∈ StateSpace.part N ℤ Γ j := by
  subst h
  rw [castEquiv_rfl]
  exact Iff.rfl

/-- Equal webs have the same pieces. -/
theorem isPieceSum_castEquiv {U : Set (ℝ × ℝ)} {Γ Δ Γ' Δ' : PlaneWeb} (e : Δ = Γ) (e' : Δ' = Γ')
    {L : List (LocalTerm N)} {f : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ'}
    (h : IsPieceSum U L f) : IsPieceSum U L
      ((castEquiv e').toLinearMap ∘ₗ f ∘ₗ (castEquiv e).symm.toLinearMap) := by
  subst e e'
  rw [castEquiv_rfl, castEquiv_rfl]
  exact h

/-- The states of a split of a switched diagram. -/
theorem splitState_switchAt {p q : ℕ} {D : DrawnDiagram} (hD : D.IsUncoloured)
    (e : Fin p ⊕ Fin q ≃ Fin D.numCrossings) (S : Finset (Fin D.numCrossings))
    (x : (Fin p → Fin 2) × (Fin q → Fin 2)) :
    splitState (D := switchAt D S) (isUncoloured_switchAt hD S) e x =
      switchState D S (splitState hD e x) := by
  funext c
  obtain ⟨a, rfl⟩ := e.surjective c
  exact Fin.ext ((val_splitState (D := switchAt D S) (isUncoloured_switchAt hD S) e x a).trans
    (val_splitState hD e x a).symm)

/-- The power of `q` of a state falls, on switching, by twice those of the switched crossings. -/
theorem stateShift_switchAt {D : DrawnDiagram} (hD : D.IsUncoloured)
    (S : Finset (Fin D.numCrossings)) (r : D.State) :
    (switchAt D S).stateShift N (switchState D S r) =
      D.stateShift N r - 2 * ∑ c ∈ S, D.crossingSign c * ((N : ℤ) - 1 + (r c : ℕ)) := by
  have hb : ∀ {F : DrawnDiagram}, F.IsUncoloured → ∀ c, F.baseShift N c = (N : ℤ) - 1 :=
    fun h c => by simp [baseShift, leftColour, rightColour, h _]
  have hsum : ∀ c : Fin D.numCrossings, (switchAt D S).crossingSign c *
      ((switchAt D S).baseShift N c + (switchState D S r c : ℕ)) =
      D.crossingSign c * (D.baseShift N c + (r c : ℕ)) -
        2 * if c ∈ S then D.crossingSign c * ((N : ℤ) - 1 + (r c : ℕ)) else 0 := fun c => by
    refine (congrArg₂ (· * ·) (crossingSign_switchAt S c) (congrArg (· + ((r c : ℕ) : ℤ))
      (hb (isUncoloured_switchAt hD S) c))).trans ?_
    rw [hb hD]
    split_ifs <;> ring
  refine (Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin D.numCrossings))) rfl
    fun c _ => hsum c).trans ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
  rfl

/-- The membranes of a step up at one quadrilateral of two diagrams commute with subdivisions
between their resolutions. -/
theorem riseMap_stateSpaceEquiv {D D' : DrawnDiagram} (hD : D.IsUncoloured)
    {c : Fin D.numCrossings} {c' : Fin D'.numCrossings} {r r' : D.State} {R R' : D'.State}
    {p : Fin (D'.resolution R).numEdges → Fin (D.resolution r).numEdges}
    {p' : Fin (D'.resolution R').numEdges → Fin (D.resolution r').numEdges}
    (h₀ : IsSubdivision (D.resolution r) (D'.resolution R) p)
    (h₁ : IsSubdivision (D.resolution r') (D'.resolution R') p')
    (hn : D'.node c' = D.node c) (hne : ∀ d, d ≠ c → r' d = r d) (hc : (r' c : ℕ) = r c + 1)
    (hne' : ∀ d, d ≠ c' → R' d = R d) (hc' : (R' c' : ℕ) = R c' + 1)
    (x : StateSpace N ℤ (D.resolution r)) :
    riseMap N hne' hc' (h₀.stateSpaceEquiv (N := N) (k := ℤ) x) =
      h₁.stateSpaceEquiv (N := N) (k := ℤ) (riseMap N hne hc x) := by
  classical
  have key : ∀ {Q Q' : Fin 4 → ℝ × ℝ} (hs : IsSquareStep (D.resolution r) (D.resolution r') Q)
      (hs' : IsSquareStep (D'.resolution R) (D'.resolution R') Q'), Q' = Q →
      (∃ k x, unionTail (D.resolution r) (D.resolution r') x = Q k ∧
        unionHead (D.resolution r) (D.resolution r') x = Q (k + 1)) →
      (∃ k x, unionTail (D.resolution r) (D.resolution r') x = Q (k + 1) ∧
        unionHead (D.resolution r) (D.resolution r') x = Q k) →
      (StateSpace.foamMap N ℤ (FoamBetween.membrane hs')).comp
          (h₀.stateSpaceEquiv (N := N) (k := ℤ)).toLinearMap =
        (h₁.stateSpaceEquiv (N := N) (k := ℤ)).toLinearMap.comp
          (StateSpace.foamMap N ℤ (FoamBetween.membrane hs)) := by
    intro Q Q' hs hs' e ha hb
    subst e
    exact h₀.foamMap_membrane_comm h₁ hs hs' ha hb
  have hlt : (r' c : ℕ) < 2 := by
    have := (r' c).2
    have e1 : D.leftColour c = 1 := hD _
    have e2 : D.rightColour c = 1 := hD _
    omega
  obtain ⟨i, hit, hih⟩ := D.exists_segment_of_piece r (x := .inr (c, 3))
    (by rw [D.pieceThickness_inr_of_one hD, show (r c : ℕ) = 0 by omega]; decide)
  obtain ⟨j, hjt, hjh⟩ := D.exists_segment_of_piece r' (x := .inr (c, 4))
    (by rw [D.pieceThickness_inr_of_one hD, show (r' c : ℕ) = 1 by omega]; decide)
  exact LinearMap.congr_fun (key (D.isSquareStep_resolution hne hc)
    (D'.isSquareStep_resolution hne' hc') (by rw [hn]) ⟨0, .inr j, hjt, hjh⟩
    ⟨3, .inl i, hit, hih⟩) x

/-- The step of a switched crossing is the step up read the other way. -/
theorem foamMap_stepFoam_switched {D F : DrawnDiagram} {c : Fin D.numCrossings}
    {d : Fin F.numCrossings} (hn : F.node d = D.node c) (hp : ¬ F.IsPositive d) {r r' : D.State}
    {s s' : F.State} (e : F.resolution s = D.resolution r) (e' : F.resolution s' = D.resolution r')
    (hne : ∀ z, z ≠ c → r' z = r z) (hc : (r' c : ℕ) = r c + 1) (h : F.IsStepAt d s s')
    (x : StateSpace N ℤ (D.resolution r)) :
    StateSpace.foamMap N ℤ (F.stepFoam h) (castEquiv e x) =
      castEquiv e' (riseMap N hne hc x) := by
  rw [castEquiv_apply, castEquiv_apply, DrawnDiagram.stepFoam, dif_neg hp]
  exact spaceCast_membrane _ _ (by rw [hn]) _ _ x

/-- The sign of a step of a cube is that of the thick edges before it. -/
theorem cornerSign_eq_outerSign (i : Fin 3) (v : Fin 3 → Fin 2) :
    cornerSign i (maskCorner v) = outerSign i v := by
  obtain ⟨x, rfl⟩ := BraidCorner.maskEquiv.surjective v
  rw [maskCorner, Equiv.symm_apply_apply]
  show cornerSign i x = outerSign i x.mask
  fin_cases i <;> cases x <;>
    simp [cornerSign, outerSign, BraidCorner.mask, Fin.sum_univ_three, Fin.prod_univ_three] <;>
    rfl

/-- Edges with the same ends are at one crossing, and none runs back. -/
theorem eq_of_isDrop : ∀ {i j : Fin 3} {x y : BraidCorner}, IsDrop i x y →
    (IsDrop j x y → i = j) ∧ ¬ IsDrop j y x := by
  decide

namespace TwoWayCube

variable {R : Type} [CommRing R] {S : BraidCorner → Type} [∀ x, AddCommGroup (S x)]
  [∀ x, Module R (S x)] (K : TwoWayCube R S)

/-- Off the edges the part of the differential at a crossing vanishes. -/
theorem edgeEntry_eq_zero {i : Fin 3} {up : Bool} {x y : BraidCorner}
    (h : ¬ if up then IsDrop i y x else IsDrop i x y) : K.edgeEntry i up x y = 0 := by
  cases up <;> simp_all [edgeEntry]

/-- At an edge down the part of the differential is the step down, signed. -/
theorem edgeEntry_down {i : Fin 3} {x y : BraidCorner} (h : IsDrop i x y) :
    K.edgeEntry i false x y = cornerSign i x • K.down h :=
  (if_neg Bool.false_ne_true).trans (dif_pos h)

/-- At an edge up the part of the differential is the step up, signed. -/
theorem edgeEntry_up {i : Fin 3} {x y : BraidCorner} (h : IsDrop i y x) :
    K.edgeEntry i true x y = cornerSign i x • K.up h :=
  (if_pos rfl).trans (dif_pos h)

/-- The differential at a corner. -/
theorem switchedDiff_corner (w : Fin 3 → Bool) (a : ∀ x, S x) (y : BraidCorner) :
    K.switchedDiff w a y = ∑ x, ∑ i, K.edgeEntry i (w i) x y (a x) := by
  rw [Finset.sum_comm]
  simp [switchedDiff, edge, crossMap_apply]

end TwoWayCube

/-- A diagram switched at the places `w` among the three crossings after the first `m`. -/
abbrev switchedSide (E : DrawnDiagram) (m : ℕ) (w : Fin 3 → Bool) : DrawnDiagram :=
  switchAt E (switchedPlaces E m w)

/-- A switched side is its side switched back. -/
theorem switchedSide_switchAt (E : DrawnDiagram) (m : ℕ) (w : Fin 3 → Bool) :
    switchedSide (switchAt E (switchedPlaces E m w)) m w = E :=
  switchAt_switchAt (switchedPlaces E m w)

variable {l : Bool} {E : DrawnDiagram} {P : Placed} (hs : SameInside (side l) E disc 0 P.m)
  (hA : AgreeOutside E P.E disc P.m) (w : Fin 3 → Bool)

/-- The crossings switched are three inner crossings of the side. -/
theorem switchedPlaces_eq_image : switchedPlaces E P.m w =
    (Finset.univ.filter fun i => w i).image fun i => splitSide hs (.inr i) := by
  ext c
  simp only [switchedPlaces, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  exact exists_congr fun i => ⟨fun ⟨h, hw⟩ => ⟨hw, Fin.ext ((val_splitSide_inr hs i).trans h.symm)⟩,
    fun ⟨hw, h⟩ => ⟨h ▸ val_splitSide_inr hs i, hw⟩⟩

/-- Its crossings, outer and inner, are those of the side. -/
abbrev switchedSplit : Fin P.m ⊕ Fin 3 ≃ Fin (switchedSide E P.m w).numCrossings :=
  splitSide (E := E) hs

include hA in
/-- It is uncoloured. -/
theorem isUncoloured_switchedSide : (switchedSide E P.m w).IsUncoloured :=
  isUncoloured_switchAt hA.2.2.2.1 _

/-- A state of the switched side. -/
abbrev switchedState (o : Fin P.m → Fin 2) (v : Fin 3 → Fin 2) : (switchedSide E P.m w).State :=
  splitState (isUncoloured_switchedSide hA w) (switchedSplit hs w) (o, v)

/-- It is that of the side. -/
theorem switchedState_eq (o : Fin P.m → Fin 2) (v : Fin 3 → Fin 2) :
    switchedState hs hA w o v = switchState E (switchedPlaces E P.m w) (sideState hs hA o v) :=
  splitState_switchAt hA.2.2.2.1 (splitSide hs) (switchedPlaces E P.m w) (o, v)

/-- An inner crossing is switched as said. -/
theorem inr_mem_switchedPlaces (i : Fin 3) :
    splitSide hs (.inr i) ∈ switchedPlaces E P.m w ↔ w i = true :=
  mem_switchedPlaces (val_splitSide_inr hs i)

/-- No outer crossing is switched. -/
theorem inl_notMem_switchedPlaces (c : Fin P.m) :
    splitSide hs (.inl c) ∉ switchedPlaces E P.m w := fun h => by
  have := le_of_mem_switchedPlaces h
  simp [val_splitSide] at this
  omega

/-- The sign of an outer crossing stays. -/
theorem isPositive_switched_inl (c : Fin P.m) :
    (switchedSide E P.m w).IsPositive (switchedSplit hs w (.inl c)) ↔
      E.IsPositive (splitSide hs (.inl c)) :=
  (isPositive_switchAt (switchedPlaces E P.m w) (splitSide hs (.inl c))).trans
    (Iff.of_eq (if_neg (inl_notMem_switchedPlaces hs w c)))

/-- The steps of the switched side at any crossing. -/
theorem isStepAt_switched (o o' : Fin P.m → Fin 2) (v v' : Fin 3 → Fin 2)
    (z : Fin P.m ⊕ Fin 3) :
    (switchedSide E P.m w).IsStepAt (switchedSplit hs w z) (switchedState hs hA w o v)
        (switchedState hs hA w o' v') ↔
      if splitSide hs z ∈ switchedPlaces E P.m w then
        E.IsStepAt (splitSide hs z) (sideState hs hA o' v') (sideState hs hA o v)
      else E.IsStepAt (splitSide hs z) (sideState hs hA o v) (sideState hs hA o' v') := by
  rw [switchedState_eq hs hA w o v, switchedState_eq hs hA w o' v']
  exact isStepAt_switchAt (switchedPlaces E P.m w) (splitSide hs z) _ _

/-- The steps of the side at its three crossings are the edges. -/
theorem isStepAt_side_iff (o : Fin P.m → Fin 2) (v v' : Fin 3 → Fin 2) (i : Fin 3) :
    E.IsStepAt (splitSide hs (.inr i)) (sideState hs hA o v) (sideState hs hA o v') ↔
      IsDrop i (maskCorner v) (maskCorner v') := by
  have hval : ∀ u j, (sideState hs hA o u (splitSide hs (.inr j)) : ℕ) = u j :=
    fun u j => val_splitState hA.2.2.2.1 (splitSide hs) (o, u) (.inr j)
  simp only [IsDrop, mask_maskCorner, IsStepAt, if_pos (node_side hs i).2, hval]
  refine ⟨fun ⟨h₁, h₂⟩ => ⟨Fin.ext (by simp only [Fin.val_one]; omega),
    Fin.ext (by simp only [Fin.val_zero]; omega), fun j hj => ?_⟩,
    fun ⟨h₁, h₂, h₃⟩ => ⟨fun d hd => ?_, by rw [h₁, h₂]; rfl⟩⟩
  · have h := congrArg Fin.val (h₁ (splitSide hs (.inr j))
      fun e => hj (Sum.inr.inj ((splitSide hs).injective e)))
    rw [hval, hval] at h
    exact Fin.ext h
  · obtain ⟨b | j, rfl⟩ := (splitSide hs).surjective d
    · exact Fin.ext ((val_splitState hA.2.2.2.1 (splitSide hs) (o, v') (.inl b)).trans
        (val_splitState hA.2.2.2.1 (splitSide hs) (o, v) (.inl b)).symm)
    · exact Fin.ext ((hval v' j).trans ((congrArg Fin.val
        (h₃ j fun e => hd (by rw [e]))).trans (hval v j).symm))

/-- The switched side has the resolutions of the side. -/
theorem resolution_switched (o : Fin P.m → Fin 2) (v : Fin 3 → Fin 2) :
    (switchedSide E P.m w).resolution (switchedState hs hA w o v) =
      E.resolution (sideState hs hA o v) :=
  (congrArg _ (switchedState_eq hs hA w o v)).trans (resolution_switchAt (switchedPlaces E P.m w) _)

end KhovanovStudies.LasagnaBraid

end
