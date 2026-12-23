/-
The resolutions of a side of a standard third move, read among those of five crossings.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveChains
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveSides
import Canon.Lemmas.FoamCategories.Lasagna.RenumberMap
import Canon.Lemmas.FoamCategories.Reidemeister.CurlChainMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.SmoothFamily

/-!
# A side read among five crossings

When a diagram with a side of the standard third move in the disc and one with the five crossings
agree outside, a resolution of the first has the segments of one of the second.  The straight
foams between them give isomorphisms of the state spaces that keep the shifted degrees and carry
the differentials, signs included, to those of the cube, and they are one piece in the disc,
whatever lies outside.

* `FloerLinks.ThirdMove.readIso`: the isomorphisms.
* `FloerLinks.ThirdMove.splitTransition_readIso`: they carry the differentials.
* `FloerLinks.ThirdMove.familyIso`: the isomorphism of the families.
* `FloerLinks.ThirdMove.exists_readTerms`: the pieces.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram GlFoam.BraidModel FoamCat

namespace FloerLinks.ThirdMove

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Webs with the same segments have the same points. -/
theorem webSupport_renaming {Γ Γ' : PlaneWeb} {parent : Fin Γ'.numEdges → Fin Γ.numEdges}
    (h : IsSubdivision Γ Γ' parent)
    (hends : ∀ e', Γ'.tail e' = Γ.tail (parent e') ∧ Γ'.head e' = Γ.head (parent e')) :
    webSupport Γ' = webSupport Γ := by
  ext p
  simp only [webSupport, Set.mem_iUnion]
  constructor
  · rintro ⟨e', he⟩
    exact ⟨parent e', by rwa [← (hends e').1, ← (hends e').2]⟩
  · rintro ⟨e, he⟩
    obtain ⟨e', rfl, -⟩ := h.exists_first e
    exact ⟨e', by rwa [(hends e').1, (hends e').2]⟩

/-- The crossings of a cube are in order. -/
theorem strictMono_braidThree (l : Bool) : StrictMono (braidThree l) := by
  cases l
  exacts [strictMono_upperThree, strictMono_lowerThree]

/-- The five crossings are numbered after the outer ones. -/
theorem Placed.val_split (P : Placed) (z : Fin P.m ⊕ Fin 5) :
    (P.split z : ℕ) = finSumFinEquiv z :=
  rfl

variable {N : ℕ} {l : Bool} {E : DrawnDiagram} {P : Placed}
  (hs : SameInside (side l) E disc 0 P.m) (hA : AgreeOutside E P.E disc P.m)

/-- A state of a diagram that is a side inside. -/
noncomputable abbrev sideState (o : Fin P.m → Fin 2) (v : Fin 3 → Fin 2) : E.State :=
  splitState hA.2.2.2.1 (splitSide hs) (o, v)

/-- The corner with the given choices. -/
noncomputable def maskCorner (v : Fin 3 → Fin 2) : BraidCorner :=
  BraidCorner.maskEquiv.symm v

/-- Its choices. -/
theorem mask_maskCorner (v : Fin 3 → Fin 2) : (maskCorner v).mask = v :=
  BraidCorner.maskEquiv.apply_symm_apply v

/-- The state of the five crossings that goes with a state of a side. -/
noncomputable abbrev readState (l : Bool) (P : Placed) (o : Fin P.m → Fin 2)
    (v : Fin 3 → Fin 2) : P.E.State :=
  localState P.uncoloured P.split o ((maskCorner v).choice (braidThree l))

include hA in
/-- Corresponding crossings have one ladder and one sign. -/
theorem node_read (z : Fin P.m ⊕ Fin 3) :
    P.E.node (P.split (z.map id (braidThree l))) = E.node (splitSide hs z) ∧
      (P.E.IsPositive (P.split (z.map id (braidThree l))) ↔
        E.IsPositive (splitSide hs z)) := by
  rcases z with c | i
  · obtain ⟨q₁, q₂, q₃, q₄⟩ :=
      hA.2.2.2.2.2.2.2.2 (splitSide hs (.inl c)) (P.split (.inl c)) rfl c.isLt
    obtain ⟨hn, hp⟩ := node_congr q₁ q₂ q₃ q₄
    exact ⟨hn.symm, hp.symm⟩
  · exact ⟨funext fun k => ((node_inside P.inside _).1 k).trans ((node_side hs i).1 k).symm,
      iff_of_true (P.isPositive_three l i) (node_side hs i).2⟩

/-- Corresponding states have equal values at corresponding crossings. -/
theorem val_readState (o : Fin P.m → Fin 2) (v : Fin 3 → Fin 2) (z : Fin P.m ⊕ Fin 3) :
    (readState l P o v (P.split (z.map id (braidThree l))) : ℕ) =
      sideState hs hA o v (splitSide hs z) := by
  refine (val_splitState P.uncoloured P.split _ _).trans (Eq.trans ?_
    (val_splitState hA.2.2.2.1 (splitSide hs) _ _).symm)
  rcases z with c | i
  · rfl
  · simp [BraidCorner.choice_apply, mask_maskCorner]

/-- The other two crossings are smoothed. -/
theorem val_readState_of_notMem (o : Fin P.m → Fin 2) (v : Fin 3 → Fin 2) {a : Fin 5}
    (ha : ∀ i, braidThree l i ≠ a) : (readState l P o v (P.split (.inr a)) : ℕ) = 0 := by
  refine (val_splitState P.uncoloured P.split _ _).trans ?_
  show (((maskCorner v).choice (braidThree l) a : Fin 2) : ℕ) = 0
  rw [BraidCorner.choice_of_forall_ne _ _ ha]
  rfl

/-- Corresponding steps are steps. -/
theorem isStepAt_read (o o' : Fin P.m → Fin 2) (v v' : Fin 3 → Fin 2) (z : Fin P.m ⊕ Fin 3) :
    P.E.IsStepAt (P.split (z.map id (braidThree l))) (readState l P o v) (readState l P o' v') ↔
      E.IsStepAt (splitSide hs z) (sideState hs hA o v) (sideState hs hA o' v') := by
  classical
  simp only [IsStepAt, (node_read hs hA z).2, val_readState hs hA]
  refine and_congr_left' ⟨fun h d hd => ?_, fun h d hd => ?_⟩
  · obtain ⟨y, rfl⟩ := (splitSide hs).surjective d
    refine Fin.ext ?_
    rw [← val_readState hs hA, ← val_readState hs hA]
    exact congrArg Fin.val (h _ fun e => hd (congrArg _
      ((Sum.map_injective.2 ⟨Function.injective_id, (braidThree l).injective⟩)
        (P.split.injective e))))
  · obtain ⟨y, rfl⟩ := P.split.surjective d
    refine Fin.ext ?_
    by_cases hy : ∃ y', Sum.map id (braidThree l) y' = y
    · obtain ⟨y', rfl⟩ := hy
      rw [val_readState hs hA, val_readState hs hA]
      exact congrArg Fin.val (h _ fun e => hd (by rw [(splitSide hs).injective e]))
    · rcases y with b | a
      · exact absurd ⟨.inl b, rfl⟩ hy
      · have ha : ∀ i, braidThree l i ≠ a := fun i e => hy ⟨.inr i, by rw [← e]; rfl⟩
        rw [val_readState_of_notMem o v ha, val_readState_of_notMem o' v' ha]

/-- The segments inside of corresponding resolutions. -/
theorem innerSegments_read (o : Fin P.m → Fin 2) (v : Fin 3 → Fin 2) :
    innerSegments disc (E.resolution (sideState hs hA o v)) =
        {s | ∃ y, innerThickness (stateWeb (cornerState l (maskCorner v))) y ≠ 0 ∧
          s = (intPoint (innerTail y), intPoint (innerHead y),
            innerThickness (stateWeb (cornerState l (maskCorner v))) y)} ∧
      innerSegments disc (P.E.resolution (readState l P o v)) =
        innerSegments disc (E.resolution (sideState hs hA o v)) := by
  have h := innerSegments_side hs hA.2.2.2.2.2.1 hA.2.2.2.1 o (maskCorner v)
  rw [mask_maskCorner] at h
  refine ⟨h, ?_⟩
  have hl := isLocal_corner l (maskCorner v)
  rw [h, ← web_local hl rfl (isWeb_stateWeb hl.1) P o, P.innerSegments_web]

/-- Corresponding states agree outside. -/
theorem sameOuter_read (o : Fin P.m → Fin 2) (v : Fin 3 → Fin 2) :
    SameOuter E P.E P.m (sideState hs hA o v) (readState l P o v) := fun d d' e hd => by
  rw [show d = splitSide hs (.inl ⟨d, hd⟩) from Fin.ext rfl,
    show d' = P.split (Sum.map id (braidThree l) (.inl ⟨d, hd⟩)) from Fin.ext e.symm,
    val_readState hs hA]

/-- **The isomorphism of corresponding state spaces**: that of the straight foam. -/
noncomputable def readIso (N : ℕ) (o : Fin P.m → Fin 2) (v : Fin 3 → Fin 2) :
    StateSpace N ℤ (E.resolution (sideState hs hA o v)) ≃ₗ[SymPoly N ℤ]
      StateSpace N ℤ (P.E.resolution (readState l P o v)) :=
  (exists_renaming_resolution hA (sameOuter_read hs hA o v)
    (innerSegments_read hs hA o v).2.symm).choose_spec.1.stateSpaceEquiv

/-- It commutes with the steps. -/
theorem foamMap_stepFoam_readIso {o o' : Fin P.m → Fin 2} {v v' : Fin 3 → Fin 2}
    {z : Fin P.m ⊕ Fin 3}
    (h : E.IsStepAt (splitSide hs z) (sideState hs hA o v) (sideState hs hA o' v'))
    (h' : P.E.IsStepAt (P.split (z.map id (braidThree l))) (readState l P o v)
      (readState l P o' v'))
    (a : StateSpace N ℤ (E.resolution (sideState hs hA o v))) :
    StateSpace.foamMap N ℤ (P.E.stepFoam h') (readIso hs hA N o v a) =
      readIso hs hA N o' v' (StateSpace.foamMap N ℤ (E.stepFoam h) a) :=
  LinearMap.congr_fun (foamMap_stepFoam_comm hA.2.2.2.1 N _ _ (node_read hs hA z).1
    (node_read hs hA z).2 h h') a

/-- The signs of the two splits are one. -/
theorem splitSign_read (x : (Fin P.m → Fin 2) × (Fin 3 → Fin 2))
    (y : (Fin P.m → Fin 2) × (Fin 5 → Fin 2)) :
    splitSign hA.2.2.2.1 (splitSide hs) x = 1 ∧ splitSign P.uncoloured P.split y = 1 :=
  ⟨splitSign_eq_one _ _ (val_splitSide hs) x, splitSign_eq_one _ _ P.val_split y⟩

/-- **It carries the differentials**, signs included. -/
theorem splitTransition_readIso (o o' : Fin P.m → Fin 2) (v v' : Fin 3 → Fin 2)
    (a : StateSpace N ℤ (E.resolution (sideState hs hA o v))) :
    splitTransition P.uncoloured P.split N ℤ (o, (maskCorner v).choice (braidThree l))
        (o', (maskCorner v').choice (braidThree l)) (readIso hs hA N o v a) =
      readIso hs hA N o' v'
        (splitTransition hA.2.2.2.1 (splitSide hs) N ℤ (o, v) (o', v') a) := by
  by_cases hex : ∃ z, E.IsStepAt (splitSide hs z) (sideState hs hA o v) (sideState hs hA o' v')
  · obtain ⟨z, hz⟩ := hex
    have hz' := (isStepAt_read hs hA o o' v v' z).2 hz
    refine square_zsmul (φ := (readIso hs hA N o v).toLinearMap)
      (ψ := (readIso hs hA N o' v').toLinearMap) (splitTransition_of_step _ _ hz rfl)
      (splitTransition_of_step _ _ hz' ?_) (fun b => foamMap_stepFoam_readIso hs hA hz hz' b) a
    rcases z with c | i
    · exact (stepSign_outer P.uncoloured P.split hz').trans
        (stepSign_outer hA.2.2.2.1 (splitSide hs) hz).symm
    · have h₁ := stepSign_inner hA.2.2.2.1 (splitSide hs) hz
      have h₂ := stepSign_inner P.uncoloured P.split hz'
      have hsame : outerSign (braidThree l i) ((maskCorner v).choice (braidThree l)) =
          outerSign i v := by
        rw [outerSign_choice (hord := strictMono_braidThree l), mask_maskCorner]
        rfl
      refine mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (outerParity_mul_self o)) ?_
      exact (h₂.trans hsame).trans h₁.symm
  · refine square_zero (φ := (readIso hs hA N o v).toLinearMap)
      (ψ := (readIso hs hA N o' v').toLinearMap) ?_ ?_ a
    · exact splitTransition_of_forall_not_step _ _ fun c hc => by
        obtain ⟨z, rfl⟩ := (splitSide hs).surjective c
        exact hex ⟨z, hc⟩
    refine splitTransition_of_forall_not_step _ _ fun d hd => ?_
    obtain ⟨y, rfl⟩ := P.split.surjective d
    by_cases hy : ∃ y', Sum.map id (braidThree l) y' = y
    · obtain ⟨y', rfl⟩ := hy
      exact hex ⟨y', (isStepAt_read hs hA o o' v v' y').1 hd⟩
    · rcases y with b | a
      · exact hy ⟨.inl b, rfl⟩
      · have ha : ∀ i, braidThree l i ≠ a := fun i e => hy ⟨.inr i, by rw [← e]; rfl⟩
        have h₂ := hd.2
        rw [val_readState_of_notMem o v ha, val_readState_of_notMem o' v' ha] at h₂
        split_ifs at h₂

/-- Corresponding states have one power of `q`. -/
theorem stateShift_read (o : Fin P.m → Fin 2) (v : Fin 3 → Fin 2) :
    P.E.stateShift N (readState l P o v) = E.stateShift N (sideState hs hA o v) := by
  have hb : ∀ {D : DrawnDiagram}, D.IsUncoloured → ∀ c, D.baseShift N c = (N : ℤ) - 1 :=
    fun h c => by simp [baseShift, leftColour, rightColour, h _]
  have hout : ∀ c, P.E.crossingSign (P.split (.inl c)) =
      E.crossingSign (splitSide hs (.inl c)) := fun c => by
    have h : P.E.IsPositive (P.split (.inl c)) ↔ E.IsPositive (splitSide hs (.inl c)) :=
      (node_read hs hA (.inl c)).2
    unfold crossingSign
    split_ifs <;> tauto
  have hin : ∀ a : Fin 5, P.E.crossingSign (P.split (.inr a)) =
      if (a : ℕ) < 4 then 1 else -1 := fun a => by
    simp only [crossingSign, (node_inside P.inside a).2]
  have hside : ∀ i, E.crossingSign (splitSide hs (.inr i)) = 1 := fun i => by
    simp [crossingSign, (node_side hs i).2]
  rw [stateShift, stateShift, ← P.split.sum_comp, ← (splitSide hs).sum_comp,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hP : ∀ z, (readState l P o v (P.split z) : ℕ) =
      ((Sum.elim o ((maskCorner v).choice (braidThree l)) z : Fin 2) : ℕ) :=
    val_splitState P.uncoloured P.split (o, (maskCorner v).choice (braidThree l))
  have hE : ∀ z, (sideState hs hA o v (splitSide hs z) : ℕ) =
      ((Sum.elim o v z : Fin 2) : ℕ) :=
    val_splitState hA.2.2.2.1 (splitSide hs) (o, v)
  simp only [hP, hE, Sum.elim_inl, Sum.elim_inr, hb P.uncoloured, hb hA.2.2.2.1, hout,
    hin, hside, one_mul]
  congr 1
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  congr 1
  · simp [Fin.sum_univ_five]
    ring
  · have h := (maskCorner v).sum_choice (braidThree l) fun a : Fin 5 =>
      if (a : ℕ) < 4 then (1 : ℤ) else -1
    rw [mask_maskCorner] at h
    refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [if_pos (by cases l <;> fin_cases i <;> decide), one_mul]

/-- **It keeps the shifted degrees.** -/
theorem readIso_mem_part_iff (o : Fin P.m → Fin 2) (v : Fin 3 → Fin 2) (j : ℤ)
    (a : StateSpace N ℤ (E.resolution (sideState hs hA o v))) :
    readIso hs hA N o v a ∈ StateSpace.part N ℤ (P.E.resolution (readState l P o v))
        (j - P.E.stateShift N (readState l P o v)) ↔
      a ∈ StateSpace.part N ℤ (E.resolution (sideState hs hA o v))
        (j - E.stateShift N (sideState hs hA o v)) := by
  rw [stateShift_read hs hA]
  exact IsSubdivision.stateSpaceEquiv_mem_part_iff _ a _

/-- **The isomorphism of families**: from the cube to the local family of the side. -/
noncomputable def familyIso (N : ℕ) (o : Fin P.m → Fin 2) :
    (∀ x, CornerSpace P.uncoloured P.split (braidThree l) N ℤ o x) ≃ₗ[SymPoly N ℤ]
      ∀ v, StateSpace N ℤ (E.resolution (sideState hs hA o v)) :=
  (LinearEquiv.piCongrLeft' (SymPoly N ℤ) _ BraidCorner.maskEquiv).trans
    (LinearEquiv.piCongrRight fun v => (readIso hs hA N o v).symm)

/-- Its value at a choice. -/
theorem familyIso_apply (o : Fin P.m → Fin 2)
    (a : ∀ x, CornerSpace P.uncoloured P.split (braidThree l) N ℤ o x) (v : Fin 3 → Fin 2) :
    familyIso hs hA N o a v = (readIso hs hA N o v).symm (a (maskCorner v)) :=
  rfl

/-- Its inverse at one choice. -/
theorem familyIso_symm_single (o : Fin P.m → Fin 2) (v : Fin 3 → Fin 2)
    (a : StateSpace N ℤ (E.resolution (sideState hs hA o v))) :
    (familyIso hs hA N o).symm
        (Pi.single (M := fun v => StateSpace N ℤ (E.resolution (sideState hs hA o v))) v a) =
      Pi.single (M := fun x => CornerSpace P.uncoloured P.split (braidThree l) N ℤ o x)
        (maskCorner v) (readIso hs hA N o v a) := by
  refine (LinearEquiv.symm_apply_eq _).2 (funext fun w => ?_)
  rw [familyIso_apply]
  by_cases hw : w = v
  · subst hw
    simp
  · have hne : maskCorner w ≠ maskCorner v := fun e =>
      hw (BraidCorner.maskEquiv.symm.injective e)
    rw [Pi.single_eq_of_ne hw, Pi.single_eq_of_ne hne, map_zero]

set_option maxHeartbeats 1000000 in
/-- **The isomorphism of families is natural both ways and commutes with the differentials.** -/
theorem isNatural_familyIso :
    StateFamily.IsNaturalMap (cubeFamily P.uncoloured P.split (braidThree l) N ℤ)
        (localFamily hA.2.2.2.1 (splitSide hs) N ℤ) 0
        (fun o => (familyIso hs hA N o).toLinearMap) ∧
      StateFamily.IsNaturalMap (localFamily hA.2.2.2.1 (splitSide hs) N ℤ)
        (cubeFamily P.uncoloured P.split (braidThree l) N ℤ) 0
        (fun o => (familyIso hs hA N o).symm.toLinearMap) ∧
      ∀ o a, familyIso hs hA N o
          ((cubeFamily P.uncoloured P.split (braidThree l) N ℤ).diff o a) =
        (localFamily hA.2.2.2.1 (splitSide hs) N ℤ).diff o (familyIso hs hA N o a) := by
  have hdeg : ∀ v, (localFamily hA.2.2.2.1 (splitSide hs) N ℤ).deg v =
      (maskCorner v).height := fun v => by
    show -∑ i, E.crossingSign (splitSide hs (.inr i)) * ((v i : Fin 2) : ℤ) = _
    rw [← mask_maskCorner v, show maskCorner (maskCorner v).mask = maskCorner v by
      rw [mask_maskCorner]]
    simp only [crossingSign, (node_side hs _).2, if_true, one_mul]
    generalize maskCorner v = x
    revert x
    decide
  have hstep : ∀ o o' a, familyIso hs hA N o'
        ((cubeFamily P.uncoloured P.split (braidThree l) N ℤ).step o o' a) =
      (localFamily hA.2.2.2.1 (splitSide hs) N ℤ).step o o' (familyIso hs hA N o a) := by
    refine fun o o' a => funext fun v => ?_
    show (readIso hs hA N o' v).symm (splitTransition P.uncoloured P.split N ℤ (o, _) (o', _)
        (a (maskCorner v))) =
      splitTransition hA.2.2.2.1 (splitSide hs) N ℤ (o, v) (o', v)
        ((readIso hs hA N o v).symm (a (maskCorner v)))
    rw [LinearEquiv.symm_apply_eq, ← splitTransition_readIso hs hA,
      LinearEquiv.apply_symm_apply]
  refine ⟨⟨fun o x v a => ?_, hstep⟩, ⟨fun o v x a => ?_, fun o o' a => ?_⟩, fun o a => ?_⟩
  · show (_ → familyIso hs hA N o (Pi.single x a) v = 0) ∧
      ∀ j, _ → familyIso hs hA N o (Pi.single x a) v ∈ _
    rw [familyIso_apply]
    by_cases hv : maskCorner v = x
    · subst hv
      rw [Pi.single_eq_same]
      refine ⟨fun hne => absurd ((hdeg v).trans (add_zero _).symm) hne, fun j hj => ?_⟩
      exact (readIso_mem_part_iff hs hA o v j _).1 (by rwa [LinearEquiv.apply_symm_apply])
    · rw [Pi.single_eq_of_ne hv, map_zero]
      exact ⟨fun _ => rfl, fun _ _ => zero_mem _⟩
  · show (_ → (familyIso hs hA N o).symm (Pi.single v a) x = 0) ∧
      ∀ j, _ → (familyIso hs hA N o).symm (Pi.single v a) x ∈ _
    rw [familyIso_symm_single]
    by_cases hv : x = maskCorner v
    · subst hv
      rw [Pi.single_eq_same]
      exact ⟨fun hne => absurd (by rw [hdeg, add_zero]; rfl) hne,
        fun j hj => (readIso_mem_part_iff hs hA o v j a).2 hj⟩
    · rw [Pi.single_eq_of_ne hv]
      exact ⟨fun _ => rfl, fun _ _ => zero_mem _⟩
  · show (familyIso hs hA N o').symm _ = _
    rw [LinearEquiv.symm_apply_eq, hstep]
    simp
  · funext v
    rw [familyIso_apply, LinearEquiv.symm_apply_eq]
    have hl : ∀ b, (localFamily hA.2.2.2.1 (splitSide hs) N ℤ).diff o b v = ∑ w,
        outerParity o • splitTransition hA.2.2.2.1 (splitSide hs) N ℤ (o, w) (o, v) (b w) :=
      fun b => by
        unfold localFamily
        exact StateFamily.diff_ofMatrix_apply
          (M := fun o l => StateSpace N ℤ (E.resolution (sideState hs hA o l))) _ _ _ _ o b v
    rw [hl, map_sum]
    refine (cubeFamily_diff_apply P.uncoloured P.split (braidThree l) N ℤ o a
      (maskCorner v)).trans ?_
    rw [← BraidCorner.maskEquiv.symm.sum_comp]
    refine Finset.sum_congr rfl fun w _ => ?_
    show _ = readIso hs hA N o v
      (outerParity o • splitTransition hA.2.2.2.1 (splitSide hs) N ℤ (o, w) (o, v)
        ((readIso hs hA N o w).symm (a (maskCorner w))))
    rw [map_zsmul, ← splitTransition_readIso hs hA, LinearEquiv.apply_symm_apply]
    rfl

/-- The piece of a straight foam over a web of the model. -/
noncomputable def straightTerm (N : ℕ) {g : List ℕ} (hg : isWeb g = true) : LocalTerm N :=
  (1, localPieces disc (IsSubdivision.refl (standardPlaced.web (fun _ => 0) hg)).downFoam, [])

/-- It is the piece of every straight foam with these segments inside. -/
theorem isRealizedBy_straightTerm (N : ℕ) {g : List ℕ} (hg : isWeb g = true) {Γ Γ' : PlaneWeb}
    {parent : Fin Γ'.numEdges → Fin Γ.numEdges} (h : IsSubdivision Γ Γ' parent)
    (hends : ∀ e', Γ'.tail e' = Γ.tail (parent e') ∧ Γ'.head e' = Γ.head (parent e'))
    (hclear : IsClearOutside disc Γ)
    (hin : innerSegments disc Γ = {s | ∃ y, innerThickness g y ≠ 0 ∧
      s = (intPoint (innerTail y), intPoint (innerHead y), innerThickness g y)}) :
    (straightTerm N hg).IsRealizedBy disc h.downFoam :=
  isRealizedBy_of_localPieces _ rfl
    (localPieces_downFoam_congr _ (fun _ => ⟨rfl, rfl⟩) convex_disc
      (standardPlaced.isClearOutside_web _ hg) h hends hclear
      (by rw [hin, standardPlaced.innerSegments_web]))
    (isWallsOutside_downFoam h hends convex_disc hclear)
    fun f => (h.carriesColourings_down (N := N)).decoration_eq_one f

/-- A straight foam with given segments inside is one piece. -/
theorem isPieceSum_straightTerm (N : ℕ) {g : List ℕ} (hg : isWeb g = true) {Γ Γ' : PlaneWeb}
    {parent : Fin Γ'.numEdges → Fin Γ.numEdges} (h : IsSubdivision Γ Γ' parent)
    (hends : ∀ e', Γ'.tail e' = Γ.tail (parent e') ∧ Γ'.head e' = Γ.head (parent e'))
    (hclear : IsClearOutside disc Γ)
    (hin : innerSegments disc Γ = {s | ∃ y, innerThickness g y ≠ 0 ∧
      s = (intPoint (innerTail y), intPoint (innerHead y), innerThickness g y)}) :
    IsPieceSum disc [straightTerm N hg] (StateSpace.foamMap N ℤ h.downFoam) := by
  simpa [LocalTerm.coeff, straightTerm] using IsPieceSum.single (U := disc)
    (T := straightTerm N hg) (by simp [HasInnerDots, LocalTerm.dots, straightTerm])
    (isRealizedBy_straightTerm N hg h hends hclear hin)

/-- **The isomorphisms are pieces**: a list for each corner, whatever lies outside. -/
theorem exists_readTerms (N : ℕ) (l : Bool) (x : BraidCorner) :
    ∃ L L' : List (LocalTerm N), ∀ (E : DrawnDiagram) (P : Placed)
      (hs : SameInside (side l) E disc 0 P.m) (hA : AgreeOutside E P.E disc P.m)
      (o : Fin P.m → Fin 2) (v : Fin 3 → Fin 2), maskCorner v = x →
      IsPieceSum disc L (readIso hs hA N o v).toLinearMap ∧
        IsPieceSum disc L' (readIso hs hA N o v).symm.toLinearMap ∧
        webSupport (P.E.resolution (readState l P o v)) =
          webSupport (E.resolution (sideState hs hA o v)) := by
  set T := straightTerm N (isWeb_stateWeb (isLocal_corner l x).1)
  refine ⟨[T], stackTerms (stackTerms [T] [T]) [T], ?_⟩
  rintro E P hs hA o v rfl
  obtain ⟨hin, heq⟩ := innerSegments_read hs hA o v
  obtain ⟨h, hends⟩ := (exists_renaming_resolution hA (sameOuter_read hs hA o v)
    (innerSegments_read hs hA o v).2.symm).choose_spec
  obtain ⟨parent', h', hends'⟩ := exists_renaming_resolution hA.symm
    (fun c c' e hc => (sameOuter_read hs hA o v c' c e.symm (e ▸ hc)).symm) heq
  have hcE := isClearOutside_resolution convex_disc nonempty_interior_disc hA.2.2.2.2.2.1
    (hasClearSegments_of_strictConvex (strictConvex_roundDisc _ _) hA.2.2.2.2.2.1)
    (sideState hs hA o v)
  have hcP := isClearOutside_resolution convex_disc nonempty_interior_disc P.fits
    P.hasClearSegments (readState l P o v)
  have hsupp := webSupport_renaming h hends
  have hg := isWeb_stateWeb (isLocal_corner l (maskCorner v)).1
  have hd := isPieceSum_straightTerm N hg h hends hcE hin
  have hu := isPieceSum_straightTerm N hg h' hends' hcP (heq.trans hin)
  refine ⟨hd, ?_, hsupp⟩
  show IsPieceSum disc _ (h.stateSpaceEquiv (N := N) (k := ℤ)).symm.toLinearMap
  rw [← foamMap_renaming_symm N h hends h' hends', foamMap_stack, foamMap_stack]
  exact (hu.comp hd (congrArg (· \ interior disc) hsupp.symm)).comp hu rfl

end FloerLinks.ThirdMove
