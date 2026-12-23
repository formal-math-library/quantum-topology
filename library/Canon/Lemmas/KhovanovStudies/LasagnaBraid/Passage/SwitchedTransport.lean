/-
A switched side of a third move read as a switched cube.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.SwitchedWebs

/-!
# A switched side read among five crossings

A side of the standard third move with some of its three crossings switched has the resolutions
of the side, so it reads among five crossings as the cube with the steps at those crossings
reversed: the step up is the membrane read the other way.  The isomorphisms are natural both ways,
carry the differentials, signs included, and are pieces in the disc.

* `KhovanovStudies.LasagnaBraid.switchedIso`: the isomorphism of the families.
* `KhovanovStudies.LasagnaBraid.isNatural_switchedIso`: it is natural and carries the differentials.
* `KhovanovStudies.LasagnaBraid.isPieceSum_switchedComp`: the components read back are pieces.
* `KhovanovStudies.LasagnaBraid.isLocalMapWith_switched`: maps read among five crossings are local.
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

/-- The classes of equal webs undone before a map. -/
theorem castEquiv_symm_trans {Γ Γ' Δ : PlaneWeb} (h : Γ' = Γ)
    (f : StateSpace N ℤ Γ ≃ₗ[SymPoly N ℤ] StateSpace N ℤ Δ) (x : StateSpace N ℤ Γ) :
    (castEquiv h).symm.trans f (castEquiv h x) = f x :=
  congrArg f (LinearEquiv.symm_apply_apply _ x)

/-- A step at crossings with one ladder and one sign is one map on the classes of equal webs. -/
theorem foamMap_stepFoam_castEquiv {D F : DrawnDiagram} {c : Fin D.numCrossings}
    {d : Fin F.numCrossings} (hn : F.node d = D.node c) (hp : F.IsPositive d ↔ D.IsPositive c)
    {r r' : D.State} {s s' : F.State} (e : F.resolution s = D.resolution r)
    (e' : F.resolution s' = D.resolution r') (h : D.IsStepAt c r r') (h' : F.IsStepAt d s s')
    (x : StateSpace N ℤ (D.resolution r)) :
    StateSpace.foamMap N ℤ (F.stepFoam h') (castEquiv e x) =
      castEquiv e' (StateSpace.foamMap N ℤ (D.stepFoam h) x) := by
  rw [castEquiv_apply, castEquiv_apply]
  exact foamMap_stepFoam_of_node hn hp e e' h h' x

/-- The differential of a family along a step at a local crossing. -/
theorem outerParity_smul_splitTransition_of_step {p q : ℕ} {D : DrawnDiagram}
    (hD : ∀ x, D.colour x = 1) (e : Fin p ⊕ Fin q ≃ Fin D.numCrossings) {o : Fin p → Fin 2}
    {u u' : Fin q → Fin 2} {b : Fin q}
    (h : D.IsStepAt (e (.inr b)) (splitState hD e (o, u)) (splitState hD e (o, u'))) :
    outerParity o • splitTransition hD e N ℤ (o, u) (o, u') =
      outerSign b u • StateSpace.foamMap N ℤ (D.stepFoam h) := by
  rw [splitTransition, transition_of_step N ℤ h, smul_smul, smul_smul, ← stepSign_inner hD e h,
    mul_assoc]

/-- Without a step at a local crossing there is no part between local choices. -/
theorem splitTransition_local_eq_zero {p q : ℕ} {D : DrawnDiagram}
    (hD : ∀ x, D.colour x = 1) (e : Fin p ⊕ Fin q ≃ Fin D.numCrossings) {o : Fin p → Fin 2}
    {u u' : Fin q → Fin 2}
    (h : ∀ b, ¬ D.IsStepAt (e (.inr b)) (splitState hD e (o, u)) (splitState hD e (o, u'))) :
    splitTransition hD e N ℤ (o, u) (o, u') = 0 := by
  rw [splitTransition, transition_eq_zero N ℤ fun c hc => ?_, smul_zero]
  obtain ⟨b | b, rfl⟩ := e.surjective c
  · exact (splitState_step hD e hc).2 rfl
  · exact h b hc

section Square

variable {R A A' B B' : Type} [CommRing R] [AddCommGroup A] [AddCommGroup A'] [AddCommGroup B]
  [AddCommGroup B'] [Module R A] [Module R A'] [Module R B] [Module R B']

/-- A multiple of a vanishing map followed by a map vanishes. -/
theorem map_zsmul_of_eq_zero {T : A →ₗ[R] A'} (ψ : A' →ₗ[R] B') (c : ℤ) (hT : T = 0) (x : A) :
    ψ (c • T x) = 0 := by
  simp [hT]

/-- A square of maps with one sign commutes. -/
theorem map_square {T F : A →ₗ[R] A'} {T' G : B →ₗ[R] B'} {φ : A ≃ₗ[R] B} {ψ : A' ≃ₗ[R] B'}
    {c z : ℤ} (hT : c • T = z • F) (hT' : T' = z • G) (h : ∀ x, G (φ x) = ψ (F x)) (x : A) :
    T' (φ x) = ψ (c • T x) := by
  rw [← LinearMap.smul_apply, hT, hT', LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul, h]

end Square

variable {l : Bool} {E : DrawnDiagram} {P : Placed} (hs : SameInside (side l) E disc 0 P.m)
  (hA : AgreeOutside E P.E disc P.m) (w : Fin 3 → Bool)

/-- **A state space of the switched side read among five crossings.** -/
def switchedRead (N : ℕ) (o : Fin P.m → Fin 2) (v : Fin 3 → Fin 2) :
    StateSpace N ℤ ((switchedSide E P.m w).resolution (switchedState hs hA w o v)) ≃ₗ[SymPoly N ℤ]
      StateSpace N ℤ (P.E.resolution (readState l P o v)) :=
  (castEquiv (resolution_switched hs hA w o v)).symm.trans (readIso hs hA N o v)

/-- It is that of the side. -/
@[simp]
theorem switchedRead_castEquiv (o : Fin P.m → Fin 2) (v : Fin 3 → Fin 2)
    (x : StateSpace N ℤ (E.resolution (sideState hs hA o v))) :
    switchedRead hs hA w N o v (castEquiv (resolution_switched hs hA w o v) x) =
      readIso hs hA N o v x := by
  rw [switchedRead, castEquiv_symm_trans]

/-- **It carries the steps at the outer crossings.** -/
theorem splitTransition_switchedRead (o o' : Fin P.m → Fin 2) (v : Fin 3 → Fin 2)
    (a : StateSpace N ℤ ((switchedSide E P.m w).resolution (switchedState hs hA w o v))) :
    splitTransition P.uncoloured P.split N ℤ (o, (maskCorner v).choice (braidThree l))
        (o', (maskCorner v).choice (braidThree l)) (switchedRead hs hA w N o v a) =
      switchedRead hs hA w N o' v (splitTransition (isUncoloured_switchedSide hA w)
        (switchedSplit hs w) N ℤ (o, v) (o', v) a) := by
  obtain ⟨x, rfl⟩ := (castEquiv (resolution_switched hs hA w o v)).surjective a
  have hiff : ∀ c, (switchedSide E P.m w).IsStepAt (switchedSplit hs w (.inl c))
      (switchedState hs hA w o v) (switchedState hs hA w o' v) ↔
      P.E.IsStepAt (P.split (.inl c)) (readState l P o v) (readState l P o' v) := fun c => by
    rw [isStepAt_switched, if_neg (inl_notMem_switchedPlaces hs w c)]
    exact (isStepAt_read hs hA o o' v v (.inl c)).symm
  by_cases hex : ∃ c, (switchedSide E P.m w).IsStepAt (switchedSplit hs w (.inl c))
      (switchedState hs hA w o v) (switchedState hs hA w o' v)
  · obtain ⟨c, hc⟩ := hex
    have hcP := (hiff c).1 hc
    have hcE := (isStepAt_read hs hA o o' v v (.inl c)).1 hcP
    refine square_zsmul (φ := (switchedRead hs hA w N o v).toLinearMap)
      (ψ := (switchedRead hs hA w N o' v).toLinearMap) (splitTransition_outer _ _ hc)
      (splitTransition_outer _ _ hcP) (fun y => ?_) _
    obtain ⟨y, rfl⟩ := (castEquiv (resolution_switched hs hA w o v)).surjective y
    rw [foamMap_stepFoam_castEquiv (node_switchAt (switchedPlaces E P.m w) (splitSide hs (.inl c)))
        (isPositive_switched_inl hs w c) (resolution_switched hs hA w o v)
        (resolution_switched hs hA w o' v) hcE hc y]
    simp only [LinearEquiv.coe_coe, switchedRead_castEquiv]
    exact foamMap_stepFoam_readIso hs hA (z := .inl c) hcE hcP y
  · exact square_zero (φ := (switchedRead hs hA w N o v).toLinearMap)
      (ψ := (switchedRead hs hA w N o' v).toLinearMap)
      (splitTransition_eq_zero _ _ fun b hb => hex ⟨b, hb⟩)
      (splitTransition_eq_zero _ _ fun b hb => hex ⟨b, (hiff b).2 hb⟩) _

variable (K : ∀ o : Fin P.m → Fin 2, TwoWayCube (SymPoly N ℤ) (PlacedSpace P N l o))
  (hdown : ∀ o {i : Fin 3} {x y : BraidCorner} (h : IsDrop i x y),
    (K o).down h = cubeMap N ℤ (P.isPositive_three l) h)
  (hup : ∀ o {i : Fin 3} {x y : BraidCorner} (h : IsDrop i x y),
    (K o).up h = placedUp P N l o h)

include hdown hup in
/-- **It carries the steps at the three crossings**, signs included. -/
theorem edgeEntry_switchedRead (o : Fin P.m → Fin 2) (v v' : Fin 3 → Fin 2)
    (a : StateSpace N ℤ ((switchedSide E P.m w).resolution (switchedState hs hA w o v))) :
    ∑ i, (K o).edgeEntry i (w i) (maskCorner v) (maskCorner v')
        (switchedRead hs hA w N o v a) =
      switchedRead hs hA w N o v' (outerParity o • splitTransition
        (isUncoloured_switchedSide hA w) (switchedSplit hs w) N ℤ (o, v) (o, v') a) := by
  have hiff : ∀ i, (switchedSide E P.m w).IsStepAt (switchedSplit hs w (.inr i))
      (switchedState hs hA w o v) (switchedState hs hA w o v') ↔
      if w i then IsDrop i (maskCorner v') (maskCorner v)
      else IsDrop i (maskCorner v) (maskCorner v') := fun i => by
    rw [isStepAt_switched]
    simp only [inr_mem_switchedPlaces, isStepAt_side_iff]
  by_cases hex : ∃ i, if w i then IsDrop i (maskCorner v') (maskCorner v)
      else IsDrop i (maskCorner v) (maskCorner v')
  swap
  · rw [Finset.sum_eq_zero fun i _ => ?_]
    · exact (map_zsmul_of_eq_zero (switchedRead hs hA w N o v').toLinearMap (outerParity o)
        (splitTransition_local_eq_zero _ _ fun i hc => hex ⟨i, (hiff i).1 hc⟩) a).symm
    · rw [TwoWayCube.edgeEntry_eq_zero (K o) (not_exists.1 hex i), LinearMap.zero_apply]
  obtain ⟨i, hi⟩ := hex
  have hz := (hiff i).2 hi
  rw [Finset.sum_eq_single i (fun j _ hj => by
      rw [TwoWayCube.edgeEntry_eq_zero (K o), LinearMap.zero_apply]
      intro h
      cases hwi : w i <;> cases hwj : w j <;>
        simp only [hwi, hwj, if_true, if_false, Bool.false_eq_true] at hi h
      exacts [hj ((eq_of_isDrop hi).1 h).symm, (eq_of_isDrop hi).2 h, (eq_of_isDrop hi).2 h,
        hj ((eq_of_isDrop hi).1 h).symm]) (by simp)]
  have hsE := (isStepAt_switched hs hA w o o v v' (.inr i)).1 hz
  have hT := outerParity_smul_splitTransition_of_step (N := N) _ _ hz
  cases hwi : w i <;> simp only [hwi, if_true, if_false, Bool.false_eq_true] at hi
  · rw [if_neg (by simp [inr_mem_switchedPlaces, hwi])] at hsE
    have hp : (switchedSide E P.m w).IsPositive (switchedSplit hs w (.inr i)) ↔
        E.IsPositive (splitSide hs (.inr i)) :=
      (isPositive_switchAt (switchedPlaces E P.m w) (splitSide hs (.inr i))).trans
        (Iff.of_eq (if_neg (by simp [inr_mem_switchedPlaces, hwi])))
    have hT' := (TwoWayCube.edgeEntry_down (K o) hi).trans
      (congrArg₂ (· • ·) (cornerSign_eq_outerSign i v) (hdown o hi))
    refine map_square hT hT' (fun y => ?_) a
    obtain ⟨y, rfl⟩ := (castEquiv (resolution_switched hs hA w o v)).surjective y
    rw [foamMap_stepFoam_castEquiv
        (node_switchAt (switchedPlaces E P.m w) (splitSide hs (.inr i))) hp
        (resolution_switched hs hA w o v) (resolution_switched hs hA w o v') hsE hz y,
      switchedRead_castEquiv, switchedRead_castEquiv]
    exact foamMap_stepFoam_readIso hs hA (z := .inr i) hsE
      ((isStepAt_read hs hA o o v v' (.inr i)).2 hsE) y
  · rw [if_pos (by simp [inr_mem_switchedPlaces, hwi])] at hsE
    have hp : ¬ (switchedSide E P.m w).IsPositive (switchedSplit hs w (.inr i)) := fun h =>
      ((isPositive_switchAt (switchedPlaces E P.m w) (splitSide hs (.inr i))).trans
        (Iff.of_eq (if_pos (by simp [inr_mem_switchedPlaces, hwi])))).1 h (node_side hs i).2
    have hT' := (TwoWayCube.edgeEntry_up (K o) hi).trans
      (congrArg₂ (· • ·) (cornerSign_eq_outerSign i v) (hup o hi))
    refine map_square hT hT' (fun y => ?_) a
    obtain ⟨y, rfl⟩ := (castEquiv (resolution_switched hs hA w o v)).surjective y
    rw [foamMap_stepFoam_switched
        (node_switchAt (switchedPlaces E P.m w) (splitSide hs (.inr i))) hp
        (resolution_switched hs hA w o v) (resolution_switched hs hA w o v')
        (fun z hne => (hsE.1 z hne).symm) ((if_pos (node_side hs i).2).mp hsE.2) hz y,
      switchedRead_castEquiv, switchedRead_castEquiv]
    exact riseMap_stateSpaceEquiv hA.2.2.2.1 _ _ (node_read hs hA (.inr i)).1 _ _ _ _ y

/-- The power of `q` of a state of the switched side. -/
theorem stateShift_switched (o : Fin P.m → Fin 2) (v : Fin 3 → Fin 2) :
    (switchedSide E P.m w).stateShift N (switchedState hs hA w o v) =
      P.E.stateShift N (readState l P o v) - switchedShift N w (maskCorner v) := by
  rw [switchedState, switchedSplit, splitState_switchAt hA.2.2.2.1,
    stateShift_switchAt hA.2.2.2.1, stateShift_read hs hA, switchedShift,
    switchedPlaces_eq_image hs w,
    Finset.sum_image fun i _ j _ e => Sum.inr.inj ((splitSide hs).injective e),
    Finset.sum_filter]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  have hval : (sideState hs hA o v (splitSide hs (.inr i)) : ℕ) = v i :=
    val_splitState hA.2.2.2.1 (splitSide hs) (o, v) (.inr i)
  rw [mask_maskCorner, crossingSign, if_pos (node_side hs i).2, one_mul, hval]

/-- It keeps the shifted degrees. -/
theorem switchedRead_mem_part_iff (o : Fin P.m → Fin 2) (v : Fin 3 → Fin 2) (j : ℤ)
    (a : StateSpace N ℤ ((switchedSide E P.m w).resolution (switchedState hs hA w o v))) :
    switchedRead hs hA w N o v a ∈ StateSpace.part N ℤ (P.E.resolution (readState l P o v))
        (j + switchedShift N w (maskCorner v) - P.E.stateShift N (readState l P o v)) ↔
      a ∈ StateSpace.part N ℤ ((switchedSide E P.m w).resolution (switchedState hs hA w o v))
        (j - (switchedSide E P.m w).stateShift N (switchedState hs hA w o v)) := by
  obtain ⟨x, rfl⟩ := (castEquiv (resolution_switched hs hA w o v)).surjective a
  rw [switchedRead_castEquiv, readIso_mem_part_iff, castEquiv_mem_part_iff, stateShift_switched,
    stateShift_read hs hA, sub_sub_eq_add_sub]

/-- **The isomorphism of families**: from the switched cube to the local family of the switched
side. -/
def switchedIso (N : ℕ) (o : Fin P.m → Fin 2) :
    (∀ x, PlacedSpace P N l o x) ≃ₗ[SymPoly N ℤ]
      ∀ v, StateSpace N ℤ ((switchedSide E P.m w).resolution (switchedState hs hA w o v)) :=
  (LinearEquiv.piCongrLeft' (SymPoly N ℤ) _ BraidCorner.maskEquiv).trans
    (LinearEquiv.piCongrRight fun v => (switchedRead hs hA w N o v).symm)

/-- Its value at a choice. -/
theorem switchedIso_apply (o : Fin P.m → Fin 2) (a : ∀ x, PlacedSpace P N l o x)
    (v : Fin 3 → Fin 2) :
    switchedIso hs hA w N o a v = (switchedRead hs hA w N o v).symm (a (maskCorner v)) :=
  rfl

/-- Its inverse at one choice. -/
theorem switchedIso_symm_single (o : Fin P.m → Fin 2) (v : Fin 3 → Fin 2)
    (a : StateSpace N ℤ ((switchedSide E P.m w).resolution (switchedState hs hA w o v))) :
    (switchedIso hs hA w N o).symm (Pi.single (M := fun v =>
        StateSpace N ℤ ((switchedSide E P.m w).resolution (switchedState hs hA w o v))) v a) =
      Pi.single (M := fun x => PlacedSpace P N l o x) (maskCorner v)
        (switchedRead hs hA w N o v a) := by
  refine (LinearEquiv.symm_apply_eq _).2 (funext fun u => ?_)
  rw [switchedIso_apply]
  by_cases hu : u = v
  · subst hu
    simp
  · have hne : maskCorner u ≠ maskCorner v := fun e =>
      hu (BraidCorner.maskEquiv.symm.injective e)
    rw [Pi.single_eq_of_ne hu, Pi.single_eq_of_ne hne, map_zero]

include hdown hup in
/-- **The switched side reads as the switched cube**: naturally both ways, with the
differentials. -/
theorem isNatural_switchedIso :
    StateFamily.IsNaturalMap (switchedFamily P N l K w)
        (localFamily (isUncoloured_switchedSide hA w) (switchedSplit hs w) N ℤ) 0
        (fun o => (switchedIso hs hA w N o).toLinearMap) ∧
      StateFamily.IsNaturalMap
        (localFamily (isUncoloured_switchedSide hA w) (switchedSplit hs w) N ℤ)
        (switchedFamily P N l K w) 0 (fun o => (switchedIso hs hA w N o).symm.toLinearMap) ∧
      ∀ o a, switchedIso hs hA w N o ((switchedFamily P N l K w).diff o a) =
        (localFamily (isUncoloured_switchedSide hA w) (switchedSplit hs w) N ℤ).diff o
          (switchedIso hs hA w N o a) := by
  set hu := isUncoloured_switchedSide hA w
  have hdeg : ∀ v, (localFamily hu (switchedSplit hs w) N ℤ).deg v =
      switchedHeight w (maskCorner v) := fun v => by
    refine congrArg (- ·) (Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) ?_ ?_)
    · refine (crossingSign_switchAt (switchedPlaces E P.m w) (splitSide hs (.inr i))).trans ?_
      rw [crossingSign, if_pos (node_side hs i).2]
      simp [inr_mem_switchedPlaces]
    · rw [mask_maskCorner]
  have hstep : ∀ o o' a, switchedIso hs hA w N o'
        ((switchedFamily P N l K w).step o o' a) =
      (localFamily hu (switchedSplit hs w) N ℤ).step o o' (switchedIso hs hA w N o a) := by
    refine fun o o' a => funext fun v => ?_
    show (switchedRead hs hA w N o' v).symm (splitTransition P.uncoloured P.split N ℤ
        (o, (maskCorner v).choice (braidThree l)) (o', (maskCorner v).choice (braidThree l))
        (a (maskCorner v))) =
      splitTransition hu (switchedSplit hs w) N ℤ (o, v) (o', v)
        ((switchedRead hs hA w N o v).symm (a (maskCorner v)))
    rw [LinearEquiv.symm_apply_eq, ← splitTransition_switchedRead hs hA w,
      LinearEquiv.apply_symm_apply]
  refine ⟨⟨fun o x v a => ?_, hstep⟩, ⟨fun o v x a => ?_, fun o o' a => ?_⟩, fun o a => ?_⟩
  · show (_ → switchedIso hs hA w N o (Pi.single x a) v = 0) ∧
      ∀ j, _ → switchedIso hs hA w N o (Pi.single x a) v ∈ _
    rw [switchedIso_apply]
    by_cases hv : maskCorner v = x
    · subst hv
      rw [Pi.single_eq_same]
      refine ⟨fun hne => absurd ((hdeg v).trans (add_zero _).symm) hne, fun j hj => ?_⟩
      exact (switchedRead_mem_part_iff hs hA w o v j _).1
        (by rwa [LinearEquiv.apply_symm_apply])
    · rw [Pi.single_eq_of_ne hv, map_zero]
      exact ⟨fun _ => rfl, fun _ _ => zero_mem _⟩
  · show (_ → (switchedIso hs hA w N o).symm (Pi.single v a) x = 0) ∧
      ∀ j, _ → (switchedIso hs hA w N o).symm (Pi.single v a) x ∈ _
    rw [switchedIso_symm_single]
    by_cases hv : x = maskCorner v
    · subst hv
      rw [Pi.single_eq_same]
      exact ⟨fun hne => absurd (by rw [hdeg, add_zero]; rfl) hne,
        fun j hj => (switchedRead_mem_part_iff hs hA w o v j a).2 hj⟩
    · rw [Pi.single_eq_of_ne hv]
      exact ⟨fun _ => rfl, fun _ _ => zero_mem _⟩
  · show (switchedIso hs hA w N o').symm _ = _
    rw [LinearEquiv.symm_apply_eq, hstep]
    simp
  · funext v
    rw [switchedIso_apply, LinearEquiv.symm_apply_eq]
    have hl : ∀ b, (localFamily hu (switchedSplit hs w) N ℤ).diff o b v = ∑ u,
        outerParity o • splitTransition hu (switchedSplit hs w) N ℤ (o, u) (o, v) (b u) :=
      fun b => by
        unfold localFamily
        exact StateFamily.diff_ofMatrix_apply
          (M := fun o u => StateSpace N ℤ ((switchedSide E P.m w).resolution
            (switchedState hs hA w o u))) _ _ _ _ o b v
    rw [hl, map_sum]
    refine ((K o).switchedDiff_corner w a (maskCorner v)).trans ?_
    rw [← BraidCorner.maskEquiv.symm.sum_comp]
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Eq.trans ?_ (edgeEntry_switchedRead hs hA w K hdown hup o u v _)
    rw [switchedIso_apply, LinearEquiv.apply_symm_apply]
    rfl

section Pair

variable {l' : Bool} {E' : DrawnDiagram} (hs' : SameInside (side l') E' disc 0 P.m)
  (hA' : AgreeOutside E' P.E disc P.m) (w' : Fin 3 → Bool)

omit hs hA hs' hA' in
/-- Switched sides agree outside where the sides did. -/
theorem agreeOutside_switchedSide (hAE : AgreeOutside E E' disc P.m) :
    AgreeOutside (switchedSide E P.m w) (switchedSide E' P.m w') disc P.m :=
  agreeOutside_switchAt hAE fun _ _ e hlt =>
    iff_of_false (fun h => absurd (le_of_mem_switchedPlaces h) (by omega))
      fun h => absurd (le_of_mem_switchedPlaces h) (by omega)

/-- **A component read back is a piece.** -/
theorem isPieceSum_switchedComp {o : Fin P.m → Fin 2} {v v' : Fin 3 → Fin 2}
    {L₁ L L₂ : List (LocalTerm N)}
    (h₁ : IsPieceSum disc L₁ (readIso hs hA N o v).toLinearMap)
    {φ : PlacedSpace P N l o (maskCorner v) →ₗ[SymPoly N ℤ]
      PlacedSpace P N l' o (maskCorner v')} (h : IsPieceSum disc L φ)
    (h₂ : IsPieceSum disc L₂ (readIso hs' hA' N o v').symm.toLinearMap)
    (hsupp : webSupport (P.E.resolution (readState l P o v)) =
      webSupport (E.resolution (sideState hs hA o v))) :
    IsPieceSum disc (stackTerms (stackTerms L₁ L) L₂)
      ((switchedRead hs' hA' w' N o v').symm.toLinearMap ∘ₗ φ ∘ₗ
        (switchedRead hs hA w N o v).toLinearMap) :=
  isPieceSum_castEquiv (resolution_switched hs hA w o v) (resolution_switched hs' hA' w' o v')
    (isPieceSum_readComp hs hA hs' hA' h₁ h h₂ hsupp)

/-- **Between the resolutions oriented inside** the identity read back is the straight piece. -/
theorem isPieceSum_switchedComp_none (hAE : AgreeOutside E E' disc P.m)
    (hg : isWeb (stateWeb 0) = true) {o : Fin P.m → Fin 2}
    {e : ∀ x y, PlacedSpace P N l o x →ₗ[SymPoly N ℤ] PlacedSpace P N l' o y}
    (he : ∃ h, e .none .none = (stateCast N ℤ h).toLinearMap)
    {v v' : Fin 3 → Fin 2} (hv : maskCorner v = .none) (hv' : maskCorner v' = .none) :
    IsPieceSum disc [straightTerm N hg] ((switchedRead hs' hA' w' N o v').symm.toLinearMap ∘ₗ
      e (maskCorner v) (maskCorner v') ∘ₗ (switchedRead hs hA w N o v).toLinearMap) := by
  have h0 : ∀ b, cornerState b .none = 0 := fun b => by cases b <;> rfl
  have hin := (innerSegments_read hs hA o v).1
  have hin' := (innerSegments_read hs' hA' o v').1
  rw [hv, h0] at hin
  rw [hv', h0] at hin'
  obtain ⟨p₃, h₃, hends₃⟩ := exists_renaming_resolution hAE
    ((sameOuter_side_iff hs hA hs' hA' o o v v').2 rfl) (hin.trans hin'.symm)
  have hcast : ∀ x y (_ : x = BraidCorner.none) (_ : y = BraidCorner.none),
      ∃ h, e x y = (stateCast N ℤ h).toLinearMap := by
    rintro _ _ rfl rfl
    exact he
  obtain ⟨hst, hcomp⟩ := hcast _ _ hv hv'
  refine isPieceSum_castEquiv (resolution_switched hs hA w o v)
    (resolution_switched hs' hA' w' o v') (f := (readIso hs' hA' N o v').symm.toLinearMap ∘ₗ
      e (maskCorner v) (maskCorner v') ∘ₗ (readIso hs hA N o v).toLinearMap) ?_
  have hmap : (readIso hs' hA' N o v').symm.toLinearMap ∘ₗ e (maskCorner v) (maskCorner v') ∘ₗ
      (readIso hs hA N o v).toLinearMap = StateSpace.foamMap N ℤ h₃.downFoam := by
    have spec := (exists_renaming_resolution hA (sameOuter_read hs hA o v)
      (innerSegments_read hs hA o v).2.symm).choose_spec
    have spec' := (exists_renaming_resolution hA' (sameOuter_read hs' hA' o v')
      (innerSegments_read hs' hA' o v').2.symm).choose_spec
    rw [hcomp]
    refine LinearMap.ext fun a => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.coe_coe, readIso, readIso]
    exact stateSpaceEquiv_symm_stateCast hst spec.1 spec.2 spec'.1 spec'.2 h₃ hends₃ a
  rw [hmap]
  exact isPieceSum_straightTerm N hg h₃ hends₃
    (isClearOutside_resolution convex_disc nonempty_interior_disc hA.2.2.2.2.2.1
      (hasClearSegments_of_strictConvex (strictConvex_roundDisc _ _) hA.2.2.2.2.2.1) _) hin

variable (K' : ∀ o : Fin P.m → Fin 2, TwoWayCube (SymPoly N ℤ) (PlacedSpace P N l' o))
  (hdown' : ∀ o {i : Fin 3} {x y : BraidCorner} (h : IsDrop i x y),
    (K' o).down h = cubeMap N ℤ (P.isPositive_three l') h)
  (hup' : ∀ o {i : Fin 3} {x y : BraidCorner} (h : IsDrop i x y),
    (K' o).up h = placedUp P N l' o h)

include hdown hup hdown' hup' in
/-- **An equivalence of switched cubes gives chain maps** of the switched sides, inverse up to
homotopy, whose components are those of the equivalence read back. -/
theorem exists_isHomotopyInverse_switched (hAE : AgreeOutside E E' disc P.m)
    {e : ∀ (o : Fin P.m → Fin 2) x y,
      PlacedSpace P N l o x →ₗ[SymPoly N ℤ] PlacedSpace P N l' o y}
    {e' : ∀ (o : Fin P.m → Fin 2) x y,
      PlacedSpace P N l' o x →ₗ[SymPoly N ℤ] PlacedSpace P N l o y}
    (hP : IsEquivalencePair (switchedFamily P N l K w) (switchedFamily P N l' K' w')
      (fun o => crossMap (e o)) fun o => crossMap (e' o)) :
    ∃ (F : GradedChainMap N (switchedSide E P.m w) (switchedSide E' P.m w') 0)
      (G : GradedChainMap N (switchedSide E' P.m w') (switchedSide E P.m w) 0),
      F.IsHomotopyInverse G ∧
      (∀ r r', F.component r r' = chainComponent (isUncoloured_switchedSide hA w)
        (switchedSplit hs w) (isUncoloured_switchedSide hA' w') (switchedSplit hs' w')
        (fun o => (switchedIso hs' hA' w' N o).toLinearMap ∘ₗ crossMap (e o) ∘ₗ
          (switchedIso hs hA w N o).symm.toLinearMap) r r') ∧
      ∀ r r', G.component r r' = chainComponent (isUncoloured_switchedSide hA' w')
        (switchedSplit hs' w') (isUncoloured_switchedSide hA w) (switchedSplit hs w)
        (fun o => (switchedIso hs hA w N o).toLinearMap ∘ₗ crossMap (e' o) ∘ₗ
          (switchedIso hs' hA' w' N o).symm.toLinearMap) r r' := by
  obtain ⟨hf, hg, cf, cg, ⟨u, hu, hgf⟩, z, hz, hfg⟩ :=
    hP.conj (isNatural_switchedIso hs hA w K hdown hup)
      (isNatural_switchedIso hs' hA' w' K' hdown' hup')
  have hsign : ∀ c, (switchedSide E' P.m w').IsPositive (switchedSplit hs' w' (.inl c)) ↔
      (switchedSide E P.m w).IsPositive (switchedSplit hs w (.inl c)) := fun c => by
    obtain ⟨q₁, q₂, q₃, q₄⟩ := hAE.2.2.2.2.2.2.2.2 (splitSide hs (.inl c))
      (splitSide hs' (.inl c)) rfl c.isLt
    rw [isPositive_switched_inl, isPositive_switched_inl]
    exact (node_congr q₁ q₂ q₃ q₄).2.symm
  exact exists_isHomotopyInverse_component (isUncoloured_switchedSide hA w)
    (switchedSplit hs w) (isUncoloured_switchedSide hA' w') (switchedSplit hs' w')
    hsign hf cf hg cg hu hgf hz hfg

/-- **Maps read among five crossings are made of pieces**, when their components are. -/
theorem isLocalMapWith_switched {e : ∀ (o : Fin P.m → Fin 2) x y,
      PlacedSpace P N l o x →ₗ[SymPoly N ℤ] PlacedSpace P N l' o y}
    {f : GradedChainMap N (switchedSide E P.m w) (switchedSide E' P.m w') 0}
    (hf : ∀ r r', f.component r r' = chainComponent (isUncoloured_switchedSide hA w)
      (switchedSplit hs w) (isUncoloured_switchedSide hA' w') (switchedSplit hs' w')
      (fun o => (switchedIso hs' hA' w' N o).toLinearMap ∘ₗ crossMap (e o) ∘ₗ
        (switchedIso hs hA w N o).symm.toLinearMap) r r')
    {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
    (ht : ∀ o v v', IsPieceSum disc
      (tf (innerState E P.m (sideState hs hA o v)) (innerState E' P.m (sideState hs' hA' o v')))
      ((switchedRead hs' hA' w' N o v').symm.toLinearMap ∘ₗ
        e o (maskCorner v) (maskCorner v') ∘ₗ (switchedRead hs hA w N o v).toLinearMap)) :
    IsLocalMapWith disc P.m tf f := by
  intro r r'
  obtain ⟨⟨o, v⟩, rfl⟩ :=
    (splitState (isUncoloured_switchedSide hA w) (switchedSplit hs w)).surjective r
  obtain ⟨⟨o', v'⟩, rfl⟩ :=
    (splitState (isUncoloured_switchedSide hA' w') (switchedSplit hs' w')).surjective r'
  have houter : SameOuter (switchedSide E P.m w) (switchedSide E' P.m w') P.m
      (switchedState hs hA w o v) (switchedState hs' hA' w' o' v') ↔ o = o' := by
    rw [switchedState_eq hs hA w o v, switchedState_eq hs' hA' w' o' v']
    exact (sameOuter_switchAt _ _ _ _ _).trans (sameOuter_side_iff hs hA hs' hA' o o' v v')
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · exact (hf _ _).trans (chainComponent_eq_zero _ _ _ _
      (fun e => hne (houter.2 e.symm)) v v')
  · obtain rfl := houter.1 heq
    have hin : innerState (switchedSide E P.m w) P.m (switchedState hs hA w o v) =
        innerState E P.m (sideState hs hA o v) := by
      rw [switchedState_eq hs hA w o v]
      rfl
    have hin' : innerState (switchedSide E' P.m w') P.m (switchedState hs' hA' w' o v') =
        innerState E' P.m (sideState hs' hA' o v') := by
      rw [switchedState_eq hs' hA' w' o v']
      rfl
    rw [hin, hin']
    obtain ⟨-, W, hW, hsum⟩ := ht o v v'
    refine ⟨W, hW, Eq.trans ?_ hsum⟩
    have hsign : splitSign (isUncoloured_switchedSide hA w) (switchedSplit hs w) (o, v) *
        splitSign (isUncoloured_switchedSide hA' w') (switchedSplit hs' w') (o, v') = 1 := by
      rw [splitSign_eq_one (isUncoloured_switchedSide hA w) (switchedSplit hs w)
          (fun z => val_splitSide hs z),
        splitSign_eq_one (isUncoloured_switchedSide hA' w') (switchedSplit hs' w')
          (fun z => val_splitSide hs' z), one_mul]
    refine LinearMap.ext fun a => (LinearMap.congr_fun (hf _ _) a).trans
      ((chainComponent_apply _ _ _ _ o v v' a).trans ?_)
    rw [hsign, one_smul]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, switchedIso_apply]
    rw [switchedIso_symm_single, crossMap_single]

end Pair

end KhovanovStudies.LasagnaBraid

end
