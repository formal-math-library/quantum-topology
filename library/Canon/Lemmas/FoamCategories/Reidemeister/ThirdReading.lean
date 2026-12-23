/-
Chain maps between switched sides of a third move, read among five crossings.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.Composite
import Canon.Lemmas.FoamCategories.Reidemeister.GradedParts
import Canon.Lemmas.FoamCategories.Reidemeister.OuterParts
import Canon.Lemmas.FoamCategories.Reidemeister.ThinPairs
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.ThirdMatrixMap

/-!
# Chain maps of a third move, read among five crossings

A chain map between two switched sides of a third move that keeps the choices outside the disc is,
over each outer choice, a map between the corners of two cubes.

* `KhovanovStudies.LasagnaBraid.readMap`: a chain map read among the five crossings.
* `KhovanovStudies.LasagnaBraid.component_readMap`: **its components** are those of the chain map.
* `KhovanovStudies.LasagnaBraid.exists_readPieces`: maps with one list of pieces read as such maps.
* `KhovanovStudies.LasagnaBraid.isNaturalMap_readMap`: it is natural and commutes with the
  differentials.
* `KhovanovStudies.LasagnaBraid.eq_of_component_readMap`: it determines the chain map.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram GlFoam.BraidModel GlFoam.BraidCorner FoamCat
open FloerLinks FloerLinks.ThirdMove FurtherProofs.LasagnaBraid FloerLinks.StagedLoops

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {l l' : Bool}

/-- A sum of pieces is determined by its list. -/
theorem eq_of_isPieceSum {Γ Γ' : PlaneWeb} {L : List (LocalTerm N)}
    {φ ψ : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ'} (h : IsPieceSum disc L φ)
    (h' : IsPieceSum disc L ψ) : φ = ψ := by
  obtain ⟨-, W, hW, rfl⟩ := h
  obtain ⟨-, V, hV, rfl⟩ := h'
  exact Finset.sum_congr rfl fun k _ => by
    rw [TangleMaps.foamMap_eq_of_isRealizedBy (strictConvex_roundDisc _ _)
      (isCompact_roundDisc _ _).isClosed (hW k) (hV k)]

section Read

variable {P : Placed} {E E' : DrawnDiagram} (hs : SameInside (side l) E disc 0 P.m)
  (hA : AgreeOutside E P.E disc P.m) (w : Fin 3 → Bool)
  (hs' : SameInside (side l') E' disc 0 P.m) (hA' : AgreeOutside E' P.E disc P.m)
  (w' : Fin 3 → Bool) (f : GradedChainMap N (switchedSide E P.m w) (switchedSide E' P.m w') 0)

/-- The part of a chain map over one outer choice, read among the five crossings. -/
def readMap (o : Fin P.m → Fin 2) :
    (∀ x, PlacedSpace P N l o x) →ₗ[SymPoly N ℤ] ∀ y, PlacedSpace P N l' o y :=
  (switchedIso hs' hA' w' N o).symm.toLinearMap ∘ₗ
    outerPart (isUncoloured_switchedSide hA w) (switchedSplit hs w)
      (isUncoloured_switchedSide hA' w') (switchedSplit hs' w') f o ∘ₗ
        (switchedIso hs hA w N o).toLinearMap

/-- **Its components** are those of the chain map. -/
theorem component_readMap (o : Fin P.m → Fin 2) (v v' : Fin 3 → Fin 2) :
    cornerComponent (readMap hs hA w hs' hA' w' f o) (maskCorner v) (maskCorner v') =
      (switchedRead hs' hA' w' N o v').toLinearMap ∘ₗ
        f.component (switchedState hs hA w o v) (switchedState hs' hA' w' o v') ∘ₗ
          (switchedRead hs hA w N o v).symm.toLinearMap := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨b, rfl⟩ := (switchedRead hs hA w N o v).surjective a
  have e : switchedIso hs hA w N o (Pi.single (M := fun x => PlacedSpace P N l o x) (maskCorner v)
      (switchedRead hs hA w N o v b)) = Pi.single (M := fun v =>
        StateSpace N ℤ ((switchedSide E P.m w).resolution (switchedState hs hA w o v))) v b := by
    rw [← switchedIso_symm_single, LinearEquiv.apply_symm_apply]
  have e' : ∀ u, (switchedIso hs' hA' w' N o).symm u (maskCorner v') =
      switchedRead hs' hA' w' N o v' (u v') := fun u => by
    obtain ⟨b, rfl⟩ := (switchedIso hs' hA' w' N o).surjective u
    rw [LinearEquiv.symm_apply_apply, switchedIso_apply, LinearEquiv.apply_symm_apply]
  rw [cornerComponent_apply, readMap]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [e, e']
  exact congrArg (switchedRead hs' hA' w' N o v') (outerPart_single _ _ _ _ f o v b v')

/-- Equal webs have the same pieces, read the other way. -/
theorem isPieceSum_castEquiv_symm {Γ Δ Γ' Δ' : PlaneWeb} (e : Δ = Γ) (e' : Δ' = Γ')
    {L : List (LocalTerm N)} {φ : StateSpace N ℤ Δ →ₗ[SymPoly N ℤ] StateSpace N ℤ Δ'}
    (h : IsPieceSum disc L φ) : IsPieceSum disc L
      ((castEquiv (N := N) e').symm.toLinearMap ∘ₗ φ ∘ₗ (castEquiv (N := N) e).toLinearMap) := by
  subst e e'
  rw [castEquiv_rfl, castEquiv_rfl]
  exact h

/-- The choices of a corner, as those inside a diagram. -/
def cornerChoices (x : BraidCorner) (i : ℕ) : ℕ :=
  if h : i < 3 then x.mask ⟨i, h⟩ else 0

/-- They are those of the switched side. -/
theorem innerState_switchedState (o : Fin P.m → Fin 2) (v : Fin 3 → Fin 2) :
    innerState (switchedSide E P.m w) P.m (switchedState hs hA w o v) =
      cornerChoices (maskCorner v) := by
  funext i
  rw [switchedState_eq hs hA w o v]
  refine (innerState_splitSide hs hA.2.2.2.1 o v i).trans ?_
  simp only [cornerChoices, mask_maskCorner]

/-- The choices outside. -/
theorem sameOuter_switchedState_iff (o o' : Fin P.m → Fin 2) (v v' : Fin 3 → Fin 2) :
    SameOuter (switchedSide E P.m w) (switchedSide E' P.m w') P.m (switchedState hs hA w o v)
      (switchedState hs' hA' w' o' v') ↔ o = o' := by
  rw [switchedState_eq hs hA w o v, switchedState_eq hs' hA' w' o' v']
  exact (sameOuter_switchAt _ _ _ _ _).trans (sameOuter_side_iff hs hA hs' hA' o o' v v')

variable {f}

/-- **Maps with one list of pieces read as maps with one list of pieces.** -/
theorem exists_readPieces (l l' : Bool) (w w' : Fin 3 → Bool)
    (tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)) (x y : BraidCorner) :
    ∃ L : List (LocalTerm N), ∀ (P : Placed) {E E' : DrawnDiagram}
      (hs : SameInside (side l) E disc 0 P.m) (hA : AgreeOutside E P.E disc P.m)
      (hs' : SameInside (side l') E' disc 0 P.m) (hA' : AgreeOutside E' P.E disc P.m)
      (f : GradedChainMap N (switchedSide E P.m w) (switchedSide E' P.m w') 0),
      IsLocalMapWith disc P.m tf f → ∀ o,
        IsPieceSum disc L (cornerComponent (readMap hs hA w hs' hA' w' f o) x y) := by
  obtain ⟨R, R', hR⟩ := exists_readTerms N l x
  obtain ⟨S, S', hS⟩ := exists_readTerms N l' y
  refine ⟨stackTerms (stackTerms R'
    ((tf (cornerChoices x) (cornerChoices y)).map (TangleMaps.innerTerm disc))) S,
    fun P E E' hs hA hs' hA' f hf o => ?_⟩
  obtain ⟨v, rfl⟩ : ∃ v, maskCorner v = x := BraidCorner.maskEquiv.symm.surjective x
  obtain ⟨v', rfl⟩ : ∃ v, maskCorner v = y := BraidCorner.maskEquiv.symm.surjective y
  have h := TangleMaps.isPieceSum_component (strictConvex_roundDisc _ _) hf
    ((sameOuter_switchedState_iff hs hA w hs' hA' w' o o v v').2 rfl)
  rw [innerState_switchedState, innerState_switchedState] at h
  have h := isPieceSum_castEquiv_symm (resolution_switched hs hA w o v)
    (resolution_switched hs' hA' w' o v') h
  obtain ⟨-, h₁, e₁⟩ := hR E P hs hA o v rfl
  obtain ⟨h₂, -, e₂⟩ := hS E' P hs' hA' o v' rfl
  have key : cornerComponent (readMap hs hA w hs' hA' w' f o) (maskCorner v) (maskCorner v') =
      (readIso hs' hA' N o v').toLinearMap ∘ₗ
        ((castEquiv (N := N) (resolution_switched hs' hA' w' o v')).symm.toLinearMap ∘ₗ
          f.component (switchedState hs hA w o v) (switchedState hs' hA' w' o v') ∘ₗ
            (castEquiv (N := N) (resolution_switched hs hA w o v)).toLinearMap) ∘ₗ
          (readIso hs hA N o v).symm.toLinearMap :=
    (component_readMap hs hA w hs' hA' w' f o v v').trans (LinearMap.ext fun a => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, switchedRead, LinearEquiv.trans_apply,
        LinearEquiv.trans_symm, LinearEquiv.symm_symm])
  rw [key]
  exact (h₁.comp h (congrArg (· \ interior disc) e₁.symm)).comp h₂
    ((congrArg (· \ interior disc) e₂.symm).trans ((isPlacedWeb_corner l' (maskCorner v')).sdiff_eq
      (isPlacedWeb_corner l (maskCorner v)) P o))

include hs hA hs' hA' in
/-- **A chain map that keeps the choices outside reads as a natural map** of the switched cubes that
commutes with the differentials. -/
theorem isNaturalMap_readMap (hf : ∀ r r', ¬SameOuter _ _ P.m r r' → f.component r r' = 0) :
    StateFamily.IsNaturalMap
        (switchedFamily P N l (fun o => (placedCube P N l o).toTwoWayCube) w)
        (switchedFamily P N l' (fun o => (placedCube P N l' o).toTwoWayCube) w') 0
        (readMap hs hA w hs' hA' w' f) ∧
      ∀ o a, readMap hs hA w hs' hA' w' f o ((placedCube P N l o).switchedDiff w a) =
        (placedCube P N l' o).switchedDiff w' (readMap hs hA w hs' hA' w' f o a) := by
  obtain ⟨n₁, -, c₁⟩ := isNatural_switchedIso hs hA w (fun o => (placedCube P N l o).toTwoWayCube)
    (fun o => placedCube_down P N l o) fun o => placedCube_up P N l o
  obtain ⟨-, n₃, c₃⟩ := isNatural_switchedIso hs' hA' w'
    (fun o => (placedCube P N l' o).toTwoWayCube)
    (fun o => placedCube_down P N l' o) fun o => placedCube_up P N l' o
  obtain ⟨n₂, c₂⟩ := isNaturalMap_outerPart (isUncoloured_switchedSide hA w) (switchedSplit hs w)
    (isUncoloured_switchedSide hA' w') (switchedSplit hs' w') (f := f) (val_splitSide hs)
    (val_splitSide hs') (fun o o' v v' ho => hf _ _ fun h => ho
      ((sameOuter_switchedState_iff hs hA w hs' hA' w' o o' v v').1 h)) fun c => by
      obtain ⟨q₁, q₂, q₃, q₄⟩ := (hA.trans hA'.symm).2.2.2.2.2.2.2.2 (splitSide hs (.inl c))
        (splitSide hs' (.inl c)) rfl c.isLt
      rw [isPositive_switched_inl, isPositive_switched_inl]
      exact (node_congr q₁ q₂ q₃ q₄).2.symm
  refine ⟨(n₁.comp n₂ (add_zero 0)).comp n₃ (add_zero 0), fun o a => ?_⟩
  refine (switchedIso hs' hA' w' N o).symm_apply_eq.2 ?_
  refine (congrArg _ (c₁ o a)).trans ((c₂ o _).trans (Eq.trans ?_ (c₃ o _).symm))
  exact congrArg _ ((switchedIso hs' hA' w' N o).apply_symm_apply _).symm

/-- Chain maps with equal components are read alike. -/
theorem component_readMap_eq_iff
    {f' : GradedChainMap N (switchedSide E P.m w) (switchedSide E' P.m w') 0}
    (o : Fin P.m → Fin 2) (v v' : Fin 3 → Fin 2) :
    cornerComponent (readMap hs hA w hs' hA' w' f' o) (maskCorner v) (maskCorner v') =
        cornerComponent (readMap hs hA w hs' hA' w' f o) (maskCorner v) (maskCorner v') ↔
      f'.component (switchedState hs hA w o v) (switchedState hs' hA' w' o v') =
        f.component (switchedState hs hA w o v) (switchedState hs' hA' w' o v') := by
  rw [component_readMap, component_readMap]
  refine ⟨fun h => LinearMap.ext fun a => (switchedRead hs' hA' w' N o v').injective ?_,
    fun h => by rw [h]⟩
  have := LinearMap.congr_fun h (switchedRead hs hA w N o v a)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using this

/-- A corner without thick edges has none in the diagram. -/
theorem isThinFrom_switchedState (o : Fin P.m → Fin 2) {v : Fin 3 → Fin 2}
    (hv : maskCorner v = .none) : IsThinFrom P.m (switchedState hs hA w o v) := fun c hc => by
  obtain ⟨a | i, rfl⟩ := (splitSide hs).surjective c
  · have := val_splitSide hs (.inl a)
    rw [finSumFinEquiv_apply_left, Fin.val_castAdd] at this
    omega
  · refine (val_splitState (isUncoloured_switchedSide hA w) (switchedSplit hs w) _
      (.inr i)).trans ?_
    have e := congrFun (mask_maskCorner v) i
    rw [hv] at e
    refine (congrArg (fun k : Fin 2 => (k : ℕ)) e.symm).trans ?_
    fin_cases i <;> rfl

/-- **The chain map has the entries read.** -/
theorem hasSwitchedEntries_of_readMap (hf : ∀ r r', ¬SameOuter _ _ P.m r r' → f.component r r' = 0)
    {e : ∀ o x y, PlacedSpace P N l o x →ₗ[SymPoly N ℤ] PlacedSpace P N l' o y}
    (h : ∀ o x y, cornerComponent (readMap hs hA w hs' hA' w' f o) x y = e o x y) :
    HasSwitchedEntries hs hA w hs' hA' w' e f := by
  refine ⟨hf, fun o v v' => ?_⟩
  rw [← h, component_readMap]
  exact LinearMap.ext fun a => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

end Read

variable {P : Placed} {E E' : DrawnDiagram}

section Determined

variable {X X' : DrawnDiagram} (hs : SameInside (side l) E disc 0 P.m)
  (hA : AgreeOutside E P.E disc P.m) (hs' : SameInside (side l') E' disc 0 P.m)
  (hA' : AgreeOutside E' P.E disc P.m) (hX : SameInside (side l) X disc 0 P.m)
  (hAX : AgreeOutside X P.E disc P.m) (hX' : SameInside (side l') X' disc 0 P.m)
  (hAX' : AgreeOutside X' P.E disc P.m) {w w' : Fin 3 → Bool}
  {f f' : GradedChainMap N (switchedSide E P.m w) (switchedSide E' P.m w') 0}
  {F F' : GradedChainMap N (switchedSide X P.m w) (switchedSide X' P.m w') 0}

/-- Maps with one list of pieces read alike, whatever drawings they join. -/
theorem component_readMap_congr {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
    (hf : IsLocalMapWith disc P.m tf f) (hF : IsLocalMapWith disc P.m tf F) (o : Fin P.m → Fin 2)
    (x y : BraidCorner) : cornerComponent (readMap hs hA w hs' hA' w' f o) x y =
      cornerComponent (readMap hX hAX w hX' hAX' w' F o) x y := by
  obtain ⟨L, hL⟩ := exists_readPieces l l' w w' tf x y
  exact eq_of_isPieceSum (hL P hs hA hs' hA' f hf o) (hL P hX hAX hX' hAX' F hF o)

include hs hA hs' hA' in
/-- Maps are equal if maps with their pieces read alike. -/
theorem eq_of_component_readMap {tf tf' : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
    (hf : IsLocalMapWith disc P.m tf f) (hF : IsLocalMapWith disc P.m tf F)
    (hf' : IsLocalMapWith disc P.m tf' f') (hF' : IsLocalMapWith disc P.m tf' F')
    (h : ∀ o x y, cornerComponent (readMap hX hAX w hX' hAX' w' F' o) x y =
      cornerComponent (readMap hX hAX w hX' hAX' w' F o) x y) : f' = f :=
  (hasSwitchedEntries_of_readMap hs hA w hs' hA' w' (fun r r' => (hf' r r').1) fun o x y =>
    (component_readMap_congr hs hA hs' hA' hX hAX hX' hAX' hf' hF' o x y).trans ((h o x y).trans
      (component_readMap_congr hs hA hs' hA' hX hAX hX' hAX' hf hF o x y).symm)).eq
        (hasSwitchedEntries_of_readMap hs hA w hs' hA' w' (fun r r' => (hf r r').1)
          fun _ _ _ => rfl)

end Determined

end KhovanovStudies.LasagnaBraid

end
