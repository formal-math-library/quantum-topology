/-
The two-way cubes of a placed third move, with their middle corners split.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.Detour
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.ModelChains

/-!
# The split cubes of a placed diagram

The steps down and up of a cube of a placed diagram, the section and the retraction at its middle
corner make a split cube: the steps at different crossings commute, the section and the turn are
inverted exactly, as chains of the model that agree show, and the detour is minus one.  Its maps
are lists of pieces in the disc, and they move the degrees by fixed amounts and commute with the
steps at the other crossings.

* `KhovanovStudies.LasagnaBraid.placedCube`: the split cube.
* `KhovanovStudies.LasagnaBraid.placedCube_topPart`: its idempotent at the top is the cube's.
* `KhovanovStudies.LasagnaBraid.IsShiftedPart`: natural maps that move the degree.
* `KhovanovStudies.LasagnaBraid.hasTerms_up`, `KhovanovStudies.LasagnaBraid.hasTerms_middleMaps`: the
  pieces; `KhovanovStudies.LasagnaBraid.isShiftedPart_down`,
  `KhovanovStudies.LasagnaBraid.isShiftedPart_up`,
  `KhovanovStudies.LasagnaBraid.isShiftedPart_middleMaps`: the degrees.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.BraidModel GlFoam.BraidCorner FloerLinks.ThirdMove

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- **Membranes up at two crossings commute.** -/
theorem riseMap_riseMap {D : DrawnDiagram} {N : ℕ} {c d : Fin D.numCrossings}
    {r r₁ r₂ r' : D.State} (hcd : c ≠ d) (hc : ∀ e, e ≠ c → r₁ e = r e)
    (vc : (r₁ c : ℕ) = r c + 1) (hd' : ∀ e, e ≠ d → r' e = r₁ e) (vd' : (r' d : ℕ) = r₁ d + 1)
    (hd : ∀ e, e ≠ d → r₂ e = r e) (vd : (r₂ d : ℕ) = r d + 1)
    (hc' : ∀ e, e ≠ c → r' e = r₂ e) (vc' : (r' c : ℕ) = r₂ c + 1)
    (x : StateSpace N ℤ (D.resolution r)) :
    riseMap N hd' vd' (riseMap N hc vc x) = riseMap N hc' vc' (riseMap N hd vd x) :=
  LinearMap.congr_fun (StateSpace.foamMap_comp_eq_of_colourMatrix _ _ _ _
    (D.colourMatrix_exchange (u₁ := D.isSquareStep_resolution hc vc)
      (u₂ := D.isSquareStep_resolution hd' vd') (v₁ := D.isSquareStep_resolution hd vd)
      (v₂ := D.isSquareStep_resolution hc' vc') hcd hc hd' hd hc' (.inl vc) (.inl vd') (.inl vc')
      (.inl vd) (hd' c hcd).symm (hc' d hcd.symm).symm (isSquareOf_ladder c).1
      (isSquareOf_ladder d).1 (isSquareOf_ladder d).1 (isSquareOf_ladder c).1)) x

variable (P : Placed) (N : ℕ) (l : Bool) (o : Fin P.m → Fin 2)

variable {P N l o} in
/-- A step down of a placed cube is the membrane down. -/
theorem cubeMap_eq_fallMap {i : Fin 3} {x y : BraidCorner} (h : IsDrop i x y) :
    cubeMap (hD := P.uncoloured) (e := P.split) (ι := braidThree l) (o := o) N ℤ
        (P.isPositive_three l) h =
      fallMap N (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o h).1
        (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o h).2 :=
  foamMap_stepFoam_eq_fallMap (P.isPositive_three l i) _

/-- The section after the step down after the section, and the turn there, back and there again,
are chains that agree with one section and one turn. -/
theorem section_programs : ∀ l : Bool,
    (lastWeb (sectionSteps l) (stateWeb (cornerState l .a)) =
        lastWeb (sectionSteps l ++ [dropStep (threeCrossing l 2)] ++ sectionSteps l)
          (stateWeb (cornerState l .a)) ∧
      ∀ t ∈ sectionSteps l ++ [dropStep (threeCrossing l 2)] ++ sectionSteps l ++ sectionSteps l,
        t.walk.any (fun x => !x.2) = true) ∧
    (agreePacked (stateWeb (cornerState l .a))
        (sectionSteps l ++ [dropStep (threeCrossing l 0)] ++
          ([⟨riseWalk (threeCrossing l 0), 1, false⟩] ++
            [digonStep l, (digonStep l).back, dropStep (lastCrossing l)]) ++
          (sectionSteps l ++ [dropStep (threeCrossing l 0)]))
        (sectionSteps l ++ [dropStep (threeCrossing l 0)]) = true ∧
      lastWeb (sectionSteps l ++ [dropStep (threeCrossing l 0)]) (stateWeb (cornerState l .a)) =
        lastWeb (sectionSteps l ++ [dropStep (threeCrossing l 0)] ++
          ([⟨riseWalk (threeCrossing l 0), 1, false⟩] ++
            [digonStep l, (digonStep l).back, dropStep (lastCrossing l)]) ++
          (sectionSteps l ++ [dropStep (threeCrossing l 0)])) (stateWeb (cornerState l .a)) ∧
      ∀ t ∈ sectionSteps l ++ [dropStep (threeCrossing l 0)] ++
          ([⟨riseWalk (threeCrossing l 0), 1, false⟩] ++
            [digonStep l, (digonStep l).back, dropStep (lastCrossing l)]) ++
          (sectionSteps l ++ [dropStep (threeCrossing l 0)]) ++
          (sectionSteps l ++ [dropStep (threeCrossing l 0)]),
        t.walk.any (fun x => !x.2) = true) ∧
    lastWeb (sectionSteps l) (stateWeb (cornerState l .a)) = stateWeb (cornerState l .ac) ∧
    lastWeb (sectionSteps l ++ [dropStep (threeCrossing l 2)]) (stateWeb (cornerState l .a)) =
      stateWeb (cornerState l .a) ∧
    lastWeb (sectionSteps l ++ [dropStep (threeCrossing l 0)]) (stateWeb (cornerState l .a)) =
      stateWeb (cornerState l .c) ∧
    lastWeb [⟨riseWalk (threeCrossing l 0), 1, false⟩] (stateWeb (cornerState l .c)) =
      stateWeb (cornerState l .ac) ∧
    lastWeb (sectionSteps l ++ [dropStep (threeCrossing l 0)] ++
        ([⟨riseWalk (threeCrossing l 0), 1, false⟩] ++
          [digonStep l, (digonStep l).back, dropStep (lastCrossing l)]))
      (stateWeb (cornerState l .a)) = stateWeb (cornerState l .a) := by
  decide +kernel

/-- **The step down after the section is one.** -/
theorem down_placedSection (p : PlacedSpace P N l o .a) :
    cubeMap N ℤ (P.isPositive_three l) (show IsDrop 2 .ac .a by decide)
      (placedSection P N l o p) = p := by
  obtain ⟨hw, -, w₁, w₂, -⟩ := section_programs l
  have hag : agree (stateWeb (cornerState l .a))
      (sectionSteps l ++ [dropStep (threeCrossing l 2)] ++ sectionSteps l) (sectionSteps l) =
        true := by
    obtain ⟨hs, -, -⟩ := leads_middle l
    obtain ⟨-, -, -, -, -, h⟩ := sectionSteps_spec l _ hs
    rwa [threeCrossing_two, List.append_assoc, List.singleton_append]
  have h₂ : IsDrop 2 BraidCorner.ac BraidCorner.a := by decide
  have key := ((isModelChain_section (P := P) (N := N) (o := o) l).comp
    ((isModelChain_cubeMap l h₂).comp (isModelChain_section l) w₁) w₂).eq_of_agree
    (isModelChain_section l) ⟨hag, hw⟩
  have sq := (P.word.triangle l).fallMap_sectionMap_sq (N := N)
    (isMiddleCorner_choice P.uncoloured P.split (braidThree l) o) P.uncoloured
    (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o h₂).1
    (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o h₂).2 p
  rw [← cubeMap_eq_fallMap h₂] at sq
  exact (congrArg (cubeMap N ℤ (P.isPositive_three l) h₂) (LinearMap.congr_fun key p)).symm.trans sq

/-- **The retraction after the step up is one.** -/
theorem placedRetraction_up (p : PlacedSpace P N l o .a) :
    placedRetraction P N l o (placedUp P N l o (show IsDrop 2 .ac .a by decide) p) = p := by
  have h := down_placedSection P N l o p
  rw [cubeMap_eq_fallMap] at h
  exact h

/-- **The turn and the way back are inverse.** -/
theorem placed_turn_sq :
    (∀ r, cubeMap N ℤ (P.isPositive_three l) (show IsDrop 0 .ac .c by decide)
      (placedSection P N l o (placedRetraction P N l o
        (placedUp P N l o (show IsDrop 0 .ac .c by decide) r))) = r) ∧
    ∀ p, placedRetraction P N l o (placedUp P N l o (show IsDrop 0 .ac .c by decide)
      (cubeMap N ℤ (P.isPositive_three l) (show IsDrop 0 .ac .c by decide)
        (placedSection P N l o p))) = p := by
  obtain ⟨-, hag, w₁, -, w₃, w₄, w₅⟩ := section_programs l
  have h₂ : IsDrop 2 BraidCorner.ac BraidCorner.a := by decide
  have h₀ : IsDrop 0 BraidCorner.ac BraidCorner.c := by decide
  set T := cubeMap N ℤ (P.isPositive_three l) h₀ ∘ₗ placedSection P N l o with hT
  set B := placedRetraction P N l o ∘ₗ placedUp P N l o h₀ with hB
  have kT : IsModelChain P o _ _ T :=
    (isModelChain_cubeMap l h₀).comp (isModelChain_section l) w₁
  have kB : IsModelChain P o _ _ B :=
    (isModelChain_retraction l).comp (isModelChain_up l h₀) w₄
  have key : T ∘ₗ B ∘ₗ T = T := (kT.comp (kB.comp kT w₃) w₅).eq_of_agreePacked kT hag
  have eB : (P.word.triangle l).turnBackMap N
      (isMiddleCorner_choice P.uncoloured P.split (braidThree l) o) P.uncoloured
      (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o h₂).1
      (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o h₂).2
      (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o h₀).1
      (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o h₀).2 = B := rfl
  have e : (P.word.triangle l).turnMap N
      (isMiddleCorner_choice P.uncoloured P.split (braidThree l) o) P.uncoloured
      (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o h₂).1
      (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o h₂).2
      (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o h₀).1
      (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o h₀).2 = T := by
    refine LinearMap.ext fun p => ?_
    rw [IsBraidTriangle.turnMap, ← cubeMap_eq_fallMap h₀, ← cubeMap_eq_fallMap h₂]
    show cubeMap N ℤ (P.isPositive_three l) h₀ (placedSection P N l o
      (cubeMap N ℤ (P.isPositive_three l) h₂ (placedSection P N l o p))) = _
    rw [down_placedSection]
    rfl
  obtain ⟨sq, sq'⟩ := (P.word.triangle l).turnBackMap_sq (N := N)
    (isMiddleCorner_choice P.uncoloured P.split (braidThree l) o) P.uncoloured
    (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o h₂).1
    (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o h₂).2
    (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o h₀).1
    (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o h₀).2
  rw [e, eB] at sq sq'
  have k : ∀ p, T (B (T p)) = T p := fun p => LinearMap.congr_fun key p
  refine ⟨fun r => ?_, fun p => ?_⟩
  · show T (B r) = r
    have := sq' r
    exact (k (B r)).symm.trans this
  · show B (T p) = p
    have := sq p
    exact (congrArg B (k p)).symm.trans this

/-- **The split cube of a placed diagram.** -/
def placedCube : SplitCube (SymPoly N ℤ) (PlacedSpace P N l o) where
  down h := cubeMap N ℤ (P.isPositive_three l) h
  up h := placedUp P N l o h
  down_down h h' g g' hij a := cubeMap_comm N ℤ (P.isPositive_three l) hij h h' g g' a
  up_up {i j x y z w} h h' g g' hij a :=
    riseMap_riseMap
      (fun e => hij ((braidThree l).injective (Sum.inr.inj (P.split.injective e))).symm)
      _ _ _ _ _ _ _ _ a
  down_up {i j x y z w} h h' g g' hij a :=
    foamMap_stepFoam_riseMap
      (fun e => hij ((braidThree l).injective (Sum.inr.inj (P.split.injective e))))
      _ _ _ _ (isStepAt_drop (P.isPositive_three l) g) (isStepAt_drop (P.isPositive_three l) h') a
  sec := placedSection P N l o
  ret := placedRetraction P N l o
  down_sec := down_placedSection P N l o
  ret_up := placedRetraction_up P N l o
  ret_sec p := (P.word.triangle l).retractMap_sectionMap _ P.uncoloured _ _ p
  detour p := by
    rw [cubeMap_eq_fallMap]
    exact retractMap_detour (P.word.triangle l) _ P.uncoloured _ _ _ _ p
  eq_zero v h₁ h₂ := by
    rw [cubeMap_eq_fallMap] at h₁
    exact (P.word.triangle l).eq_zero_of_middle _ P.uncoloured _ _ h₁ h₂
  turn_turnBack := (placed_turn_sq P N l o).1
  turnBack_turn := (placed_turn_sq P N l o).2

@[simp]
theorem placedCube_down {i : Fin 3} {x y : BraidCorner} (h : IsDrop i x y) :
    (placedCube P N l o).down h = cubeMap N ℤ (P.isPositive_three l) h :=
  rfl

@[simp]
theorem placedCube_up {i : Fin 3} {x y : BraidCorner} (h : IsDrop i x y) :
    (placedCube P N l o).up h = placedUp P N l o h :=
  rfl

@[simp]
theorem placedCube_sec : (placedCube P N l o).sec = placedSection P N l o :=
  rfl

@[simp]
theorem placedCube_ret : (placedCube P N l o).ret = placedRetraction P N l o :=
  rfl

/-- The part over the first crossing of the cube is the section. -/
theorem splitting_G : (P.splitting N l).G o = placedSection P N l o := by
  obtain ⟨hs, hac, -⟩ := leads_middle l
  obtain ⟨hP, -, hlast, -⟩ := sectionSteps_spec l _ hs
  rw [hac] at hlast
  have u := isStepAt_drop (hD := P.uncoloured) (o := o) (P.isPositive_three l)
    (show IsDrop 2 BraidCorner.ac BraidCorner.a by decide)
  have hr := isMiddleCorner_choice P.uncoloured P.split (braidThree l) o
  have hl := isLocal_corner l .ac
  refine IsModelChain.unique ?_ (isModelChain_section l)
  exact ⟨_, _, hP, P.word.modelWeb_corner P.uncoloured o l .a rfl _,
    P.word.modelWeb_corner P.uncoloured o l .ac hlast _, rfl,
    ((cubeSplitting_G (P.isPositive_three l) (P.word.triangle l) o u hr.first hr.second).trans
      (P.word.naturalSection_G_eq_modelMap P.uncoloured N o l (P.isPositive_three l 2) hs
        (hac ▸ hl.2.1) hl.2.2 u hr.first hr.second rfl hP _ _)).symm⟩

/-- The part under all three of a split middle corner, map by map. -/
theorem middleSplit_upper_apply {D : DrawnDiagram} {b : Bool} {c : Fin 3 → Fin D.numCrossings}
    (h : D.IsBraidTriangle b c) {r rA rT : D.State} (hr : IsMiddleCorner c r) (hD : D.IsUncoloured)
    (hne : ∀ x, x ≠ c 2 → r x = rA x) (hc : (r (c 2) : ℕ) = rA (c 2) + 1)
    (hneT : ∀ x, x ≠ c 1 → rT x = r x) (hcT : (rT (c 1) : ℕ) = r (c 1) + 1)
    (v : StateSpace N ℤ (D.resolution r)) :
    (h.middleSplit (N := N) hr hD hne hc hneT hcT).upper v =
      riseMap N hneT hcT (h.sectionMap N hr hD hne hc (h.retractMap N hr hD hne hc
        (fallMap N hneT hcT (riseMap N hneT hcT (h.sectionMap N hr hD hne hc
          (h.retractMap N hr hD hne hc v)))))) :=
  rfl

set_option maxRecDepth 4000 in
/-- **The idempotent at the top** is the one of the cube. -/
theorem placedCube_topPart (x : PlacedSpace P N l o .abc) :
    ((P.splitting N l).cube o).topPart x = (placedCube P N l o).topPart x := by
  have h₁ : IsDrop 1 BraidCorner.abc BraidCorner.ac := by decide
  have e : ∀ v, (P.splitting N l).H o v = placedUp P N l o h₁ (placedSection P N l o
      (placedRetraction P N l o (fallMap N
        (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o h₁).1
        (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o h₁).2
        (placedUp P N l o h₁ (placedSection P N l o (placedRetraction P N l o v)))))) := fun v =>
    (LinearMap.congr_fun (IsBraidTriangle.cubeSplitting_H (P.isPositive_three l)
      (P.word.triangle l) o) v).trans (middleSplit_upper_apply _ _ _ _ _ _ _ _ v)
  have d := (placedCube P N l o).detour (placedRetraction P N l o
    (cubeMap N ℤ (P.isPositive_three l) h₁ x))
  simp only [placedCube_down, placedCube_up, placedCube_sec, placedCube_ret] at d
  show x - (P.splitting N l).H o (cubeMap N ℤ (P.isPositive_three l) h₁ x) =
    x + placedUp P N l o h₁ (placedSection P N l o (placedRetraction P N l o
      (cubeMap N ℤ (P.isPositive_three l) h₁ x)))
  rw [e, ← cubeMap_eq_fallMap h₁, d, map_neg, map_neg, sub_neg_eq_add]

/-! ### Pieces in the disc -/

variable {N}

/-- **The steps up have terms.** -/
theorem hasTerms_up {i : Fin 3} {x y : BraidCorner} (h : IsDrop i x y) :
    HasTerms fun (P : Placed) o => (placedCube P N l o).up h :=
  hasTerms_riseMap (isLocal_corner l y) (isLocal_corner l x) (braidThree_eq l i)
    (leads_rise l i x y h)
    (fun P o => (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o h).1)
    fun P o => (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o h).2

/-- **The steps down have terms.** -/
theorem hasTerms_down {i : Fin 3} {x y : BraidCorner} (h : IsDrop i x y) :
    HasTerms fun (P : Placed) o => (placedCube P N l o).down h :=
  hasTerms_cubeMap l h

/-- **The section and the retraction have terms.** -/
theorem hasTerms_middleMaps :
    HasTerms (fun (P : Placed) o => (placedCube P N l o).sec) ∧
      HasTerms fun (P : Placed) o => (placedCube P N l o).ret := by
  obtain ⟨hs, hac, -⟩ := leads_middle l
  have hA := isLocal_corner l .a
  have hc := hac.symm ▸ isLocal_corner l .ac
  have hr := fun (P : Placed) o =>
    isMiddleCorner_choice P.uncoloured P.split (braidThree l) o
  have fA := fun (P : Placed) o => fall_drop (hD := P.uncoloured) (e := P.split)
    (ι := braidThree l) (P.isPositive_three l) o (show IsDrop 2 .ac .a by decide)
  exact ⟨hasTerms_sectionMap hs hc hA hr (fun P o => (fA P o).1) fun P o => (fA P o).2,
    hasTerms_retractMap hs hc hA hr (fun P o => (fA P o).1) fun P o => (fA P o).2⟩

/-! ### Degrees -/

variable {P}

/-- The maps move the degree by `n` and commute with the steps at the outer crossings. -/
def IsShiftedPart (l l' : Bool) (n : ℤ) {x y : BraidCorner}
    (φ : ∀ o, PlacedSpace P N l o x →ₗ[SymPoly N ℤ] PlacedSpace P N l' o y) : Prop :=
  (∀ o j v, v ∈ (cubeFamily P.uncoloured P.split (braidThree l) N ℤ).part o x j →
      φ o v ∈ (cubeFamily P.uncoloured P.split (braidThree l') N ℤ).part o y (j + n)) ∧
    ∀ o o' v, φ o' (cubeStep P.uncoloured P.split (braidThree l) N ℤ o o' x v) =
      cubeStep P.uncoloured P.split (braidThree l') N ℤ o o' y (φ o v)

/-- Natural parts do not move the degree. -/
theorem isShiftedPart_of_isNaturalPart {l' : Bool} {x y : BraidCorner}
    {φ : ∀ o, PlacedSpace P N l o x →ₗ[SymPoly N ℤ] PlacedSpace P N l' o y}
    (h : IsNaturalPart (cubeFamily P.uncoloured P.split (braidThree l) N ℤ)
      (cubeFamily P.uncoloured P.split (braidThree l') N ℤ)
      (cubeStep P.uncoloured P.split (braidThree l) N ℤ)
      (cubeStep P.uncoloured P.split (braidThree l') N ℤ) φ) :
    IsShiftedPart l l' 0 φ :=
  ⟨fun o j v hv => by rw [add_zero]; exact h.1 o j v hv, h.2⟩

/-- Composites move the degree by the sum. -/
theorem IsShiftedPart.comp {l' l'' : Bool} {n m : ℤ} {x y z : BraidCorner}
    {φ : ∀ o, PlacedSpace P N l o x →ₗ[SymPoly N ℤ] PlacedSpace P N l' o y}
    {ψ : ∀ o, PlacedSpace P N l' o y →ₗ[SymPoly N ℤ] PlacedSpace P N l'' o z}
    (hψ : IsShiftedPart l' l'' m ψ) (hφ : IsShiftedPart l l' n φ) :
    IsShiftedPart l l'' (n + m) fun o => ψ o ∘ₗ φ o :=
  ⟨fun o j v hv => by rw [← add_assoc]; exact hψ.1 o _ _ (hφ.1 o j v hv),
    fun o o' v => by simp only [LinearMap.comp_apply, hφ.2, hψ.2]⟩

/-- Maps that commute with the steps at the outer crossings commute with those of the families. -/
theorem cubeStep_comm {l' : Bool} {x y : BraidCorner}
    (φ : ∀ o, PlacedSpace P N l o x →ₗ[SymPoly N ℤ] PlacedSpace P N l' o y)
    (hcomm : ∀ (c : Fin P.m) (o o' : Fin P.m → Fin 2)
      (h : P.E.IsStepAt (P.split (.inl c))
        (splitState P.uncoloured P.split (o, x.choice (braidThree l)))
        (splitState P.uncoloured P.split (o', x.choice (braidThree l))))
      (h' : P.E.IsStepAt (P.split (.inl c))
        (splitState P.uncoloured P.split (o, y.choice (braidThree l')))
        (splitState P.uncoloured P.split (o', y.choice (braidThree l'))))
      (a : PlacedSpace P N l o x),
      φ o' (StateSpace.foamMap N ℤ (P.E.stepFoam h) a) =
        StateSpace.foamMap N ℤ (P.E.stepFoam h') (φ o a))
    (o o' : Fin P.m → Fin 2) (v : PlacedSpace P N l o x) :
    φ o' (cubeStep P.uncoloured P.split (braidThree l) N ℤ o o' x v) =
      cubeStep P.uncoloured P.split (braidThree l') N ℤ o o' y (φ o v) := by
  unfold cubeStep
  by_cases hs : ∃ c, P.E.IsStepAt (P.split (.inl c))
      (splitState P.uncoloured P.split (o, x.choice (braidThree l)))
      (splitState P.uncoloured P.split (o', x.choice (braidThree l)))
  · obtain ⟨c, hc⟩ := hs
    have hc' := (isStepAt_outer_iff P.uncoloured P.split (l := y.choice (braidThree l'))).2
      ((isStepAt_outer_iff P.uncoloured P.split).1 hc)
    rw [splitTransition_outer P.uncoloured P.split hc,
      splitTransition_outer P.uncoloured P.split hc', LinearMap.smul_apply, LinearMap.smul_apply,
      map_zsmul, hcomm c o o' hc hc' v]
  · rw [splitTransition_eq_zero P.uncoloured P.split fun b hb => hs ⟨b, hb⟩,
      splitTransition_eq_zero P.uncoloured P.split fun b hb =>
        hs ⟨b, (isStepAt_outer_iff P.uncoloured P.split).2
          ((isStepAt_outer_iff P.uncoloured P.split).1 hb)⟩]
    simp

/-- **The steps down keep the degree.** -/
theorem isShiftedPart_down {i : Fin 3} {x y : BraidCorner} (h : IsDrop i x y) :
    IsShiftedPart (P := P) (N := N) l l 0 fun o => (placedCube P N l o).down h :=
  isShiftedPart_of_isNaturalPart l (isNaturalPart_cubeMap N ℤ (P.isPositive_three l) h)

/-- **The steps up raise the degree by two.** -/
theorem isShiftedPart_up {i : Fin 3} {x y : BraidCorner} (h : IsDrop i x y) :
    IsShiftedPart (P := P) (N := N) l l 2 fun o => (placedCube P N l o).up h := by
  refine ⟨fun o j v hv => ?_, cubeStep_comm l _ fun c o o' hs hs' a => ?_⟩
  · have := riseMap_mem_part (N := N)
      (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o h).1
      (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o h).2 hv
    rw [P.E.stateShift_step N
        (isStepAt_drop (hD := P.uncoloured) (o := o) (P.isPositive_three l) h),
      show j - (P.E.stateShift N (splitState P.uncoloured P.split (o, x.choice (braidThree l))) - 1)
        + 1 = j + 2 - P.E.stateShift N (splitState P.uncoloured P.split
          (o, x.choice (braidThree l))) by ring] at this
    exact this
  · exact (foamMap_stepFoam_riseMap (fun e => Sum.inr_ne_inl (P.split.injective e))
      (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o h).1
      (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o h).2
      (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o' h).1
      (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o' h).2 hs' hs a).symm

/-- **The section keeps the degree and the retraction lowers it by two.** -/
theorem isShiftedPart_middleMaps :
    IsShiftedPart (P := P) (N := N) l l 0 (fun o => (placedCube P N l o).sec) ∧
      IsShiftedPart (P := P) (N := N) l l (-2) fun o => (placedCube P N l o).ret := by
  have hd : ∀ (c : Fin P.m) i, P.split (.inr (braidThree l i)) ≠ P.split (.inl c) :=
    fun c i e => Sum.inr_ne_inl (P.split.injective e)
  have fA := fun o => fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o
    (show IsDrop 2 BraidCorner.ac BraidCorner.a by decide)
  have u := fun o => isStepAt_drop (hD := P.uncoloured) (o := o) (P.isPositive_three l)
    (show IsDrop 2 BraidCorner.ac BraidCorner.a by decide)
  refine ⟨⟨fun o j v hv => ?_, cubeStep_comm l _ fun c o o' hs hs' a => ?_⟩,
    fun o j v hv => ?_, cubeStep_comm l _ fun c o o' hs hs' a => ?_⟩
  · have := (P.word.triangle l).sectionMap_mem_part (N := N)
      (isMiddleCorner_choice P.uncoloured P.split (braidThree l) o) P.uncoloured
      (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o
        (show IsDrop 2 .ac .a by decide)).1
      (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o
        (show IsDrop 2 .ac .a by decide)).2 hv
    rw [P.E.stateShift_step N (u o), sub_sub, sub_add_cancel] at this
    rw [add_zero]
    exact this
  · exact ((P.word.triangle l).sectionMap_stepFoam_comm
      (isMiddleCorner_choice P.uncoloured P.split (braidThree l) o)
      (isMiddleCorner_choice P.uncoloured P.split (braidThree l) o') P.uncoloured
      (fA o).1 (fA o).2 (fA o').1 (fA o').2 (hd c) hs' hs a).symm
  · have := (P.word.triangle l).retractMap_mem_part (N := N)
      (isMiddleCorner_choice P.uncoloured P.split (braidThree l) o) P.uncoloured
      (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o
        (show IsDrop 2 .ac .a by decide)).1
      (fall_drop P.uncoloured P.split (braidThree l) (P.isPositive_three l) o
        (show IsDrop 2 .ac .a by decide)).2 hv
    show _ ∈ StateSpace.part N ℤ _ (j + -2 - P.E.stateShift N _)
    rw [P.E.stateShift_step N (u o), show j + -2 -
      (P.E.stateShift N (splitState P.uncoloured P.split (o, BraidCorner.ac.choice (braidThree l)))
        - 1) = j - P.E.stateShift N (splitState P.uncoloured P.split
          (o, BraidCorner.ac.choice (braidThree l))) - 1 by ring]
    exact this
  · exact ((P.word.triangle l).retractMap_stepFoam_comm
      (isMiddleCorner_choice P.uncoloured P.split (braidThree l) o)
      (isMiddleCorner_choice P.uncoloured P.split (braidThree l) o') P.uncoloured
      (fA o).1 (fA o).2 (fA o').1 (fA o').2 (hd c) hs hs' a).symm

end KhovanovStudies.LasagnaBraid

end
