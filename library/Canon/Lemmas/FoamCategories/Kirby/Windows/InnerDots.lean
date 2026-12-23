/-
Dots on the middle one of three stages, read at the ends of their window.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.PlanarStage
import Canon.Lemmas.FoamCategories.Kirby.ShiftLaws
import Canon.Lemmas.FoamCategories.Kirby.Windows.PointDots
import Canon.Lemmas.FoamCategories.Kirby.Windows.SeamDot
import Canon.Lemmas.FoamCategories.Kirby.Windows.ShiftedBlock

/-!
# Dots inside a window of three stages

Three stages are the stack of their words, with the sum of their shifts.  A dot at a point of the
middle stage that a strand of the stage below or above takes to an end of the window is the dot
of the stack at that end.  So an isomorphism of two such windows, or of a window
and one stage, extends to all shifts as a family of isomorphisms that passes these dots exactly.

## Main definitions

* `FoamCat.windowStackIso`: three stages as their stacked words, shifted.
* `FoamCat.innerDot`: the dot at a point of the middle stage, in the window.
* `FoamCat.LeavesAt`: the dot of a point of the middle stage is that of an end of the window.

## Main results

* `FoamCat.leavesAt_below`, `FoamCat.leavesAt_above`: points on strands that leave.
* `FoamCat.lowestDot_windowStackIso`: points below the lowest stage.
* `FoamCat.exists_stackFamily`, `FoamCat.exists_innerFamily`: the families.
* `FoamCat.IsPointDot.isLift_innerDot`: dots of towers, read in the window.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n m₁ m₂ c : ℕ} (hₓ hy hz : ℤ) {u w v : List PlanarPiece}
  (hu : wordAfter n u = m₁) (hw : wordAfter m₁ w = m₂) (hv : wordAfter m₂ v = c)

variable (k) in
/-- The stacked words of three stages. -/
abbrev windowWord : TangleKom k (n + c) :=
  (pairWord k hw hv).stack (castTop hu (wordComplex k n u))

include hw hv in
/-- The strands above the two upper stages. -/
theorem towerAfter_upperPair (qy qz : ℤ) :
    towerAfter m₁ [(hy, qy, w), (hz, qz, v)] = c :=
  towerAfter_window (B := [(hy, qy, w)]) hw (post := [(hz, qz, v)]) hv

include hu hw hv in
/-- The strands above the window. -/
theorem towerAfter_triple (qx qy qz : ℤ) :
    towerAfter n [(hₓ, qx, u), (hy, qy, w), (hz, qz, v)] = c :=
  towerAfter_window (B := [(hₓ, qx, u)]) hu (towerAfter_upperPair hy hz hw hv qy qz)

/-- **Three stages are their stacked words, shifted.** -/
def windowStackIso (qx qy qz Q : ℤ) (e : qz + qy + qx = Q) :
    towerArrow k n [(hₓ, qx, u), (hy, qy, w), (hz, qz, v)]
        (towerAfter_triple hₓ hy hz hu hw hv qx qy qz) ≅
      komArrow ((windowWord k hu hw hv).shift (hz + hy + hₓ) Q) :=
  blockArrowIso (hₓ, qx, u) (hy, qy, w) (hz, qz, v) hu hw hv
      (towerAfter_upperPair hy hz hw hv qy qz) _ ≪≫
    whiskerLeftIso _ (stagePairIso hy qy hz qz (qz + qy) hw hv rfl) ≪≫
    whiskerRightIso (stageShiftIso hₓ qx u hu) _ ≪≫
    pairArrowIso _ _ hₓ qx (hz + hy) (qz + qy) Q e

/-- Stacking with any name of the shift of the two upper stages. -/
theorem windowStackIso_eq (qx qy qz Q R : ℤ) (e : qz + qy + qx = Q) (eR : qz + qy = R)
    (e' : R + qx = Q) :
    windowStackIso (k := k) hₓ hy hz hu hw hv qx qy qz Q e =
      blockArrowIso (hₓ, qx, u) (hy, qy, w) (hz, qz, v) hu hw hv
          (towerAfter_upperPair hy hz hw hv qy qz) _ ≪≫
        whiskerLeftIso _ (stagePairIso hy qy hz qz R hw hv eR) ≪≫
        whiskerRightIso (stageShiftIso hₓ qx u hu) _ ≪≫
        pairArrowIso _ _ hₓ qx (hz + hy) R Q e' := by
  subst eR
  rfl

/-- The dot at the point `p` of the middle stage, in the window. -/
def innerDot (qx qy qz : ℤ) (p : Fin (m₁ + m₂)) :
    towerArrow k n [(hₓ, qx, u), (hy, qy, w), (hz, qz, v)]
        (towerAfter_triple hₓ hy hz hu hw hv qx qy qz) ⟶
      towerArrow k n [(hₓ, qx, u), (hy, qy + 2, w), (hz, qz, v)]
        (towerAfter_triple hₓ hy hz hu hw hv qx (qy + 2) qz) :=
  extendBelow [(hₓ, qx, u)] hu (towerAfter_upperPair hy hz hw hv qy qz)
    (towerAfter_upperPair hy hz hw hv (qy + 2) qz) _ _
    (extendAbove (B := [(hy, qy, w)]) (B' := [(hy, qy + 2, w)]) [(hz, qz, v)] hw hw hv _ _
      (stageDot hy qy w hw p))

/-- **A point of the middle stage leaves the window at `x`**: its dot is that of the stack there. -/
def LeavesAt (p : Fin (m₁ + m₂)) (x : Fin (n + c)) : Prop :=
  ∀ (qx qy qz Q : ℤ) (e : qz + qy + qx = Q),
    innerDot hₓ hy hz hu hw hv qx qy qz p ≫
        (windowStackIso hₓ hy hz hu hw hv qx (qy + 2) qz (Q + 2) (by omega)).hom =
      (windowStackIso hₓ hy hz hu hw hv qx qy qz Q e).hom ≫
        shiftDot (windowWord k hu hw hv) x (hz + hy + hₓ) Q

/-- A map of the middle of three stages, on the composite. -/
theorem innerDot_blockArrowIso (qx qy qz : ℤ) (p : Fin (m₁ + m₂)) :
    innerDot (k := k) hₓ hy hz hu hw hv qx qy qz p ≫
        (blockArrowIso (hₓ, qx, u) (hy, qy + 2, w) (hz, qz, v) hu hw hv
          (towerAfter_upperPair hy hz hw hv (qy + 2) qz) _).hom =
      (blockArrowIso (hₓ, qx, u) (hy, qy, w) (hz, qz, v) hu hw hv
          (towerAfter_upperPair hy hz hw hv qy qz) _).hom ≫
        towerArrow k n [(hₓ, qx, u)] hu ◁
          (stageDot hy qy w hw p ▷ towerArrow k m₂ [(hz, qz, v)] hv) := by
  simp only [innerDot, extendBelow, extendAbove, blockArrowIso, Iso.trans_hom,
    whiskerLeftIso_hom, whiskerLeft_comp, Category.assoc]
  erw [joinIso_single, joinIso_single, joinIso_single, joinIso_single]
  erw [Iso.inv_hom_id_assoc]
  rw [whiskerLeft_inv_hom, Category.comp_id]

/-- **A point below the middle stage on a strand of the stage below.** -/
theorem leavesAt_below {p₀ : Fin n} {p : Fin m₁}
    (hd : DotSlides (castTop hu (wordComplex k n u)) (boundaryEquiv n m₁ (Sum.inl p₀))
      (boundaryEquiv n m₁ (Sum.inr p)) 1) :
    LeavesAt (k := k) hₓ hy hz hu hw hv (boundaryEquiv m₁ m₂ (Sum.inl p))
      (boundaryEquiv n c (Sum.inl p₀)) := by
  intro qx qy qz Q e
  have hmid : stageDot (k := k) hy qy w hw (boundaryEquiv m₁ m₂ (Sum.inl p)) ▷
      towerArrow k m₂ [(hz, qz, v)] hv ≫
        (stagePairIso hy (qy + 2) hz qz (qz + qy + 2) hw hv (by omega)).hom =
      (stagePairIso hy qy hz qz (qz + qy) hw hv rfl).hom ≫
        shiftDot (pairWord k hw hv) (boundaryEquiv m₁ c (Sum.inl p)) (hz + hy) (qz + qy) :=
    stageDot_pair_below hy qy hz qz (qz + qy) hw hv rfl p
  have hlow : komArrow ((castTop hu (wordComplex k n u)).shift hₓ qx) ◁
      shiftDot (pairWord k hw hv) (boundaryEquiv m₁ c (Sum.inl p)) (hz + hy) (qz + qy) ≫
        (pairArrowIso _ _ hₓ qx (hz + hy) (qz + qy + 2) (Q + 2) (by omega)).hom =
      (pairArrowIso _ _ hₓ qx (hz + hy) (qz + qy) Q e).hom ≫
        shiftDot (windowWord k hu hw hv) (boundaryEquiv n c (Sum.inl p₀)) (hz + hy + hₓ) Q := by
    have hs : shiftDot (k := k) (castTop hu (wordComplex k n u))
        (boundaryEquiv n m₁ (Sum.inr p)) hₓ qx =
        shiftDot (castTop hu (wordComplex k n u)) (boundaryEquiv n m₁ (Sum.inl p₀)) hₓ qx := by
      rw [shiftDot, shiftDot, (hd.symm (one_mul 1)) hₓ qx, one_smul]
    have h := shiftDot_pair_seam (k := k) (castTop hu (wordComplex k n u)) (pairWord k hw hv)
      hₓ qx (hz + hy) (qz + qy) Q e e p
    rw [Iso.inv_comp_eq, Iso.hom_inv_id_assoc, hs,
      shiftDot_pair_below _ _ hₓ qx (hz + hy) (qz + qy) Q e p₀] at h
    exact h.symm
  rw [windowStackIso_eq hₓ hy hz hu hw hv qx (qy + 2) qz (Q + 2) (qz + qy + 2) _ (by omega)
      (by omega), windowStackIso_eq hₓ hy hz hu hw hv qx qy qz Q (qz + qy) e rfl e]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [reassoc_of% innerDot_blockArrowIso hₓ hy hz hu hw hv qx qy qz, ← whiskerLeft_comp_assoc,
    hmid, whiskerLeft_comp_assoc, whisker_exchange_assoc, hlow]

/-- **A point above the middle stage on a strand of the stage above.** -/
theorem leavesAt_above {p : Fin m₂} {p₁ : Fin c}
    (hd : DotSlides (castTop hv (wordComplex k m₂ v)) (boundaryEquiv m₂ c (Sum.inl p))
      (boundaryEquiv m₂ c (Sum.inr p₁)) 1) :
    LeavesAt (k := k) hₓ hy hz hu hw hv (boundaryEquiv m₁ m₂ (Sum.inr p))
      (boundaryEquiv n c (Sum.inr p₁)) := by
  intro qx qy qz Q e
  have hmid : stageDot (k := k) hy qy w hw (boundaryEquiv m₁ m₂ (Sum.inr p)) ▷
      towerArrow k m₂ [(hz, qz, v)] hv ≫
        (stagePairIso hy (qy + 2) hz qz (qz + qy + 2) hw hv (by omega)).hom =
      (stagePairIso hy qy hz qz (qz + qy) hw hv rfl).hom ≫
        shiftDot (pairWord k hw hv) (boundaryEquiv m₁ c (Sum.inr p₁)) (hz + hy) (qz + qy) := by
    have h := stageDot_pair_seam (k := k) hy qy hz qz (qz + qy) hw hv rfl rfl p
    rw [Iso.inv_comp_eq, Iso.hom_inv_id_assoc, stageDot_eq_of_slides hz qz hd] at h
    exact h.trans (stageDot_pair_above hy qy hz qz (qz + qy) hw hv rfl p₁)
  have hlow : komArrow ((castTop hu (wordComplex k n u)).shift hₓ qx) ◁
      shiftDot (pairWord k hw hv) (boundaryEquiv m₁ c (Sum.inr p₁)) (hz + hy) (qz + qy) ≫
        (pairArrowIso _ _ hₓ qx (hz + hy) (qz + qy + 2) (Q + 2) (by omega)).hom =
      (pairArrowIso _ _ hₓ qx (hz + hy) (qz + qy) Q e).hom ≫
        shiftDot (windowWord k hu hw hv) (boundaryEquiv n c (Sum.inr p₁)) (hz + hy + hₓ) Q :=
    shiftDot_pair_above _ _ hₓ qx (hz + hy) (qz + qy) Q e p₁
  rw [windowStackIso_eq hₓ hy hz hu hw hv qx (qy + 2) qz (Q + 2) (qz + qy + 2) _ (by omega)
      (by omega), windowStackIso_eq hₓ hy hz hu hw hv qx qy qz Q (qz + qy) e rfl e]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [reassoc_of% innerDot_blockArrowIso hₓ hy hz hu hw hv qx qy qz, ← whiskerLeft_comp_assoc,
    hmid, whiskerLeft_comp_assoc, whisker_exchange_assoc, hlow]

/-- **A dot below the window at its lowest stage.** -/
theorem lowestDot_windowStackIso (qx qy qz Q : ℤ) (e : qz + qy + qx = Q) (p : Fin n) :
    extendAbove (k := k) (B := [(hₓ, qx, u)]) (B' := [(hₓ, qx + 2, u)])
        [(hy, qy, w), (hz, qz, v)] hu hu (towerAfter_upperPair hy hz hw hv qy qz)
        (towerAfter_triple hₓ hy hz hu hw hv qx qy qz)
        (towerAfter_triple hₓ hy hz hu hw hv (qx + 2) qy qz)
        (stageDot hₓ qx u hu (boundaryEquiv n m₁ (Sum.inl p))) ≫
      (windowStackIso hₓ hy hz hu hw hv (qx + 2) qy qz (Q + 2) (by omega)).hom =
      (windowStackIso hₓ hy hz hu hw hv qx qy qz Q e).hom ≫
        shiftDot (windowWord k hu hw hv) (boundaryEquiv n c (Sum.inl p)) (hz + hy + hₓ) Q := by
  rw [windowStackIso_eq hₓ hy hz hu hw hv (qx + 2) qy qz (Q + 2) (qz + qy) _ rfl (by omega),
    windowStackIso_eq hₓ hy hz hu hw hv qx qy qz Q (qz + qy) e rfl e]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  erw [reassoc_of% extendAbove_blockArrowIso (k := k) (x := (hₓ, qx, u))
    (x' := (hₓ, qx + 2, u)) (hy, qy, w) (hz, qz, v) hu hu hw hv
    (towerAfter_upperPair hy hz hw hv qy qz)]
  refine congrArg (_ ≫ ·) ?_
  rw [← whisker_exchange_assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [← comp_whiskerRight_assoc]
  simp only [stageDot, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [comp_whiskerRight_assoc, shiftDot_pair_below _ _ hₓ qx (hz + hy) (qz + qy) Q e p]

/-- The point below the middle stage where a strand from the bottom of the window arrives. -/
theorem leavesAt_strandAfter_below (hf : Fits n u) {p₀ p : ℕ} (hp₀ : p₀ < n) (hp : p < m₁)
    (hs : strandAfter u p₀ = some p) :
    LeavesAt (k := k) hₓ hy hz hu hw hv (boundaryEquiv m₁ m₂ (Sum.inl ⟨p, hp⟩))
      (boundaryEquiv n c (Sum.inl ⟨p₀, hp₀⟩)) := by
  refine leavesAt_below hₓ hy hz hu hw hv ?_
  subst hu
  exact (dotSlides_strandAfter hf hp₀ hs).2

/-- The point above the middle stage from which a strand runs to the top of the window. -/
theorem leavesAt_strandAfter_above (hf : Fits m₂ v) {p p₁ : ℕ} (hp : p < m₂) (hp₁ : p₁ < c)
    (hs : strandAfter v p = some p₁) :
    LeavesAt (k := k) hₓ hy hz hu hw hv (boundaryEquiv m₁ m₂ (Sum.inr ⟨p, hp⟩))
      (boundaryEquiv n c (Sum.inr ⟨p₁, hp₁⟩)) := by
  refine leavesAt_above hₓ hy hz hu hw hv ?_
  subst hv
  exact (dotSlides_strandAfter hf hp hs).2

/-- **An isomorphism of shifted complexes at every shift**, natural in the dots. -/
theorem exists_komShiftFamily {j : ℕ} {C C' : TangleKom k (n + j)} {H Q₀ : ℤ}
    (i : komArrow (C.shift H Q₀) ≅ komArrow (C'.shift H Q₀)) :
    ∃ η : ∀ Q, komArrow (C.shift H Q) ≅ komArrow (C'.shift H Q),
      ∀ x Q, shiftDot C x H Q ≫ (η (Q + 2)).hom = (η Q).hom ≫ shiftDot C' x H Q := by
  have eS : toHtpy.obj (C.shift H Q₀).1 ≅ toHtpy.obj (C'.shift H Q₀).1 :=
    ⟨i.hom, i.inv, i.hom_inv_id, i.inv_hom_id⟩
  obtain ⟨z⟩ := nonempty_shift_shift C (-H) (-Q₀) H Q₀
  obtain ⟨z'⟩ := nonempty_shift_shift C' (-H) (-Q₀) H Q₀
  obtain ⟨z₀⟩ := nonempty_shift_zero C
  obtain ⟨z₀'⟩ := nonempty_shift_zero C'
  rw [neg_add_cancel, neg_add_cancel] at z z'
  let e : HomotopyEquiv C.1 C'.1 :=
    (HomotopyEquiv.ofIso (z ≪≫ z₀).symm).trans
      ((HomotopyCategory.homotopyEquivOfIso
        (shiftEquivIso (HomotopyCategory.homotopyEquivOfIso eS) (-H) (-Q₀))).trans
          (HomotopyEquiv.ofIso (z' ≪≫ z₀')))
  exact ⟨fun Q => tangleKomIso (shiftEquivIso e H Q), fun x Q =>
    (toHtpy.map_comp _ _).symm.trans
      ((congrArg toHtpy.map (movedDot_shiftHom e.hom x H Q)).trans (toHtpy.map_comp _ _))⟩

/-- **One stage is three, at all shifts**: the isomorphisms from the stacked stage pass exactly
the dots that leave. -/
theorem exists_stackFamily {W : List PlanarPiece} (hW : wordAfter n W = c) {qx₀ qy₀ qz₀ : ℤ}
    (G₀ : towerArrow k n [(hz + hy + hₓ, qz₀ + qy₀ + qx₀, W)] hW ⟶
      towerArrow k n [(hₓ, qx₀, u), (hy, qy₀, w), (hz, qz₀, v)]
        (towerAfter_triple hₓ hy hz hu hw hv qx₀ qy₀ qz₀)) [IsIso G₀] :
    ∃ G : ∀ qx qy qz Q : ℤ, qz + qy + qx = Q →
        (towerArrow k n [(hz + hy + hₓ, Q, W)] hW ⟶
          towerArrow k n [(hₓ, qx, u), (hy, qy, w), (hz, qz, v)]
            (towerAfter_triple hₓ hy hz hu hw hv qx qy qz)),
      (∀ qx qy qz Q e, IsIso (G qx qy qz Q e)) ∧
      (∀ {p : Fin (m₁ + m₂)} {x : Fin (n + c)}, LeavesAt (k := k) hₓ hy hz hu hw hv p x →
        ∀ qx qy qz Q (e : qz + qy + qx = Q),
          stageDot (hz + hy + hₓ) Q W hW x ≫ G qx (qy + 2) qz (Q + 2) (by omega) =
            G qx qy qz Q e ≫ innerDot hₓ hy hz hu hw hv qx qy qz p) ∧
      ∀ (p : Fin n) qx qy qz Q (e : qz + qy + qx = Q),
        stageDot (hz + hy + hₓ) Q W hW (boundaryEquiv n c (Sum.inl p)) ≫
            G (qx + 2) qy qz (Q + 2) (by omega) =
          G qx qy qz Q e ≫ extendAbove (B := [(hₓ, qx, u)]) (B' := [(hₓ, qx + 2, u)])
            [(hy, qy, w), (hz, qz, v)] hu hu (towerAfter_upperPair hy hz hw hv qy qz)
            (towerAfter_triple hₓ hy hz hu hw hv qx qy qz)
            (towerAfter_triple hₓ hy hz hu hw hv (qx + 2) qy qz)
            (stageDot hₓ qx u hu (boundaryEquiv n m₁ (Sum.inl p))) := by
  obtain ⟨η, hη⟩ := exists_komShiftFamily
    ((stageShiftIso (hz + hy + hₓ) (qz₀ + qy₀ + qx₀) W hW).symm ≪≫ asIso G₀ ≪≫
      windowStackIso hₓ hy hz hu hw hv qx₀ qy₀ qz₀ _ rfl)
  refine ⟨fun qx qy qz Q e => (stageShiftIso (hz + hy + hₓ) Q W hW ≪≫ η Q ≪≫
    (windowStackIso hₓ hy hz hu hw hv qx qy qz Q e).symm).hom,
    fun _ _ _ _ _ => Iso.isIso_hom _, fun {p x} hp qx qy qz Q e => ?_,
    fun p qx qy qz Q e => ?_⟩
  · simp only [stageDot, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% hη x Q]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    rw [Iso.comp_inv_eq, Category.assoc, hp qx qy qz Q e, Iso.inv_hom_id_assoc]
  · have hp := lowestDot_windowStackIso (k := k) hₓ hy hz hu hw hv qx qy qz Q e p
    simp only [stageDot, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc] at hp ⊢
    rw [reassoc_of% hη _ Q]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    rw [Iso.comp_inv_eq, Category.assoc, hp, Iso.inv_hom_id_assoc]

/-- **One isomorphism at all shifts of the middle stage**, exact on the dots that leave at the
same ends. -/
theorem exists_innerFamily {m₁' m₂' : ℕ} {u' w' v' : List PlanarPiece}
    (hu' : wordAfter n u' = m₁') (hw' : wordAfter m₁' w' = m₂') (hv' : wordAfter m₂' v' = c)
    (qx qz : ℤ) {g₀ : ℤ}
    (G₀ : towerArrow k n [(hₓ, qx, u), (hy, g₀, w), (hz, qz, v)]
        (towerAfter_triple hₓ hy hz hu hw hv qx g₀ qz) ⟶
      towerArrow k n [(hₓ, qx, u'), (hy, g₀, w'), (hz, qz, v')]
        (towerAfter_triple hₓ hy hz hu' hw' hv' qx g₀ qz)) [IsIso G₀] :
    ∃ G : ∀ g, towerArrow k n [(hₓ, qx, u), (hy, g, w), (hz, qz, v)]
        (towerAfter_triple hₓ hy hz hu hw hv qx g qz) ⟶
      towerArrow k n [(hₓ, qx, u'), (hy, g, w'), (hz, qz, v')]
        (towerAfter_triple hₓ hy hz hu' hw' hv' qx g qz),
      (∀ g, IsIso (G g)) ∧
      ∀ {p : Fin (m₁ + m₂)} {p' : Fin (m₁' + m₂')} {x : Fin (n + c)},
        LeavesAt (k := k) hₓ hy hz hu hw hv p x →
        LeavesAt (k := k) hₓ hy hz hu' hw' hv' p' x → ∀ g,
        innerDot hₓ hy hz hu hw hv qx g qz p ≫ G (g + 2) =
          G g ≫ innerDot hₓ hy hz hu' hw' hv' qx g qz p' := by
  let C := windowWord k hu hw hv
  let C' := windowWord k hu' hw' hv'
  let H := hz + hy + hₓ
  let Q₀ := qz + g₀ + qx
  let i := (windowStackIso (k := k) hₓ hy hz hu hw hv qx g₀ qz Q₀ rfl).symm ≪≫ asIso G₀ ≪≫
    windowStackIso hₓ hy hz hu' hw' hv' qx g₀ qz Q₀ rfl
  obtain ⟨η, hη⟩ := exists_komShiftFamily i
  let G : ∀ g, towerArrow k n [(hₓ, qx, u), (hy, g, w), (hz, qz, v)]
        (towerAfter_triple hₓ hy hz hu hw hv qx g qz) ⟶
      towerArrow k n [(hₓ, qx, u'), (hy, g, w'), (hz, qz, v')]
        (towerAfter_triple hₓ hy hz hu' hw' hv' qx g qz) := fun g =>
    (windowStackIso hₓ hy hz hu hw hv qx g qz (qz + g + qx) rfl ≪≫ η _ ≪≫
      (windowStackIso hₓ hy hz hu' hw' hv' qx g qz (qz + g + qx) rfl).symm).hom
  have hG : ∀ g Q (eQ : qz + g + qx = Q), G g = (windowStackIso hₓ hy hz hu hw hv qx g qz Q eQ ≪≫
      η Q ≪≫ (windowStackIso hₓ hy hz hu' hw' hv' qx g qz Q eQ).symm).hom := by
    intro g Q eQ
    subst eQ
    rfl
  refine ⟨G, fun g => Iso.isIso_hom _, fun {p p' x} hp hp' g => ?_⟩
  rw [hG (g + 2) (qz + g + qx + 2) (by omega), hG g _ rfl]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% hp qx g qz _ rfl, reassoc_of% hη x]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  rw [Iso.comp_inv_eq, Category.assoc, hp' qx g qz _ rfl, Iso.inv_hom_id_assoc]

/-- **The dot of a tower at the middle of a window is the inner dot.** -/
theorem IsPointDot.isLift_innerDot {n₀ b : ℕ} {S S' pre post : List TowerStage}
    {hS : towerAfter n₀ S = b} {hS' : towerAfter n₀ S' = b}
    {f : towerArrow k n₀ S hS ⟶ towerArrow k n₀ S' hS'} {P : ℕ ⊕ ℕ} {qx qy qz : ℤ}
    {p : Fin (m₁ + m₂)} (hf : IsPointDot (pre.length + 1) P f) (hp : IsPointAt P p)
    (eS : S = pre ++ ([(hₓ, qx, u), (hy, qy, w), (hz, qz, v)] ++ post))
    (eS' : S' = pre ++ ([(hₓ, qx, u), (hy, qy + 2, w), (hz, qz, v)] ++ post))
    (hpre : towerAfter n₀ pre = n) (hpost : towerAfter c post = b) :
    IsLift pre.length (innerDot hₓ hy hz hu hw hv qx qy qz p) f := by
  obtain ⟨F, hF⟩ := exists_isLift (k := k) (innerDot hₓ hy hz hu hw hv qx qy qz p) (hS := hS)
    (hS' := hS') eS eS' hpre hpost
  have h₁ := IsLift.of_extendBelow (P := [(hₓ, qx, u)]) hF hu
    (hB := towerAfter_upperPair hy hz hw hv qy qz)
    (hB' := towerAfter_upperPair hy hz hw hv (qy + 2) qz)
    (g := extendAbove (B := [(hy, qy, w)]) (B' := [(hy, qy + 2, w)]) [(hz, qz, v)] hw hw hv _ _
      (stageDot hy qy w hw p)) rfl rfl (by simp [innerDot])
  have h₂ := IsLift.of_extendAbove (B := [(hy, qy, w)]) (B' := [(hy, qy + 2, w)])
    (U := [(hz, qz, v)]) (hB := hw) (hB' := hw)
    (g := stageDot hy qy w hw p) h₁ hv rfl rfl (by simp)
  exact hf.eq ⟨m₁, m₂, hy, qy, w, hw, p, hp, h₂⟩ ▸ hF

end FoamCat

end
