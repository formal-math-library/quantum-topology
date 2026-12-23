/-
A stage as shifted straight strands beside its word, and the dots at its boundary points.
-/
import Canon.Lemmas.FoamCategories.Kirby.BlockExtension
import Canon.Lemmas.FoamCategories.Kirby.Planar.DotSlide
import Canon.Lemmas.FoamCategories.Kirby.Planar.SquareArrows

/-!
# Stages through the shift functor

A stage with the shifts `(h, q)` is the complex of its word moved by `(h, q)`, so it is shifted
straight strands followed by the word, and also the word followed by shifted straight strands.
A dot at a boundary point of the stage is the dot of the shift functor; below it is the dot on
the strands below, above that on the strands above.

## Main definitions

* `FoamCat.strandsArrow`, `FoamCat.strandsDot`: shifted straight strands and their dots.
* `FoamCat.singleShiftIso`, `FoamCat.smoothingDot`: one shifted smoothing and its dots.
* `FoamCat.stageShiftIso`: a stage is its word, shifted.
* `FoamCat.stageDot`: the dot at a boundary point of a stage.

## Main results

* `FoamCat.stageDot_below`, `FoamCat.stageDot_above`: dots on the strands below and above.
* `FoamCat.stageDot_eq_of_slides`: dots at the two ends of a strand.
* `FoamCat.stageDot_nil`: on straight strands it is the dotted identity.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)

variable {k : Type} [CommRing k] {n b : ℕ}

variable (k) in
/-- Shifted straight strands as an arrow. -/
abbrev strandsArrow (n : ℕ) (h q : ℤ) : (⟨n⟩ : TangleBicat k) ⟶ ⟨n⟩ :=
  komArrow (shiftedStraightKom k n h q)

/-- The class of the dot on the strand `p` of shifted straight strands. -/
def strandsDot (p : Fin n) (h q : ℤ) : strandsArrow k n h q ⟶ strandsArrow k n h (q + 2) :=
  toHtpy.map (oneSummandHom (c := ComplexShape.up ℤ) h (strandDot k n p q))

/-- Strands below a complex, as a shift of it. -/
def belowArrowIso (X : TangleKom k (n + b)) (h q : ℤ) :
    strandsArrow k n h q ≫ komArrow X ≅ komArrow (X.shift h q) :=
  tangleKomIso (toHtpy.mapIso (belowShiftIso X h q))

/-- Strands above a complex, as a shift of it. -/
def aboveArrowIso (X : TangleKom k (n + b)) (h q : ℤ) :
    komArrow X ≫ strandsArrow k b h q ≅ komArrow (X.shift h q) :=
  tangleKomIso (toHtpy.mapIso (aboveShiftIso X h q))

/-- The class of the dot at a boundary point of a shifted complex. -/
def shiftDot (X : TangleKom k (n + b)) (x : Fin (n + b)) (h q : ℤ) :
    komArrow (X.shift h q) ⟶ komArrow (X.shift h (q + 2)) :=
  toHtpy.map (movedDot X x h q)

/-- A dot on strands below a complex is the dot at the point over it. -/
theorem strandsDot_whiskerRight (X : TangleKom k (n + b)) (p : Fin n) (h q : ℤ) :
    strandsDot p h q ▷ komArrow X ≫ (belowArrowIso X h (q + 2)).hom =
      (belowArrowIso X h q).hom ≫ shiftDot X (Fin.castAdd b p) h q := by
  have e : (strandsDot (k := k) p h q ▷ komArrow X) = toHtpy.map
      (stackHom (𝟙 X.1) (oneSummandHom (c := ComplexShape.up ℤ) h (strandDot k n p q))) :=
    (congrArg (stackClass · _) (classId_eq _)).trans (stackClass_map _ _)
  rw [e]
  exact (toHtpy.map_comp _ _).symm.trans
    ((congrArg toHtpy.map (stackHom_dot_below X h q p)).trans (toHtpy.map_comp _ _))

/-- A dot on strands above a complex is the dot at the point under it. -/
theorem whiskerLeft_strandsDot (X : TangleKom k (n + b)) (p : Fin b) (h q : ℤ) :
    komArrow X ◁ strandsDot p h q ≫ (aboveArrowIso X h (q + 2)).hom =
      (aboveArrowIso X h q).hom ≫ shiftDot X (boundaryEquiv n b (Sum.inr p)) h q := by
  have e : (komArrow X ◁ strandsDot (k := k) p h q) = toHtpy.map
      (stackHom (oneSummandHom (c := ComplexShape.up ℤ) h (strandDot k b p q)) (𝟙 X.1)) :=
    (congrArg (stackClass _ ·) (classId_eq _)).trans (stackClass_map _ _)
  rw [e]
  exact (toHtpy.map_comp _ _).symm.trans
    ((congrArg toHtpy.map (stackHom_dot_above X h q p)).trans (toHtpy.map_comp _ _))

/-- The dot at a boundary point of one smoothing, from the shift `s` to the shift `s + 2`. -/
def smoothingDot (O : Smoothing n) (x : Fin n) (s : ℤ) :
    ShiftedDotted.of k O s ⟶ ShiftedDotted.of k O (s + 2) :=
  ShiftedDotted.homMk k (Cob3Dotl.homMk k (dotAt O (Sum.inl x)))
    (ShiftedDotted.homMk_mem_shiftedHom_of_deg _ ((deg_id_addDots _ _).trans
      (show (-2 : ℤ) = s - (s + 2) by ring)))

/-- One smoothing shifted, with its shift named. -/
def singleShiftIso (O : Smoothing n) (h q q₀ : ℤ) {s : ℤ} (hs : s = q₀ + q) :
    ((TangleKom.single (k := k) O 0 q₀).shift h q).1 ≅ (TangleKom.single (k := k) O h s).1 :=
  HomologicalComplex.isoOfSummandEquiv
    (fun p =>
      { toFun := fun x => ⟨by have : p - h = 0 := x.down; omega⟩
        invFun := fun x => ⟨by have : p = h := x.down; omega⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
    (fun _ _ => eqToIso (ShiftedDotted.eq_of_obj_eq rfl hs.symm))
    fun i j _ x y =>
      ((congrArg (· ≫ _) (show (((TangleKom.single (k := k) O 0 q₀).shift h q).1.d i j x y) = 0
        from (ShiftedDotted.shiftBy k n q).map_zero _ _)).trans Limits.zero_comp).trans
          Limits.comp_zero.symm

/-- The dot at a point of one shifted smoothing is the dot on it. -/
theorem singleShiftIso_dot (O : Smoothing n) (x₀ : Fin n) (h q q₀ : ℤ) {s : ℤ}
    (hs : s = q₀ + q) :
    movedDot (TangleKom.single (k := k) O 0 q₀) x₀ h q ≫
        (singleShiftIso O h (q + 2) q₀ (s := s + 2) (by omega)).hom =
      (singleShiftIso O h q q₀ hs).hom ≫
        oneSummandHom (c := ComplexShape.up ℤ) h (smoothingDot O x₀ s) := by
  subst hs
  refine HomologicalComplex.hom_ext _ _ fun r => funext fun x => funext fun y => ?_
  refine (Mat_.comp_apply _ _ _ _).trans (Eq.trans ?_ (Mat_.comp_apply _ _ _ _).symm)
  have hx : r - h = 0 := x.down
  refine (Fintype.sum_eq_single x fun j hj =>
    absurd (Subsingleton.elim (α := PLift (r - h = 0)) j x) hj).trans (Eq.trans ?_
      (Fintype.sum_eq_single (⟨by omega⟩ : PLift (r = h)) fun j hj =>
        absurd (Subsingleton.elim (α := PLift (r = h)) j _) hj).symm)
  obtain rfl : y = (⟨by omega⟩ : PLift (r = h)) := Subsingleton.elim (α := PLift (r = h)) _ _
  have h₀ : (movedDot (TangleKom.single (k := k) O 0 q₀) x₀ h q).f r x x =
      (boundaryDot k x₀ q).app (((TangleKom.single (k := k) O 0 q₀).1.X (r - h)).X x) := by
    refine (congrArg (fun g => (ShiftedDotted.shiftBy k n q).map g ≫ _)
      (Mat_.id_apply_self ((TangleKom.single (k := k) O 0 q₀).1.X (r - h)) x)).trans ?_
    exact (congrArg (· ≫ _) ((ShiftedDotted.shiftBy k n q).map_id _)).trans
      (Category.id_comp _)
  have hu : ∀ {q' s' : ℤ} (_ : s' = q₀ + q') (x' : PLift (r - h = 0)),
      (((TangleKom.single (k := k) O 0 q₀).shift h q').1.X r).X x' = ShiftedDotted.of k O s' :=
    fun e _ => ShiftedDotted.eq_of_obj_eq rfl e.symm
  let φ : PLift (r - h = 0) ≃ PLift (r = h) :=
    { toFun := fun x => ⟨by have := x.down; omega⟩
      invFun := fun x => ⟨by have := x.down; omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h₁ : ∀ {q' s' : ℤ} (e : s' = q₀ + q') (x' : PLift (r - h = 0)),
      (singleShiftIso (k := k) O h q' q₀ e).hom.f r x' (φ x') = eqToHom (hu e x') :=
    fun {q' s'} e x' => matIsoOfEquiv_hom_apply (A := ShiftedDotted k n)
      (M := ((TangleKom.single (k := k) O 0 q₀).shift h q').1.X r)
      (N := (TangleKom.single (k := k) O h s').1.X r) φ (fun x'' => eqToIso (hu e x'')) x'
  refine (congrArg₂ (· ≫ ·) h₀ (h₁ _ x)).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ _) (h₁ _ x)).symm
  exact ShiftedDotted.eqToHom_square _ _ _ _ HEq.rfl

/-- Shifted straight strands, moved, are shifted straight strands. -/
def straightArrowIso (n : ℕ) (h q q₀ : ℤ) {s : ℤ} (hs : s = q₀ + q) :
    komArrow ((shiftedStraightKom k n 0 q₀).shift h q) ≅ strandsArrow k n h s :=
  tangleKomIso (toHtpy.mapIso (singleShiftIso _ h q q₀ hs))

/-- Its dot at a point below is the dot on the strand. -/
theorem shiftDot_straightArrowIso (p : Fin n) (h q q₀ : ℤ) {s : ℤ} (hs : s = q₀ + q) :
    shiftDot (shiftedStraightKom k n 0 q₀) (Fin.castAdd n p) h q ≫
        (straightArrowIso n h (q + 2) q₀ (s := s + 2) (by omega)).hom =
      (straightArrowIso n h q q₀ hs).hom ≫ strandsDot p h s :=
  (toHtpy.map_comp _ _).symm.trans
    ((congrArg toHtpy.map (singleShiftIso_dot _ (Fin.castAdd n p) h q q₀ hs)).trans
      (toHtpy.map_comp _ _))

/-- **Shifts of straight strands add up.** -/
def strandsAddIso (n : ℕ) (h s e : ℤ) {t : ℤ} (ht : t = s + e) :
    strandsArrow k n h t ≅ strandsArrow k n h s ≫ strandsArrow k n 0 e :=
  (belowArrowIso (shiftedStraightKom k n 0 e) h s ≪≫
    straightArrowIso n h s e (ht.trans (add_comm s e))).symm

/-- A dot on strands with added shifts is a dot on the first. -/
theorem strandsDot_strandsAddIso (p : Fin n) (h s e : ℤ) {t : ℤ} (ht : t = s + e) :
    strandsDot (k := k) p h t ≫ (strandsAddIso n h (s + 2) e (t := t + 2) (by omega)).hom =
      (strandsAddIso n h s e ht).hom ≫ strandsDot p h s ▷ strandsArrow k n 0 e := by
  simp only [strandsAddIso, Iso.symm_hom, Iso.trans_inv, Category.assoc]
  rw [Iso.eq_inv_comp, ← reassoc_of%
      (shiftDot_straightArrowIso (k := k) p h s e (ht.trans (add_comm s e))),
    Iso.hom_inv_id_assoc, Iso.comp_inv_eq, Category.assoc, strandsDot_whiskerRight,
    Iso.inv_hom_id_assoc]

/-- On straight strands the dots below and above agree. -/
theorem dotSlides_straight (p : Fin n) (q₀ : ℤ) :
    DotSlides (shiftedStraightKom k n 0 q₀) (Fin.castAdd n p) (boundaryEquiv n n (Sum.inr p)) 1 :=
  dotSlides_ofDiagram (Diagram.id n) 0 q₀ (Sum.inl p)

/-- **Shifts of straight strands add up**, the moving part above. -/
def strandsAddAboveIso (n : ℕ) (h s e : ℤ) {t : ℤ} (ht : t = s + e) :
    strandsArrow k n h t ≅ strandsArrow k n 0 e ≫ strandsArrow k n h s :=
  (aboveArrowIso (shiftedStraightKom k n 0 e) h s ≪≫
    straightArrowIso n h s e (ht.trans (add_comm s e))).symm

/-- A dot on strands with added shifts is a dot on the moving part above. -/
theorem strandsDot_strandsAddAboveIso (p : Fin n) (h s e : ℤ) {t : ℤ} (ht : t = s + e) :
    strandsDot (k := k) p h t ≫ (strandsAddAboveIso n h (s + 2) e (t := t + 2) (by omega)).hom =
      (strandsAddAboveIso n h s e ht).hom ≫ strandsArrow k n 0 e ◁ strandsDot p h s := by
  simp only [strandsAddAboveIso, Iso.symm_hom, Iso.trans_inv, Category.assoc]
  rw [Iso.eq_inv_comp, ← reassoc_of%
      (shiftDot_straightArrowIso (k := k) p h s e (ht.trans (add_comm s e))),
    Iso.hom_inv_id_assoc, Iso.comp_inv_eq, Category.assoc, whiskerLeft_strandsDot,
    Iso.inv_hom_id_assoc, shiftDot, shiftDot, dotSlides_straight p e h s, one_smul]

/-- Shifted straight strands have an inverse for stacking. -/
theorem nonempty_strands_inverse (n : ℕ) (h q : ℤ) :
    Nonempty (((shiftedStraightKom k n h q).stack (shiftedStraightKom k n (-h) (-q))).1 ≅
      (straightKom k n).1) :=
  ⟨belowShiftIso (shiftedStraightKom k n h q) (-h) (-q) ≪≫
    shiftSingleIso (Smoothing.ofDiagram (Diagram.id n)) (-h) (-q) h q ≪≫
      eqToIso (by rw [neg_add_cancel, neg_add_cancel])⟩

/-- **Whiskering with shifted straight strands below is bijective.** -/
theorem bijective_strands_whiskerLeft (h q : ℤ) (P P' : (⟨n⟩ : TangleBicat k) ⟶ ⟨b⟩) :
    Function.Bijective fun η : P ⟶ P' => strandsArrow k n h q ◁ η := by
  obtain ⟨e⟩ := nonempty_strands_inverse (k := k) n h q
  obtain ⟨e'⟩ := nonempty_strands_inverse (k := k) n (-h) (-q)
  rw [neg_neg, neg_neg] at e'
  exact bijective_whiskerLeft _ _ (.ofIso e) (.ofIso e')

/-- **Whiskering with shifted straight strands above is bijective.** -/
theorem bijective_strands_whiskerRight (h q : ℤ) (P P' : (⟨n⟩ : TangleBicat k) ⟶ ⟨b⟩) :
    Function.Bijective fun η : P ⟶ P' => η ▷ strandsArrow k b h q := by
  obtain ⟨e⟩ := nonempty_strands_inverse (k := k) b h q
  obtain ⟨e'⟩ := nonempty_strands_inverse (k := k) b (-h) (-q)
  rw [neg_neg, neg_neg] at e'
  have hmap : ∀ f : P.1 ⟶ P'.1, (toHtpy.map f : P ⟶ P') ▷ strandsArrow k b h q =
      toHtpy.map (stackHom (𝟙 (shiftedStraightKom k b h q).1) f) := fun f =>
    (congrArg (stackClass · _) (classId_eq _)).trans (stackClass_map _ _)
  refine ⟨fun η η' hη => ?_, fun g => ?_⟩
  · obtain ⟨f, rfl⟩ := toHtpy.map_surjective η
    obtain ⟨f', rfl⟩ := toHtpy.map_surjective η'
    exact stackAbove_injective _ _ (.ofIso e') ((hmap f).symm.trans (hη.trans (hmap f')))
  · obtain ⟨f, hf, -⟩ := stackAbove_bijective (X := P) (X' := P') (shiftedStraightKom k b h q)
      (shiftedStraightKom k b (-h) (-q)) (.ofIso e') (.ofIso e) g
    exact ⟨toHtpy.map f, (hmap f).trans hf⟩

variable (k) in
/-- The word of a stage, as an arrow. -/
abbrev wordArrow (n : ℕ) (w : List PlanarPiece) (hw : wordAfter n w = b) :
    (⟨n⟩ : TangleBicat k) ⟶ ⟨b⟩ :=
  komArrow (castTop hw (wordComplex k n w))

/-- **A stage is its word, shifted.** -/
def stageShiftIso : ∀ {b : ℕ} (h q : ℤ) (w : List PlanarPiece) (hw : wordAfter n w = b),
    towerArrow k n [(h, q, w)] hw ≅ komArrow ((castTop hw (wordComplex k n w)).shift h q)
  | _, h, q, [], hw => by
    subst hw
    exact (straightArrowIso n h q 0 (zero_add q).symm).symm
  | _, h, q, a :: w, hw => by
    subst hw
    exact Iso.refl _

/-- **The dot at a boundary point of a stage.** -/
def stageDot (h q : ℤ) (w : List PlanarPiece) (hw : wordAfter n w = b) (x : Fin (n + b)) :
    towerArrow k n [(h, q, w)] hw ⟶ towerArrow k n [(h, q + 2, w)] hw :=
  (stageShiftIso h q w hw).hom ≫ shiftDot (castTop hw (wordComplex k n w)) x h q ≫
    (stageShiftIso h (q + 2) w hw).inv

/-- A stage is shifted strands followed by its word. -/
def stageBelowIso (h q : ℤ) (w : List PlanarPiece) (hw : wordAfter n w = b) :
    towerArrow k n [(h, q, w)] hw ≅ strandsArrow k n h q ≫ wordArrow k n w hw :=
  stageShiftIso h q w hw ≪≫ (belowArrowIso _ h q).symm

/-- A stage is its word followed by shifted strands. -/
def stageAboveIso (h q : ℤ) (w : List PlanarPiece) (hw : wordAfter n w = b) :
    towerArrow k n [(h, q, w)] hw ≅ wordArrow k n w hw ≫ strandsArrow k b h q :=
  stageShiftIso h q w hw ≪≫ (aboveArrowIso _ h q).symm

/-- **A dot below a stage** is on the strands below its word. -/
theorem stageDot_below (h q : ℤ) (w : List PlanarPiece) (hw : wordAfter n w = b) (p : Fin n) :
    stageDot (k := k) h q w hw (Fin.castAdd b p) ≫ (stageBelowIso h (q + 2) w hw).hom =
      (stageBelowIso h q w hw).hom ≫ strandsDot p h q ▷ wordArrow k n w hw := by
  simp only [stageDot, stageBelowIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [Iso.comp_inv_eq, Category.assoc, strandsDot_whiskerRight, Iso.inv_hom_id_assoc]

/-- **A dot above a stage** is on the strands above its word. -/
theorem stageDot_above (h q : ℤ) (w : List PlanarPiece) (hw : wordAfter n w = b) (p : Fin b) :
    stageDot (k := k) h q w hw (boundaryEquiv n b (Sum.inr p)) ≫
        (stageAboveIso h (q + 2) w hw).hom =
      (stageAboveIso h q w hw).hom ≫ wordArrow k n w hw ◁ strandsDot p h q := by
  simp only [stageDot, stageAboveIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [Iso.comp_inv_eq, Category.assoc, whiskerLeft_strandsDot, Iso.inv_hom_id_assoc]

/-- **Points joined by a strand of the word carry the same dot.** -/
theorem stageDot_eq_of_slides (h q : ℤ) {w : List PlanarPiece} {hw : wordAfter n w = b}
    {x y : Fin (n + b)} (hd : DotSlides (castTop hw (wordComplex k n w)) x y 1) :
    stageDot (k := k) h q w hw x = stageDot h q w hw y := by
  rw [stageDot, stageDot, shiftDot, shiftDot, hd h q, one_smul]

/-- **On straight strands the dot is the dotted identity.** -/
theorem stageDot_nil (h q : ℤ) (hn : wordAfter n [] = n) (p : Fin n) :
    stageDot (k := k) h q [] hn (Fin.castAdd n p) =
      blockClass (B := [(h, q, [])]) (B' := [(h, q + 2, [])]) hn hn rfl
        (oneSummandHom h (strandDot k n p q)) := by
  exact (Iso.inv_comp_eq (straightArrowIso n h q 0 (zero_add q).symm)).2
    (shiftDot_straightArrowIso p h q 0 (zero_add q).symm)

end FoamCat

end
