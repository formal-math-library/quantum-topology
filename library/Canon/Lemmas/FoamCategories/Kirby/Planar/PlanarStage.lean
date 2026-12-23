/-
Stages of planar words as one shifted smoothing.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.CircledWords
import Canon.Lemmas.FoamCategories.Kirby.Windows.StageShift

/-!
# Planar stages

The bracket of a word without crossings is one smoothing up to homotopy.  With one such
equivalence fixed for each word, a stage is that smoothing with the shifts of the stage, and the
dot at a boundary point of the stage is exactly the dot on the smoothing.

## Main definitions

* `FoamCat.IsPlanarWord`: a word without crossings between two numbers of points.
* `FoamCat.shiftHom`: a chain map, shifted.
* `FoamCat.planarSmoothing`, `FoamCat.planarStageIso`: a stage as one smoothing.

## Main results

* `FoamCat.hasSmoothing_planarSmoothing`: its diagram and circles.
* `FoamCat.stageDot_planarStageIso`: its dots.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

/-- The word has no crossings and goes from `n` points to `b`. -/
structure IsPlanarWord (n b : ℕ) (w : List PlanarPiece) : Prop where
  fits : Fits n w
  crossings : wordCrossings w = 0
  after : wordAfter n w = b

variable {k : Type} [CommRing k] {m n b : ℕ}

/-! ### Shifted chain maps -/

/-- A chain map, shifted. -/
def shiftHom {X Y : TangleKom k m} (f : X.1 ⟶ Y.1) (h q : ℤ) :
    (X.shift h q).1 ⟶ (Y.shift h q).1 where
  f r := (ShiftedDotted.shiftBy k m q).mapMat_.map (f.f (r - h))
  comm' r s _ := (Functor.map_comp _ _ _).symm.trans
    ((congrArg _ (f.comm (r - h) (s - h))).trans (Functor.map_comp _ _ _))

/-- Shifting respects composites. -/
theorem shiftHom_comp {X Y Z : TangleKom k m} (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1) (h q : ℤ) :
    shiftHom (f ≫ g) h q = shiftHom f h q ≫ shiftHom g h q :=
  HomologicalComplex.hom_ext _ _ fun _ => (ShiftedDotted.shiftBy k m q).mapMat_.map_comp _ _

/-- Shifting respects identities. -/
theorem shiftHom_id (X : TangleKom k m) (h q : ℤ) : shiftHom (𝟙 X.1) h q = 𝟙 _ :=
  HomologicalComplex.hom_ext _ _ fun _ => (ShiftedDotted.shiftBy k m q).mapMat_.map_id _

/-- The dot at a boundary point passes every shifted chain map. -/
theorem movedDot_shiftHom {X Y : TangleKom k m} (f : X.1 ⟶ Y.1) (x : Fin m) (h q : ℤ) :
    movedDot X x h q ≫ shiftHom f h (q + 2) = shiftHom f h q ≫ movedDot Y x h q :=
  HomologicalComplex.hom_ext _ _ fun _ => ((matNatTrans (boundaryDot k x q)).naturality _).symm

/-- Shifting respects homotopy. -/
theorem map_shiftHom_congr {X Y : TangleKom k m} {f g : X.1 ⟶ Y.1} (t : Homotopy f g) (h q : ℤ) :
    toHtpy.map (shiftHom f h q) = toHtpy.map (shiftHom g h q) := by
  let Φ := (ShiftedDotted.shiftBy k m q).mapMat_
  have : Φ.Additive := additive_mapMat _
  let H : ∀ p p', (X.shift h q).1.X p ⟶ (Y.shift h q).1.X p' :=
    fun p p' => Φ.map (t.hom (p - h) (p' - h))
  refine HomotopyCategory.eq_of_homotopy _ _
    { hom := H
      zero := fun p p' hp => by
        change Φ.map _ = _
        rw [t.zero _ _ fun hr => hp ?_]
        · exact Φ.map_zero _ _
        · simp only [ComplexShape.up_Rel] at hr ⊢
          omega
      comm := fun p => ?_ }
  have e := t.comm (p - h)
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (p - h) (p + 1 - h) by simp; omega),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (p - 1 - h) (p - h) by simp; omega)] at e
  refine (congrArg Φ.map e).trans ?_
  rw [Φ.map_add, Φ.map_add, Φ.map_comp, Φ.map_comp,
    dNext_eq H (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl),
    prevD_eq H (show (ComplexShape.up ℤ).Rel (p - 1) p from sub_add_cancel p 1)]
  rfl

/-- A shifted homotopy equivalence, as an isomorphism of classes. -/
def shiftEquivIso {X Y : TangleKom k m} (e : HomotopyEquiv X.1 Y.1) (h q : ℤ) :
    toHtpy.obj (X.shift h q).1 ≅ toHtpy.obj (Y.shift h q).1 where
  hom := toHtpy.map (shiftHom e.hom h q)
  inv := toHtpy.map (shiftHom e.inv h q)
  hom_inv_id := by
    rw [← Functor.map_comp, ← shiftHom_comp, map_shiftHom_congr e.homotopyHomInvId, shiftHom_id]
    exact toHtpy.map_id _
  inv_hom_id := by
    rw [← Functor.map_comp, ← shiftHom_comp, map_shiftHom_congr e.homotopyInvHomId, shiftHom_id]
    exact toHtpy.map_id _

/-! ### The smoothing of a planar stage -/

variable {w : List PlanarPiece}

/-- A planar word is equivalent to one smoothing. -/
theorem IsPlanarWord.exists_smoothing (hp : IsPlanarWord n b w) :
    ∃ O : Smoothing (n + b), HasSmoothing k n w (O.toDiagram (m := n) (n := b)) O.loopCount ∧
      Nonempty (HomotopyEquiv (castTop hp.after (wordComplex k n w)).1
        (TangleKom.single (k := k) O 0 0).1) := by
  obtain ⟨b', D, l, h⟩ := exists_hasSmoothing_of_planar k hp.fits hp.crossings
  obtain rfl : b' = b := h.wordAfter_eq.symm.trans hp.after
  obtain ⟨hc, O, hO, hl, hX⟩ := h
  refine ⟨O, ⟨hc, O, rfl, rfl, hX⟩, ?_⟩
  obtain ⟨hb, ⟨e⟩⟩ := hX
  obtain ⟨z⟩ := nonempty_shift_zero (TangleKom.single (k := k) O 0 0)
  subst hb
  exact ⟨e.trans (HomotopyEquiv.ofIso z)⟩

variable (k) in
/-- The smoothing of a planar word. -/
def planarSmoothing (hp : IsPlanarWord n b w) : Smoothing (n + b) :=
  (hp.exists_smoothing (k := k)).choose

/-- It has the diagram and the circles of the word. -/
theorem hasSmoothing_planarSmoothing (hp : IsPlanarWord n b w) :
    HasSmoothing k n w ((planarSmoothing k hp).toDiagram (m := n) (n := b))
      (planarSmoothing k hp).loopCount :=
  (hp.exists_smoothing (k := k)).choose_spec.1

variable (k) in
/-- The fixed equivalence of a planar word with its smoothing. -/
def planarEquiv (hp : IsPlanarWord n b w) :
    HomotopyEquiv (castTop hp.after (wordComplex k n w)).1
      (TangleKom.single (k := k) (planarSmoothing k hp) 0 0).1 :=
  (hp.exists_smoothing (k := k)).choose_spec.2.some

variable (k) in
/-- The smoothing with a shift. -/
abbrev planarObj (hp : IsPlanarWord n b w) (q : ℤ) : ShiftedDotted k (n + b) :=
  ShiftedDotted.of k (planarSmoothing k hp) q

/-- **A planar stage is one shifted smoothing.** -/
def planarStageIso (hp : IsPlanarWord n b w) (h q : ℤ) :
    towerArrow k n [(h, q, w)] hp.after ≅ komArrow (summandKom h (planarObj k hp q)) :=
  stageShiftIso h q w hp.after ≪≫
    tangleKomIso (shiftEquivIso (planarEquiv k hp) h q ≪≫
      toHtpy.mapIso (singleShiftIso (planarSmoothing k hp) h q 0 (zero_add q).symm))

/-- **The dot at a point of a planar stage is the dot on the smoothing.** -/
theorem stageDot_planarStageIso (hp : IsPlanarWord n b w) (h q : ℤ) (x : Fin (n + b)) :
    stageDot (k := k) h q w hp.after x ≫ (planarStageIso hp h (q + 2)).hom =
      (planarStageIso hp h q).hom ≫
        toHtpy.map (oneSummandHom h (smoothingDot (planarSmoothing k hp) x q)) := by
  simp only [stageDot, planarStageIso, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
  refine congrArg (_ ≫ ·) ?_
  change toHtpy.map _ ≫ toHtpy.map (shiftHom _ h (q + 2)) ≫ toHtpy.map _ =
    (toHtpy.map (shiftHom _ h q) ≫ toHtpy.map _) ≫ toHtpy.map _
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    ← Category.assoc, movedDot_shiftHom, Category.assoc, Category.assoc]
  exact congrArg (fun u => toHtpy.map (shiftHom _ h q ≫ u))
    (singleShiftIso_dot (planarSmoothing k hp) x h q 0 (zero_add q).symm)

end FoamCat

end
