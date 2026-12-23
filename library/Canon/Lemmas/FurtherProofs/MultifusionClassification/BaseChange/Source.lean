/-
Base change cones are determined by their sources.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Completed
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Centre
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Cone
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Words
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Zigzag

/-!
# Base change cones are determined by their sources

A multifusion 2-category with centre `E` has a cone of completed base changes along the super fibre
functors of a free model of the spectrum of `E`.  An arbitrary cone is compared with that of its
source by its completed products with deloopings of `sVect`.

## Main definitions

* `FurtherProofs.MultifusionClassification.baseChangeFunctor`: the cones of completed base
  changes.
* `FurtherProofs.MultifusionClassification.thickenedConeFunctor`: the completed products of cones.

## Main result

* `FurtherProofs.MultifusionClassification.isWeakEquivalence_sourceFunctor`: **the nerve of the
  category of base change cones is weakly equivalent to that of multifusion 2-categories with centre
  `E`.**
-/

universe u

open CategoryTheory HigherFusion TensorCat HigherCat

namespace FurtherProofs.MultifusionClassification

open RelativeProduct

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {E : Type (u + 1)} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [SymmetricCategory E] [IsMultifusion k E]
  {P : FreeModel k E} {V : P.Obj ⥤ CentralCat.{u, u} k (Fin 1) (SuperVec k).1}
  (hV : ∀ p, IsDelooping (V.obj p))
  (hP : ∀ p, V.map (P.parity.app p) = (CentralCat.twist (parity k)).app (V.obj p))

/-! ### The cones of completed base changes -/

/-- The completed base changes of a multifusion 2-category along the super fibre functors of a free
model of the spectrum. -/
noncomputable def baseChanges (C : Centred k E) : P.Obj ⥤ SuperMultifusion k where
  obj p := ⟨extension C.toCentralCat (P.fiber.obj p) (V.obj p),
    isMultifusion_extension C.isMultifusion (hV p),
    (isBaseChange_extensionLeg (hV p)).isEquivalence_lift _ C.isMultifusion
      C.isEquivalence_lift (isMultifusion_extension C.isMultifusion (hV p))⟩
  map {p q} f := ⟨extensionMap (𝟙 _) (P.fiber.map f) (V.map f),
    isWeakEquivalence_extensionMap C.isMultifusion (hV p) (hV q)
      (LinearGrayCat.Functor.isWeakEquivalence_id _) _ _⟩
  map_id p := Subtype.ext (by
    rw [P.fiber.map_id, V.map_id]
    exact extensionMap_id _ _ _)
  map_comp f g := Subtype.ext (by
    rw [P.fiber.map_comp, V.map_comp]
    exact (congrArg (extensionMap · (P.fiber.map f ≫ P.fiber.map g) (V.map f ≫ V.map g))
      (Category.comp_id (𝟙 C.toCentralCat)).symm).trans (extensionMap_comp _ _ _ _ _ _))

/-- The cone of completed base changes. -/
noncomputable def baseChangeCone (C : Centred k E) : BaseChangeCone P where
  source := C
  target := baseChanges hV C
  map_parity p := Subtype.ext ((congrArg₂ (extensionMap (𝟙 C.toCentralCat)) (P.fiber_parity p)
    (hP p)).trans (extensionMap_parity _ _ _))
  leg p := extensionLeg C.toCentralCat (P.fiber.obj p) (V.obj p)
  leg_map f := (extensionLeg_naturality (𝟙 C.toCentralCat) (P.fiber.map f) (V.map f)).trans
    (Category.id_comp _)
  isBaseChange p := isBaseChange_extensionLeg (hV p)

/-- The cones of completed base changes are functorial. -/
noncomputable def baseChangeFunctor : Centred k E ⥤ BaseChangeCone P where
  obj := baseChangeCone hV hP
  map {C C'} Φ :=
    { source := Φ
      target :=
        { app := fun p => ⟨extensionMap Φ.1 (𝟙 (P.fiber.obj p)) (𝟙 (V.obj p)),
            isWeakEquivalence_extensionMap C.isMultifusion (hV p) (hV p) Φ.2 _ _⟩
          naturality := fun p q f => Subtype.ext (by
            refine (extensionMap_comp (𝟙 C.toCentralCat) Φ.1 (P.fiber.map f) (𝟙 _) (V.map f)
              (𝟙 _)).symm.trans (Eq.trans ?_ (extensionMap_comp Φ.1 (𝟙 C'.toCentralCat) (𝟙 _)
                (P.fiber.map f) (𝟙 _) (V.map f)))
            simp only [Category.comp_id, Category.id_comp]) }
      leg_comp := fun p => (congrArg (_ ≫ ·) (comp_restrictAlong_id _).symm).trans
        (extensionLeg_naturality Φ.1 (𝟙 (P.fiber.obj p)) (𝟙 (V.obj p))) }
  map_id C := BaseChangeCone.Hom.ext rfl (NatTrans.ext (funext fun p => Subtype.ext
    (extensionMap_id _ _ _)))
  map_comp Φ Ψ := BaseChangeCone.Hom.ext (@rfl _ (Φ ≫ Ψ)) (NatTrans.ext (funext fun p => Subtype.ext
    ((congrArg₂ (extensionMap (Φ.1 ≫ Ψ.1)) (Category.comp_id (𝟙 (P.fiber.obj p))).symm
      (Category.comp_id (𝟙 (V.obj p))).symm).trans (extensionMap_comp Φ.1 Ψ.1 _ _ _ _))))

/-! ### The completed products of cones -/

/-- The completed products of a family. -/
noncomputable def thickened (D : P.Obj ⥤ SuperMultifusion k) : P.Obj ⥤ SuperMultifusion k where
  obj p := ⟨thickening (D.obj p).toCentralCat (V.obj p),
    isMultifusion_thickening (D.obj p).isMultifusion (hV p),
    isEquivalence_lift_thickening (D.obj p).isMultifusion (D.obj p).isEquivalence_lift (hV p)⟩
  map {p q} f := ⟨thickeningMap (D.map f).1 (V.map f), isWeakEquivalence_thickeningMap
    (D.obj p).isMultifusion (D.obj q).isMultifusion (hV p) (hV q) (D.map f).2 (V.map f)⟩
  map_id p := Subtype.ext (by
    rw [D.map_id, V.map_id]
    exact thickeningMap_id _ _)
  map_comp f g := Subtype.ext (by
    rw [D.map_comp, V.map_comp]
    exact thickeningMap_comp (D.map f).1 (D.map g).1 (V.map f) (V.map g))

/-- The completed product of a cone. -/
noncomputable def thickenedCone (X : BaseChangeCone P) : BaseChangeCone P where
  source := X.source
  target := thickened hV X.target
  map_parity p := Subtype.ext ((congrArg₂ thickeningMap (congrArg Subtype.val (X.map_parity p))
    (hP p)).trans (thickeningMap_parity _ _))
  leg p := X.leg p ≫ restrictHom (P.fiber.obj p).functor
    (thickeningLeg (X.target.obj p).toCentralCat (V.obj p))
  leg_map f := (square_comp_restrictHom (P.fiber.map f) ((X.leg_map f).trans
    (Category.id_comp _).symm) (thickeningLeg_naturality (X.target.map f).1 (V.map f))).trans
      (Category.id_comp _)
  isBaseChange p := (X.isBaseChange p).comp
    (isWeakEquivalence_thickeningLeg (X.target.obj p).isMultifusion (hV p))

/-- The completed products of cones are functorial. -/
noncomputable def thickenedConeFunctor : BaseChangeCone P ⥤ BaseChangeCone P where
  obj := thickenedCone hV hP
  map {X X'} Φ :=
    { source := Φ.source
      target :=
        { app := fun p => ⟨thickeningMap (Φ.target.app p).1 (𝟙 (V.obj p)),
            isWeakEquivalence_thickeningMap (X.target.obj p).isMultifusion
              (X'.target.obj p).isMultifusion (hV p) (hV p) (Φ.target.app p).2 _⟩
          naturality := fun p q f => Subtype.ext (by
            refine (thickeningMap_comp (X.target.map f).1 (Φ.target.app q).1 (V.map f)
              (𝟙 _)).symm.trans (Eq.trans ?_ (thickeningMap_comp (Φ.target.app p).1
                (X'.target.map f).1 (𝟙 _) (V.map f)))
            rw [Category.comp_id, Category.id_comp]
            exact congrArg (thickeningMap · (V.map f)) (congrArg Subtype.val
              (Φ.target.naturality f))) }
      leg_comp := fun p => (congrArg (_ ≫ ·) (comp_restrictAlong_id _).symm).trans
        (square_comp_restrictHom (𝟙 (P.fiber.obj p)) ((congrArg (_ ≫ ·)
          (comp_restrictAlong_id _)).trans (Φ.leg_comp p))
            (thickeningLeg_naturality (Φ.target.app p).1 (𝟙 (V.obj p)))) }
  map_id C := BaseChangeCone.Hom.ext rfl (NatTrans.ext (funext fun p => Subtype.ext
    (thickeningMap_id _ _)))
  map_comp Φ Ψ := BaseChangeCone.Hom.ext (@rfl _ (Φ.source ≫ Ψ.source)) (NatTrans.ext (funext
    fun p => Subtype.ext ((congrArg (thickeningMap ((Φ.target.app p).1 ≫ (Ψ.target.app p).1))
      (Category.comp_id (𝟙 (V.obj p))).symm).trans (thickeningMap_comp _ _ _ _))))

/-- A cone maps to its completed product. -/
noncomputable def toThickened : 𝟭 (BaseChangeCone P) ⟶ thickenedConeFunctor hV hP where
  app X :=
    { source := 𝟙 X.source
      target :=
        { app := fun p => ⟨thickeningLeg (X.target.obj p).toCentralCat (V.obj p),
            isWeakEquivalence_thickeningLeg (X.target.obj p).isMultifusion (hV p)⟩
          naturality := fun _ _ f => Subtype.ext
            (thickeningLeg_naturality (X.target.map f).1 (V.map f)).symm }
      leg_comp := fun _ => (Category.id_comp _).symm }
  naturality _ _ Φ := BaseChangeCone.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    (NatTrans.ext (funext fun p => Subtype.ext
      (thickeningLeg_naturality (Φ.target.app p).1 (𝟙 (V.obj p))).symm))

/-- The cone of completed base changes of the source of a cone maps to its completed product. -/
noncomputable def baseChangesToThickened :
    BaseChangeCone.sourceFunctor P ⋙ baseChangeFunctor hV hP ⟶ thickenedConeFunctor hV hP where
  app X :=
    { source := 𝟙 X.source
      target :=
        { app := fun p => ⟨compareLeg (X.leg p) (V.obj p),
            IsBaseChange.isWeakEquivalence_comparison (isMultifusion_extension
              X.source.isMultifusion (hV p)) (isBaseChange_extensionLeg (t := P.fiber.obj p)
                (hV p)) (extensionLeg_compareLeg (X.leg p) (V.obj p) ▸ (X.isBaseChange p).comp
                  (isWeakEquivalence_thickeningLeg (X.target.obj p).isMultifusion (hV p)))⟩
          naturality := fun _ _ f => Subtype.ext (compareLeg_naturality (P.fiber.map f) (𝟙 _)
            (X.target.map f).1 (V.map f) ((X.leg_map f).trans (Category.id_comp _).symm)) }
      leg_comp := fun _ => (extensionLeg_compareLeg _ _).trans (Category.id_comp _).symm }
  naturality X _ Φ := BaseChangeCone.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    (NatTrans.ext (funext fun p => Subtype.ext (compareLeg_naturality (𝟙 _) Φ.source.1
      (Φ.target.app p).1 (𝟙 (V.obj p)) ((congrArg (X.leg p ≫ ·) (comp_restrictAlong_id _)).trans
        (Φ.leg_comp p)))))

/-! ### The result -/

omit hV hP in
/-- **Base change cones are determined by their sources.** -/
theorem isWeakEquivalence_sourceFunctor (P : FreeModel k E) :
    IsWeakEquivalence (nerveMap (BaseChangeCone.sourceFunctor P)) := by
  obtain ⟨V, hP, h⟩ := exists_words P
  have hV (p : P.Obj) : IsDelooping (V.obj p) :=
    ⟨fun i j => by
      obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim j 0
      exact (h p).1, fun i => by
      obtain rfl := Subsingleton.elim i 0
      exact (h p).2⟩
  exact isWeakEquivalence_nerveMap_of_zigzag _ (baseChangeFunctor hV hP)
    ((Zigzag.of_hom (baseChangesToThickened hV hP)).trans (Zigzag.of_inv (toThickened hV hP)))
    (Zigzag.of_hom (𝟙 (𝟭 (Centred k E))))

end FurtherProofs.MultifusionClassification
