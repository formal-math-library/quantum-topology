import Canon.Published2.DayConvolution.Monoidal
import Canon.Published2.DayConvolution.Yoneda

/-!
# The Yoneda embedding and colimits for the Day convolution monoidal structure

The Yoneda embedding is a monoidal functor for the monoidal structure of Day convolution, and it
takes the braiding of a braided base to the braiding of Day convolution. Tensoring with a linear
presheaf preserves colimits.

## Main results

* `Published2.DayConvolution.yonedaIso`: a Day convolution of representable presheaves is
  representable.
* `Published2.DayConvolution.coreMonoidal`: the Yoneda embedding is a monoidal functor.
* `Published2.DayConvolution.preservesColimitsOfShape_tensorLeft`,
  `Published2.DayConvolution.preservesColimitsOfShape_tensorRight`: tensoring preserves colimits.
-/

universe v u

noncomputable section

namespace Published2.DayConvolution

open CategoryTheory MonoidalCategory Opposite Limits
open CategoryTheory.Linear (LeftModule DayConvolution yonedaModule)

variable {k : Type v} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {F G : LeftModule k C}

/-- Two Day convolutions of the same presheaves are isomorphic. -/
def uniqueIso (d d' : DayConvolution k F G) : d.obj ≅ d'.obj where
  hom := map d d' (𝟙 F) (𝟙 G)
  inv := map d' d (𝟙 F) (𝟙 G)
  hom_inv_id := by rw [map_comp, Category.comp_id, Category.comp_id, map_id]
  inv_hom_id := by rw [map_comp, Category.comp_id, Category.comp_id, map_id]

/-- The isomorphism of two Day convolutions takes products to products. -/
theorem ap_uniqueIso (d d' : DayConvolution k F G) {X Y : C} (f : F.obj.obj (op X))
    (g : G.obj.obj (op Y)) : ap (uniqueIso d d').hom (tmul d f g) = tmul d' f g :=
  ap_map _ _ _ _ _ _

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- A Day convolution of representable presheaves is representable. -/
def yonedaIso {A B : C}
    (d : DayConvolution k ((yonedaModule k C).obj A) ((yonedaModule k C).obj B)) :
    d.obj ≅ (yonedaModule k C).obj (A ⊗ B) :=
  uniqueIso d (ofYoneda A B)

/-- The isomorphism with a representable presheaf takes products to tensor products. -/
theorem ap_yonedaIso {A B X Y : C}
    (d : DayConvolution k ((yonedaModule k C).obj A) ((yonedaModule k C).obj B))
    (a : ((yonedaModule k C).obj A).obj.obj (op X)) (b : ((yonedaModule k C).obj B).obj.obj (op Y)) :
    ap (yonedaIso d).hom (tmul d a b) = ofHom (toHom a ⊗ₘ toHom b) :=
  (ap_uniqueIso _ _ _ _).trans ((isBilinear_tensorHom A B).natTrans_tmul a b)

/-- The isomorphism with a representable presheaf is natural. -/
theorem map_yonedaIso {A A' B B' : C} (a : A ⟶ A') (b : B ⟶ B')
    (d : DayConvolution k ((yonedaModule k C).obj A) ((yonedaModule k C).obj B))
    (d' : DayConvolution k ((yonedaModule k C).obj A') ((yonedaModule k C).obj B')) :
    map d d' ((yonedaModule k C).map a) ((yonedaModule k C).map b) ≫ (yonedaIso d').hom =
      (yonedaIso d).hom ≫ (yonedaModule k C).map (a ⊗ₘ b) :=
  hom_ext d fun X Y f g => by
    rw [ap_comp, ap_map, ap_yonedaIso, ap_comp, ap_yonedaIso]
    exact congrArg ofHom (tensorHom_comp_tensorHom _ _ _ _).symm

/-- On representable presheaves the associator is the image of the associator of the base. -/
theorem associator_yonedaIso {A B D : C}
    (d : DayConvolution k ((yonedaModule k C).obj A) ((yonedaModule k C).obj B))
    (e : DayConvolution k d.obj ((yonedaModule k C).obj D))
    (e₁ : DayConvolution k ((yonedaModule k C).obj (A ⊗ B)) ((yonedaModule k C).obj D))
    (d' : DayConvolution k ((yonedaModule k C).obj B) ((yonedaModule k C).obj D))
    (e' : DayConvolution k ((yonedaModule k C).obj A) d'.obj)
    (e₂ : DayConvolution k ((yonedaModule k C).obj A) ((yonedaModule k C).obj (B ⊗ D))) :
    map e e₁ (yonedaIso d).hom (𝟙 _) ≫ (yonedaIso e₁).hom ≫ (yonedaModule k C).map (α_ A B D).hom =
      (associator d e d' e').hom ≫ map e' e₂ (𝟙 _) (yonedaIso d').hom ≫ (yonedaIso e₂).hom :=
  hom_ext_left d e fun X Y Z f g h => by
    rw [ap_comp, ap_map, ap_yonedaIso, ap_comp, ap_yonedaIso, ap_comp, ap_associator, ap_res, ap_comp,
      ap_map, ap_yonedaIso, ap_yonedaIso]
    exact congrArg ofHom (MonoidalCategory.associator_naturality (toHom f) (toHom g) (toHom h))

/-- On representable presheaves the left unitor is the image of the left unitor of the base. -/
theorem leftUnitor_yonedaIso {A : C}
    (d : DayConvolution k ((yonedaModule k C).obj (𝟙_ C)) ((yonedaModule k C).obj A)) :
    (leftUnitor d).hom = (yonedaIso d).hom ≫ (yonedaModule k C).map (λ_ A).hom :=
  hom_ext d fun X Y u f => by
    rw [ap_leftUnitor, ap_comp, ap_yonedaIso]
    refine congrArg ofHom ?_
    change (toHom u ▷ Y ≫ (λ_ Y).hom) ≫ toHom f = (toHom u ⊗ₘ toHom f) ≫ (λ_ A).hom
    simp [tensorHom_def]

/-- On representable presheaves the right unitor is the image of the right unitor of the base. -/
theorem rightUnitor_yonedaIso {A : C}
    (d : DayConvolution k ((yonedaModule k C).obj A) ((yonedaModule k C).obj (𝟙_ C))) :
    (rightUnitor d).hom = (yonedaIso d).hom ≫ (yonedaModule k C).map (ρ_ A).hom :=
  hom_ext d fun X Y f u => by
    rw [ap_rightUnitor, ap_comp, ap_yonedaIso]
    refine congrArg ofHom ?_
    change (X ◁ toHom u ≫ (ρ_ X).hom) ≫ toHom f = (toHom f ⊗ₘ toHom u) ≫ (ρ_ A).hom
    simp [tensorHom_def']

/-- On representable presheaves the braiding is the image of the braiding of the base. -/
theorem braiding_yonedaIso [BraidedCategory C] {A B : C}
    (d : DayConvolution k ((yonedaModule k C).obj A) ((yonedaModule k C).obj B))
    (d' : DayConvolution k ((yonedaModule k C).obj B) ((yonedaModule k C).obj A)) :
    (braiding d d').hom ≫ (yonedaIso d').hom =
      (yonedaIso d).hom ≫ (yonedaModule k C).map (β_ A B).hom :=
  hom_ext d fun X Y f g => by
    rw [ap_comp, ap_braiding, ap_res, ap_yonedaIso, ap_comp, ap_yonedaIso]
    exact congrArg ofHom (BraidedCategory.braiding_naturality _ _).symm

/-- The Yoneda embedding is a monoidal functor. -/
def coreMonoidal (d : ∀ F G : LeftModule k C, DayConvolution k F G) :
    letI := monoidalCategory d
    (yonedaModule k C).CoreMonoidal :=
  letI := monoidalCategory d
  { εIso := Iso.refl _
    μIso := fun A B => yonedaIso (d _ _)
    μIso_hom_natural_left := fun f A => by
      have h := map_yonedaIso (k := k) f (𝟙 A) (d _ _) (d _ _)
      rw [tensorHom_id, (yonedaModule k C).map_id] at h
      exact h
    μIso_hom_natural_right := fun A f => by
      have h := map_yonedaIso (k := k) (𝟙 A) f (d _ _) (d _ _)
      rw [id_tensorHom, (yonedaModule k C).map_id] at h
      exact h
    associativity := fun A B D => associator_yonedaIso _ _ _ _ _ _
    left_unitality := fun A => (leftUnitor_yonedaIso _).trans (by
      rw [Iso.refl_hom, id_whiskerRight, Category.id_comp])
    right_unitality := fun A => (rightUnitor_yonedaIso _).trans (by
      rw [Iso.refl_hom, whiskerLeft_id, Category.id_comp]) }

section Colimits

variable {J : Type*} [Category* J] {K : J ⥤ LeftModule k C} {c : Cocone K} {P : LeftModule k C}

/-- The morphism out of the colimit of the second factors that the morphisms out of the convolutions
give for a fixed element of the first factor. -/
def descLeft (hc : IsColimit c) (d : ∀ G, DayConvolution k F G) (s : ∀ j, (d (K.obj j)).obj ⟶ P)
    (hs : ∀ {i j : J} (u : i ⟶ j), map (d _) (d _) (𝟙 F) (K.map u) ≫ s j = s i) {X : C}
    (f : F.obj.obj (op X)) : c.pt ⟶ shiftLeft P X :=
  hc.desc
    { pt := shiftLeft P X
      ι :=
        { app := fun j => mulLeft (d (K.obj j)) f ≫ shiftLeftMap (s j) X
          naturality := fun i j u => ap_ext fun _ g =>
            (congrArg (ap (s j)) (ap_map (d _) (d _) (𝟙 F) (K.map u) f g)).symm.trans
              (congrArg (fun a => ap a (tmul (d (K.obj i)) f g)) (hs u)) } }

/-- The value of the morphism out of the colimit on the elements that come from the diagram. -/
theorem ap_descLeft (hc : IsColimit c) (d : ∀ G, DayConvolution k F G)
    (s : ∀ j, (d (K.obj j)).obj ⟶ P)
    (hs : ∀ {i j : J} (u : i ⟶ j), map (d _) (d _) (𝟙 F) (K.map u) ≫ s j = s i) {X Y : C}
    (f : F.obj.obj (op X)) (j : J) (g : (K.obj j).obj.obj (op Y)) :
    (ap (descLeft hc d s hs f) (ap (c.ι.app j) g) : (shiftLeft P X).obj.obj (op Y)) =
      ap (s j) (tmul (d (K.obj j)) f g) :=
  congrArg (fun a => ap a g) (hc.fac _ j)

/-- The morphisms out of the colimit form a bilinear family. -/
theorem isBilinear_descLeft (hc : IsColimit c) (d : ∀ G, DayConvolution k F G)
    (s : ∀ j, (d (K.obj j)).obj ⟶ P)
    (hs : ∀ {i j : J} (u : i ⟶ j), map (d _) (d _) (𝟙 F) (K.map u) ≫ s j = s i) :
    IsBilinear (F := F) (G := c.pt) (P := P) fun X Y f g =>
      (ap (descLeft hc d s hs f) g : (shiftLeft P X).obj.obj (op Y)) := by
  refine .of (fun {X Y} f f' g => ?_) (fun {X Y} r f g => ?_) (fun _ _ _ => map_add _ _ _) (fun _ _ _ => map_smul _ _ _) (fun {X X' Y Y'} x y f g => ?_)
  · have : descLeft hc d s hs (f + f') = ObjectProperty.homMk
        ((descLeft hc d s hs f).hom + (descLeft hc d s hs f').hom) :=
      hc.hom_ext fun j => ap_ext fun Y g => by
        refine (ap_descLeft hc d s hs (f + f') j g).trans ?_
        rw [add_tmul, map_add]
        exact congrArg₂ (· + ·) (ap_descLeft hc d s hs f j g).symm
          (ap_descLeft hc d s hs f' j g).symm
    rw [this]
    rfl
  · have : descLeft hc d s hs (r • f) = ObjectProperty.homMk (r • (descLeft hc d s hs f).hom) :=
      hc.hom_ext fun j => ap_ext fun Y g => by
        refine (ap_descLeft hc d s hs (r • f) j g).trans ?_
        rw [smul_tmul, map_smul]
        exact congrArg (r • ·) (ap_descLeft hc d s hs f j g).symm
    rw [this]
    rfl
  · have : descLeft hc d s hs (res F x f) = descLeft hc d s hs f ≫ shiftLeftRes P x :=
      hc.hom_ext fun j => ap_ext fun Y g => by
        refine (ap_descLeft hc d s hs (res F x f) j g).trans ?_
        rw [tmul_res_left, ap_res]
        exact congrArg (res P (x ▷ Y)) (ap_descLeft hc d s hs f j g).symm
    rw [this, tensorHom_def]
    exact (congrArg (res P (x ▷ Y')) (ap_res (descLeft hc d s hs f) y g)).trans
      (res_comp P (x ▷ Y') (X ◁ y) _).symm

/-- Tensoring with a presheaf on the left preserves colimits. -/
theorem preservesColimitsOfShape_tensorLeft (d : ∀ F G : LeftModule k C, DayConvolution k F G)
    (F : LeftModule k C) :
    letI := monoidalCategory d
    PreservesColimitsOfShape J (tensorLeft F) :=
  letI := monoidalCategory d
  ⟨fun {K} => ⟨fun {c} hc => ⟨
    { desc := fun s => lift (d F c.pt) _ (isBilinear_descLeft hc (d F) (fun j => s.ι.app j)
        fun u => s.w u)
      fac := fun s j => hom_ext (d _ _) fun X Y f g =>
        (congrArg (ap _) (ap_map _ (d F c.pt) (𝟙 F) (c.ι.app j) f g)).trans
          ((lift_tmul _ _ _ _).trans (ap_descLeft hc (d F) _ _ f j g))
      uniq := fun s m hm => hom_ext (d _ _) fun X Y f g => by
        refine Eq.trans ?_ (lift_tmul _ _ _ _).symm
        have : mulLeft (d F c.pt) f ≫ shiftLeftMap m X =
            descLeft hc (d F) (fun j => s.ι.app j) (fun u => s.w u) f :=
          hc.hom_ext fun j => ap_ext fun Y g => by
            refine Eq.trans ?_ (ap_descLeft hc (d F) _ _ f j g).symm
            refine (congrArg (ap m) (ap_map (d _ _) (d _ _) (𝟙 F) (c.ι.app j) f g)).symm.trans ?_
            exact congrArg (fun a => ap a (tmul (d F (K.obj j)) f g)) (hm j)
        exact congrArg (fun a => ap a g) this }⟩⟩⟩

/-- The morphism out of the colimit of the first factors that the morphisms out of the convolutions
give for a fixed element of the second factor. -/
def descRight (hc : IsColimit c) (d : ∀ F, DayConvolution k F G) (s : ∀ j, (d (K.obj j)).obj ⟶ P)
    (hs : ∀ {i j : J} (u : i ⟶ j), map (d _) (d _) (K.map u) (𝟙 G) ≫ s j = s i) {Y : C}
    (g : G.obj.obj (op Y)) : c.pt ⟶ shiftRight P Y :=
  hc.desc
    { pt := shiftRight P Y
      ι :=
        { app := fun j => mulRight (d (K.obj j)) g ≫ shiftRightMap (s j) Y
          naturality := fun i j u => ap_ext fun _ f =>
            (congrArg (ap (s j)) (ap_map (d _) (d _) (K.map u) (𝟙 G) f g)).symm.trans
              (congrArg (fun a => ap a (tmul (d (K.obj i)) f g)) (hs u)) } }

/-- The value of the morphism out of the colimit on the elements that come from the diagram. -/
theorem ap_descRight (hc : IsColimit c) (d : ∀ F, DayConvolution k F G)
    (s : ∀ j, (d (K.obj j)).obj ⟶ P)
    (hs : ∀ {i j : J} (u : i ⟶ j), map (d _) (d _) (K.map u) (𝟙 G) ≫ s j = s i) {X Y : C}
    (g : G.obj.obj (op Y)) (j : J) (f : (K.obj j).obj.obj (op X)) :
    (ap (descRight hc d s hs g) (ap (c.ι.app j) f) : (shiftRight P Y).obj.obj (op X)) =
      ap (s j) (tmul (d (K.obj j)) f g) :=
  congrArg (fun a => ap a f) (hc.fac _ j)

/-- The morphisms out of the colimit form a bilinear family. -/
theorem isBilinear_descRight (hc : IsColimit c) (d : ∀ F, DayConvolution k F G)
    (s : ∀ j, (d (K.obj j)).obj ⟶ P)
    (hs : ∀ {i j : J} (u : i ⟶ j), map (d _) (d _) (K.map u) (𝟙 G) ≫ s j = s i) :
    IsBilinear (F := c.pt) (G := G) (P := P) fun X Y f g =>
      (ap (descRight hc d s hs g) f : (shiftRight P Y).obj.obj (op X)) := by
  refine .of (fun _ _ _ => map_add _ _ _) (fun _ _ _ => map_smul _ _ _) (fun {X Y} f g g' => ?_) (fun {X Y} r f g => ?_) (fun {X X' Y Y'} x y f g => ?_)
  · have : descRight hc d s hs (g + g') = ObjectProperty.homMk
        ((descRight hc d s hs g).hom + (descRight hc d s hs g').hom) :=
      hc.hom_ext fun j => ap_ext fun X f => by
        refine (ap_descRight hc d s hs (g + g') j f).trans ?_
        rw [tmul_add, map_add]
        exact congrArg₂ (· + ·) (ap_descRight hc d s hs g j f).symm
          (ap_descRight hc d s hs g' j f).symm
    rw [this]
    rfl
  · have : descRight hc d s hs (r • g) = ObjectProperty.homMk (r • (descRight hc d s hs g).hom) :=
      hc.hom_ext fun j => ap_ext fun X f => by
        refine (ap_descRight hc d s hs (r • g) j f).trans ?_
        rw [tmul_smul, map_smul]
        exact congrArg (r • ·) (ap_descRight hc d s hs g j f).symm
    rw [this]
    rfl
  · have : descRight hc d s hs (res G y g) = descRight hc d s hs g ≫ shiftRightRes P y :=
      hc.hom_ext fun j => ap_ext fun X f => by
        refine (ap_descRight hc d s hs (res G y g) j f).trans ?_
        rw [tmul_res_right, ap_res]
        exact congrArg (res P (X ◁ y)) (ap_descRight hc d s hs g j f).symm
    rw [this, tensorHom_def']
    exact (congrArg (res P (X' ◁ y)) (ap_res (descRight hc d s hs g) x f)).trans
      (res_comp P (X' ◁ y) (x ▷ Y) _).symm

/-- Tensoring with a presheaf on the right preserves colimits. -/
theorem preservesColimitsOfShape_tensorRight (d : ∀ F G : LeftModule k C, DayConvolution k F G)
    (G : LeftModule k C) :
    letI := monoidalCategory d
    PreservesColimitsOfShape J (tensorRight G) :=
  letI := monoidalCategory d
  ⟨fun {K} => ⟨fun {c} hc => ⟨
    { desc := fun s => lift (d c.pt G) _ (isBilinear_descRight hc (fun F => d F G)
        (fun j => s.ι.app j) fun u => s.w u)
      fac := fun s j => hom_ext (d _ _) fun X Y f g =>
        (congrArg (ap _) (ap_map _ (d c.pt G) (c.ι.app j) (𝟙 G) f g)).trans
          ((lift_tmul _ _ _ _).trans (ap_descRight hc (fun F => d F G) _ _ g j f))
      uniq := fun s m hm => hom_ext (d _ _) fun X Y f g => by
        refine Eq.trans ?_ (lift_tmul _ _ _ _).symm
        have : mulRight (d c.pt G) g ≫ shiftRightMap m Y =
            descRight hc (fun F => d F G) (fun j => s.ι.app j) (fun u => s.w u) g :=
          hc.hom_ext fun j => ap_ext fun X f => by
            refine Eq.trans ?_ (ap_descRight hc (fun F => d F G) _ _ g j f).symm
            refine (congrArg (ap m) (ap_map (d _ _) (d _ _) (c.ι.app j) (𝟙 G) f g)).symm.trans ?_
            exact congrArg (fun a => ap a (tmul (d (K.obj j) G) f g)) (hm j)
        exact congrArg (fun a => ap a f) this }⟩⟩⟩

end Colimits

end Published2.DayConvolution
