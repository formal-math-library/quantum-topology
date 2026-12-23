/-
Functors out of the category of morphisms with the feet of two handles.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.Lift

/-!
# Functors out of the category of morphisms with the feet of two handles

Let `F` be a functor from an enlargement `E` to `E'` and `G` one from `E'` to `E''`
(`FurtherNotions.KirbyPlug.Enlargement`).  Feet of one handle in `E'` and feet of another handle in
`E''`, both for the morphisms of `E`, are feet of two handles in `E''`: the composite of `F` and `G`
extends to the morphisms of `E` with the feet of two more handles.

## Main definitions

* `FurtherNotions.KirbyPlug.Enlargement.Map.Feet.IsFresh`: the feet in `E''` are not used in `E'`.
* `FurtherNotions.KirbyPlug.Enlargement.Map.Feet.map`: the feet in `E'`, carried to `E''`.
-/

open CategoryTheory MonoidalCategory

universe w w' w'' v u

noncomputable section

namespace FurtherNotions.KirbyPlug.Enlargement

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {R : Rings θ} {E : Enlargement.{w} R}
  {E' : Enlargement.{w'} R} {E'' : Enlargement.{w''} R}

/-- Strands in a ring are those of the given category. -/
theorem coevaluation_comp_ring (P : E.Obj) :
    η_ P Pᘁ ≫ E.rings.ring P ▷ Pᘁ = incl (η_ P.base P.baseᘁ ≫ R.ring P.base ▷ P.baseᘁ) := by
  change (incl (η_ P.base P.baseᘁ) : 𝟙_ E.Obj ⟶ P ⊗ Pᘁ) ≫ (incl (R.ring P.base) : P ⟶ P) ▷ Pᘁ = _
  rw [incl_whiskerRight]
  exact incl_comp _ _

/-- Strands on the left in the enlargement are strands on the left of a morphism with feet. -/
theorem whiskerLeft_footed (hθ : TensorCat.IsRibbon θ) {X Y Z : (E.footed hθ).Obj} (f : Y ⟶ Z) :
    X ◁ f = MonoidalCategory.whiskerLeft (C := Footed E.rings) ⟨⟨X.base⟩⟩ (Y₁ := ⟨⟨Y.base⟩⟩)
      (Y₂ := ⟨⟨Z.base⟩⟩) f :=
  (id_tensorHom X f).symm.trans (id_tensorHom (⟨⟨X.base⟩⟩ : Footed E.rings) f)

namespace Map

section

variable (F : Map E E') (G : Map E' E'') {P Q X Y : E.Obj}

/-- A functor of enlargements respects the exchange of two ends. -/
theorem functor_map_swapEnds (f : (X ⊗ P) ⊗ Q ⟶ Y) : F.functor.map (swapEnds f) =
    swapEnds (X := F.functor.obj X) (P := F.functor.obj P) (Q := F.functor.obj Q)
      (F.functor.map f) := by
  rw [swapEnds, Functor.map_comp, Functor.map_comp, Functor.map_comp, functor_map_whiskerLeft,
    functor_map_associator, functor_map_associator_inv, functor_map_braiding]
  rfl

/-- A functor of enlargements respects filled ends. -/
theorem functor_map_fill (c : 𝟙_ E.Obj ⟶ P) (f : X ⊗ P ⟶ Y) :
    F.functor.map (KirbyPlug.fill c f) = KirbyPlug.fill (X := F.functor.obj X)
      (P := F.functor.obj P) (F.functor.map c) (F.functor.map f) := by
  rw [KirbyPlug.fill, Functor.map_comp, Functor.map_comp, functor_map_whiskerLeft,
    functor_map_rightUnitor_inv]
  rfl

/-- An end may be filled before or after a functor of enlargements is applied. -/
theorem comp_fill (c : 𝟙_ E'.Obj ⟶ F.functor.obj P) (f : X ⊗ P ⟶ Y) :
    (F.comp G).fill (G.functor.map c) f = G.functor.map (F.fill c f) :=
  (functor_map_fill G (X := F.functor.obj X) (Y := F.functor.obj Y) c (F.functor.map f :
    F.functor.obj (X ⊗ P) ⟶ _)).symm

variable {F G}

/-- If `c` fills ends at `r`, it still does so behind another filled end. -/
theorem fill_fill_eq_zero {r : P ⟶ P} {s : Q ⟶ Q} {c : 𝟙_ E'.Obj ⟶ F.functor.obj P}
    (hc : ∀ {X Y : E.Obj} (f : X ⊗ P ⟶ Y), X ◁ r ≫ f = 0 → F.fill c f = 0)
    {d : 𝟙_ E''.Obj ⟶ (F.comp G).functor.obj Q}
    (hd : ∀ f : F.functor.obj (X ⊗ Q) ⟶ F.functor.obj Y, F.functor.map (X ◁ s) ≫ f = 0 →
      KirbyPlug.fill (X := (F.comp G).functor.obj X) d (G.functor.map f) = 0)
    {f : (X ⊗ P) ⊗ Q ⟶ Y} (hf : (X ⊗ P) ◁ s ≫ (X ◁ r) ▷ Q ≫ f = 0) :
    KirbyPlug.fill (X := (F.comp G).functor.obj X) (G.functor.map c)
      ((F.comp G).fill d f) = 0 := by
  have e1 : F.functor.map (X ◁ s) ≫ F.fill c (swapEnds f) = 0 := by
    rw [← fill_pre]
    apply hc
    rw [swapEnds_comp, hf]
    simp [swapEnds]
  refine Eq.trans ?_ (hd _ e1)
  refine (fill_fill (X := (F.comp G).functor.obj X) (G.functor.map c) d
    ((F.comp G).functor.map f : (F.comp G).functor.obj ((X ⊗ P) ⊗ Q) ⟶ _)).trans
      (congrArg (KirbyPlug.fill d) ?_)
  refine Eq.trans (congrArg (KirbyPlug.fill (G.functor.map c))
    (functor_map_swapEnds (F.comp G) f).symm) ?_
  exact (functor_map_fill G c
    (F.functor.map (swapEnds f) : F.functor.obj ((X ⊗ Q) ⊗ P) ⟶ _)).symm

/-- A sum of morphisms with open ends that vanishes behind `r` vanishes with all its ends filled. -/
theorem fill_ends_eq_zero {J : Type*} {q : J → E.Obj} {s : ∀ j, q j ⟶ q j} {r : P ⟶ P}
    {c : 𝟙_ E'.Obj ⟶ F.functor.obj P}
    (hc : ∀ {X Y : E.Obj} (f : X ⊗ P ⟶ Y), X ◁ r ≫ f = 0 → F.fill c f = 0)
    {d : ∀ j, 𝟙_ E''.Obj ⟶ (F.comp G).functor.obj (q j)} (hd : (F.comp G).IsFilling s d)
    (hd' : ∀ j (f : F.functor.obj (X ⊗ q j) ⟶ F.functor.obj Y), F.functor.map (X ◁ s j) ≫ f = 0 →
      KirbyPlug.fill (X := (F.comp G).functor.obj X) (d j) (G.functor.map f) = 0)
    {x : Ends s (X ⊗ P) Y} (hx : Ends.pre (X ◁ r) x = 0) :
    KirbyPlug.fill (X := (F.comp G).functor.obj X) (G.functor.map c) (ends hd x) = 0 :=
  Ends.map_eq_zero_of_pre_eq_zero ((fillHom (G.functor.map c) ((F.comp G).functor.obj X)
    ((F.comp G).functor.obj Y)).comp (ends hd)) (X ◁ r) (fun j f hf =>
      (congrArg (KirbyPlug.fill (G.functor.map c)) (ends_mk hd j f)).trans
        (fill_fill_eq_zero hc (hd' j) hf)) hx

/-- A morphism that vanishes behind `r` does so with its end filled beside an endomorphism of the
unit. -/
theorem fill_beside_eq_zero {r : P ⟶ P} {c : 𝟙_ E'.Obj ⟶ F.functor.obj P}
    (hc : ∀ {X Y : E.Obj} (f : X ⊗ P ⟶ Y), X ◁ r ≫ f = 0 → F.fill c f = 0)
    (m : 𝟙_ E''.Obj ⟶ (F.comp G).functor.obj (𝟙_ E.Obj)) {f : X ⊗ P ⟶ Y} (hf : X ◁ r ≫ f = 0) :
    KirbyPlug.fill (X := (F.comp G).functor.obj X) (G.functor.map c)
      ((F.comp G).beside m f) = 0 := by
  refine fill_fill_eq_zero (s := 𝟙 _) (f := (ρ_ (X ⊗ P)).hom ≫ f) hc (fun t ht => ?_) ?_
  · rw [MonoidalCategory.whiskerLeft_id, F.functor.map_id, Category.id_comp] at ht
    have e : G.functor.map t = 0 := by rw [ht, Functor.map_zero]
    exact (congrArg (KirbyPlug.fill m) e).trans (fill_zero m)
  · rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, rightUnitor_naturality_assoc, hf,
      Limits.comp_zero]

/-- The feet `H` only see what happens behind a ring, also for morphisms of `E'`. -/
def Feet.IsFresh (H : (F.comp G).Feet) : Prop :=
  ∀ (P X Y : E.Obj),
    (∀ f : F.functor.obj (X ⊗ P) ⟶ F.functor.obj Y, F.functor.map (X ◁ E.rings.ring P) ≫ f = 0 →
      KirbyPlug.fill (X := (F.comp G).functor.obj X) (H.one P) (G.functor.map f) = 0) ∧
    ∀ f : F.functor.obj (X ⊗ Pᘁ) ⟶ F.functor.obj Y, F.functor.map (X ◁ E.rings.ring Pᘁ) ≫ f = 0 →
      KirbyPlug.fill (X := (F.comp G).functor.obj X) (H.two P) (G.functor.map f) = 0

/-- A morphism with fresh feet that vanishes behind `r` vanishes with its end filled. -/
theorem Feet.IsFresh.fill_hom_eq_zero {H : (F.comp G).Feet} (hH : H.IsFresh) {r : P ⟶ P}
    {c : 𝟙_ E'.Obj ⟶ F.functor.obj P}
    (hc : ∀ {X Y : E.Obj} (f : X ⊗ P ⟶ Y), X ◁ r ≫ f = 0 → F.fill c f = 0)
    {X Y : Footed E.rings} (f : X ⊗ ⟨P⟩ ⟶ Y)
    (hf : X ◁ (Footed.ofBase r : (⟨P⟩ : Footed E.rings) ⟶ ⟨P⟩) ≫ f = 0) :
    KirbyPlug.fill (X := (F.comp G).functor.obj X.base) (G.functor.map c) (H.hom f) = 0 := by
  have e1 : Ends.pre (X.base ◁ r) (Footed.one f) = 0 := by simpa using congrArg Footed.one hf
  have e2 : Ends.pre (X.base ◁ r) (Footed.two f) = 0 := by simpa using congrArg Footed.two hf
  have e3 : X.base ◁ r ≫ Footed.top f = 0 := by simpa using congrArg Footed.top hf
  let φ : ((F.comp G).functor.obj (X ⊗ ⟨P⟩ : Footed E.rings).base ⟶
      (F.comp G).functor.obj Y.base) →+
        ((F.comp G).functor.obj X.base ⟶ (F.comp G).functor.obj Y.base) :=
    fillHom (G.functor.map c) ((F.comp G).functor.obj X.base) ((F.comp G).functor.obj Y.base)
  have h0 : φ ((F.comp G).functor.map (Footed.low f)) = 0 := by
    refine (comp_fill F G c (Footed.low f)).trans ?_
    exact (congrArg G.functor.map (hc _ (congrArg Footed.low hf))).trans (Functor.map_zero _ _ _)
  have h1 : φ (ends H.isFilling_one (Footed.one f)) = 0 :=
    fill_ends_eq_zero hc H.isFilling_one (fun P => (hH P _ _).1) e1
  have h2 : φ (ends H.isFilling_two (Footed.two f)) = 0 :=
    fill_ends_eq_zero hc H.isFilling_two (fun P => (hH P _ _).2) e2
  have h3 : φ ((F.comp G).beside H.empty (Footed.top f)) = 0 :=
    fill_beside_eq_zero hc H.empty e3
  change φ (_ + _ + _ + _) = 0
  rw [map_add, map_add, map_add, h0, h1, h2, h3]
  simp

end

/-- A functor of enlargements respects tensor products that vanish. -/
theorem tensorHom_eq_zero (F : Map E E') {W X Y Z : E.Obj} {f : W ⟶ X} {g : Y ⟶ Z}
    (h : f ⊗ₘ g = 0) : F.functor.map f ⊗ₘ F.functor.map g = 0 :=
  (F.functor_map_tensorHom f g).symm.trans
    ((congrArg F.functor.map h).trans (F.functor.map_zero _ _))

variable (hθ : TensorCat.IsRibbon θ) {F : Map E E'} {G : Map E' E''} (K : F.Feet)
  {H : (F.comp G).Feet} (hH : H.IsFresh)

/-- The feet `K` of a handle, for the morphisms with the feet `H` of another one. -/
def Feet.map : (H.lift hθ).Feet where
  one P := G.functor.map (K.one ⟨P.base⟩)
  two P := G.functor.map (K.two ⟨P.base⟩)
  empty := G.functor.map K.empty
  isFilling_one P X Y f hf := by
    rw [whiskerLeft_footed] at hf
    exact hH.fill_hom_eq_zero (P := ⟨P.base⟩) (r := E.rings.ring ⟨P.base⟩) (c := K.one ⟨P.base⟩)
      (fun f hf => K.isFilling_one f hf) (X := ⟨⟨X.base⟩⟩) (Y := ⟨⟨Y.base⟩⟩) f hf
  isFilling_two P X Y f hf := by
    rw [whiskerLeft_footed] at hf
    exact hH.fill_hom_eq_zero (P := ⟨P.baseᘁ⟩) (r := E.rings.ring ⟨P.baseᘁ⟩)
      (c := K.two ⟨P.base⟩) (fun f hf => K.isFilling_two (j := ⟨P.base⟩) f hf) (X := ⟨⟨X.base⟩⟩)
      (Y := ⟨⟨Y.base⟩⟩) f hf
  one_one P Q := G.tensorHom_eq_zero (K.one_one _ _)
  two_two P Q := G.tensorHom_eq_zero (K.two_two _ _)
  one_two_of_ne P Q h := G.tensorHom_eq_zero (K.one_two_of_ne _ _
    fun e => h (Obj.ext (congrArg (fun X : E.Obj => X.base) e :)))
  one_two P := by
    have e : (H.lift hθ).functor.map (η_ P Pᘁ ≫ (E.footed hθ).rings.ring P ▷ Pᘁ) =
        G.functor.map (F.functor.map (η_ (⟨P.base⟩ : E.Obj) (⟨P.base⟩ : E.Obj)ᘁ ≫
          E.rings.ring ⟨P.base⟩ ▷ (⟨P.base⟩ : E.Obj)ᘁ)) := by
      rw [coevaluation_comp_ring, coevaluation_comp_ring, functor_map_incl, functor_map_incl]
      exact (functor_map_incl G _).symm
    have e' : G.functor.map (λ_ (𝟙_ E'.Obj)).inv = (λ_ (𝟙_ E''.Obj)).inv := G.map_of _
    rw [e, ← e']
    refine Eq.trans ?_ ((congrArg G.functor.map (K.one_two ⟨P.base⟩)).trans
      (G.functor.map_comp _ _))
    rw [Functor.map_comp, functor_map_tensorHom]
    rfl
  empty_one P := G.tensorHom_eq_zero (K.empty_one _)
  empty_two P := G.tensorHom_eq_zero (K.empty_two _)
  empty_empty := G.tensorHom_eq_zero K.empty_empty

end Map

end FurtherNotions.KirbyPlug.Enlargement

end
