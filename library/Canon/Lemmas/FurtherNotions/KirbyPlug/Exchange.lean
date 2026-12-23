/-
The exchange of two 1-handles in the category of morphisms with feet.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.TwoHandles

/-!
# The exchange of two handles

The category of morphisms with the feet of two handles (`FurtherNotions.KirbyPlug.Enlargement.footed`,
twice) is built handle by handle.  There is a functor from it to itself that exchanges the feet of
the two handles, and when both handles are put in, it changes nothing.

## Main definitions

* `FurtherNotions.KirbyPlug.Enlargement.firstLast`, `FurtherNotions.KirbyPlug.Enlargement.secondLast`: the
  feet of the last handle.
* `FurtherNotions.KirbyPlug.Enlargement.Map.footed`: the extension of a functor to morphisms with feet.
* `FurtherNotions.KirbyPlug.Enlargement.exchange`: the exchange of the last two handles.

## Main results

* `FurtherNotions.KirbyPlug.Enlargement.topHom_exchange`: the exchange changes nothing when the handles
  are put in.
-/

open CategoryTheory MonoidalCategory

universe w w' w'' v u

noncomputable section

namespace FurtherNotions.KirbyPlug.Enlargement

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {R : Rings θ} (hθ : TensorCat.IsRibbon θ)

section

variable (E : Enlargement.{w} R)

/-- The identity functor of an enlargement. -/
def Map.id : Map E E where
  map := AddMonoidHom.id _
  map_of _ := rfl
  map_comp _ _ := rfl
  map_tensor _ _ := rfl

/-- The feet of the last handle. -/
def lastFeet : (toFooted hθ E).Feet :=
  (Map.id E).feet hθ

/-- The first foot of the last handle. -/
def firstLast (P : C) : (E.footed hθ).Hom (𝟙_ C) P :=
  Footed.firstFoot E.rings ⟨P⟩

/-- The second foot of the last handle. -/
def secondLast (P : C) : (E.footed hθ).Hom (𝟙_ C) Pᘁ :=
  Footed.secondFoot E.rings ⟨P⟩

end

namespace Map

variable {E : Enlargement.{w} R} {E' : Enlargement.{w'} R} {E'' : Enlargement.{w''} R}

namespace Feet

variable {F : Map E E'} {G : Map E' E''} (K : F.Feet) {H : (F.comp G).Feet} (hH : H.IsFresh)

/-- The functor of given feet takes the first foot of the last handle to the first of them. -/
theorem lift_firstLast (P : C) : (K.lift hθ).map (E.firstLast hθ P) = K.one ⟨P⟩ :=
  K.hom_firstFoot ⟨P⟩

/-- The functor of given feet takes the second foot of the last handle to the second of them. -/
theorem lift_secondLast (P : C) : (K.lift hθ).map (E.secondLast hθ P) = K.two ⟨P⟩ :=
  K.hom_secondFoot ⟨P⟩

/-- On morphisms without feet of the last handle the functor of given feet is the given functor. -/
theorem lift_toFooted {X Y : C} (f : E.Hom X Y) :
    (K.lift hθ).map ((toFooted hθ E).map f) = F.map f :=
  K.hom_ofBase (A := ⟨⟨X⟩⟩) (B := ⟨⟨Y⟩⟩) f

/-- The functor of composed feet takes the first foot of the last handle to the image of the first
one. -/
theorem lift_map_firstLast (P : C) :
    ((K.map hθ hH).lift hθ).map ((E.footed hθ).firstLast hθ P) = G.map (K.one ⟨P⟩) :=
  lift_firstLast hθ (K.map hθ hH) P

/-- The functor of composed feet takes the second foot of the last handle to the image of the
second. -/
theorem lift_map_secondLast (P : C) :
    ((K.map hθ hH).lift hθ).map ((E.footed hθ).secondLast hθ P) = G.map (K.two ⟨P⟩) :=
  lift_secondLast hθ (K.map hθ hH) P

/-- On morphisms without feet of the last handle the functor of composed feet is that of the others.
-/
theorem lift_map_toFooted {X Y : C} (f : (E.footed hθ).Hom X Y) :
    ((K.map hθ hH).lift hθ).map ((toFooted hθ (E.footed hθ)).map f) = (H.lift hθ).map f :=
  lift_toFooted hθ (K.map hθ hH) f

/-- A map that vanishes on the morphisms in which the handle is not put in. -/
theorem apply_lift {X Y : C} {A : Type*} [AddCommMonoid A] (φ : E'.Hom X Y →+ A)
    (h : ∀ f : E.Hom X Y, φ (F.map f) = 0)
    (h₁ : ∀ P (f : (⟨X⟩ : E.Obj) ⊗ P ⟶ ⟨Y⟩), φ (F.fill (K.one P) f) = 0)
    (h₂ : ∀ P (f : (⟨X⟩ : E.Obj) ⊗ Pᘁ ⟶ ⟨Y⟩), φ (F.fill (K.two P) f) = 0)
    (f : (E.footed hθ).Hom X Y) : φ ((K.lift hθ).map f) =
      φ (F.beside (X := ⟨X⟩) (Y := ⟨Y⟩) K.empty (topHom hθ E f)) := by
  let ψ : (F.functor.obj ⟨X⟩ ⟶ F.functor.obj ⟨Y⟩) →+ A := φ
  have e₁ : ψ (ends K.isFilling_one
      (Footed.one (X := (⟨⟨X⟩⟩ : Footed E.rings)) (Y := ⟨⟨Y⟩⟩) f)) = 0 :=
    Ends.map_eq_zero (ψ.comp (ends K.isFilling_one)) (fun P g => by
      rw [AddMonoidHom.comp_apply, ends_mk]
      exact h₁ P g) _
  have e₂ : ψ (ends K.isFilling_two
      (Footed.two (X := (⟨⟨X⟩⟩ : Footed E.rings)) (Y := ⟨⟨Y⟩⟩) f)) = 0 :=
    Ends.map_eq_zero (ψ.comp (ends K.isFilling_two)) (fun P g => by
      rw [AddMonoidHom.comp_apply, ends_mk]
      exact h₂ P g) _
  have e₀ : ψ (F.functor.map (Footed.low (X := (⟨⟨X⟩⟩ : Footed E.rings)) (Y := ⟨⟨Y⟩⟩) f)) = 0 :=
    h _
  refine (congrArg ψ (K.hom_apply (A := ⟨⟨X⟩⟩) (B := ⟨⟨Y⟩⟩) f)).trans ?_
  rw [map_add, map_add, map_add, e₀, e₁, e₂, zero_add, zero_add, zero_add]
  rfl

/-- A map that vanishes unless the last handle is put in sees only the part with both of its feet.
-/
theorem apply_lift_map {X Y : C} {A : Type*} [AddCommMonoid A] (φ : E''.Hom X Y →+ A)
    (h : ∀ f : (E.footed hθ).Hom X Y, φ ((H.lift hθ).map f) = 0)
    (h₁ : ∀ (P : E.Obj) (f : (⟨X⟩ : (E.footed hθ).Obj) ⊗ ⟨P.base⟩ ⟶ ⟨Y⟩),
      φ ((H.lift hθ).fill (G.functor.map (K.one P)) f) = 0)
    (h₂ : ∀ (P : E.Obj) (f : (⟨X⟩ : (E.footed hθ).Obj) ⊗ ⟨Pᘁ.base⟩ ⟶ ⟨Y⟩),
      φ ((H.lift hθ).fill (G.functor.map (K.two P)) f) = 0)
    (f : ((E.footed hθ).footed hθ).Hom X Y) : φ (((K.map hθ hH).lift hθ).map f) =
      φ ((H.lift hθ).beside (X := ⟨X⟩) (Y := ⟨Y⟩) (G.functor.map K.empty)
        (topHom hθ (E.footed hθ) f)) :=
  (K.map hθ hH).apply_lift hθ φ h (fun P => h₁ ⟨P.base⟩) (fun P => h₂ ⟨P.base⟩) f

end Feet

variable (F : Map E E')

/-- The extension of a functor to the morphisms with the feet of one more handle. -/
def footed : Map (E.footed hθ) (E'.footed hθ) :=
  (F.feet hθ).lift hθ

/-- The extension of a functor fixes the first foot of the last handle. -/
theorem footed_firstLast (P : C) : (F.footed hθ).map (E.firstLast hθ P) = E'.firstLast hθ P :=
  (F.feet hθ).lift_firstLast hθ P

/-- The extension of a functor fixes the second foot of the last handle. -/
theorem footed_secondLast (P : C) : (F.footed hθ).map (E.secondLast hθ P) = E'.secondLast hθ P :=
  (F.feet hθ).lift_secondLast hθ P

/-- The extension of a functor to one more handle extends the functor. -/
theorem footed_toFooted {X Y : C} (f : E.Hom X Y) :
    (F.footed hθ).map ((toFooted hθ E).map f) = (toFooted hθ E').map (F.map f) :=
  (F.feet hθ).lift_toFooted hθ f

/-- The feet of a handle that is added last are fresh. -/
theorem isFresh_feet : (F.feet hθ).IsFresh := fun P X Y =>
  ⟨fun f hf => (fill_footed hθ _ _).trans (Footed.fill_firstFoot_eq_zero (R := E'.rings)
    (X := ⟨F.functor.obj X⟩) (Y := ⟨F.functor.obj Y⟩) (P := F.functor.obj P) (by
      rw [functor_map_whiskerLeft, functor_map_ring] at hf
      exact hf)), fun f hf => (fill_footed hθ _ _).trans (Footed.fill_secondFoot_eq_zero
        (R := E'.rings) (X := ⟨F.functor.obj X⟩) (Y := ⟨F.functor.obj Y⟩) (P := F.functor.obj P) (by
          rw [functor_map_whiskerLeft, functor_map_ring] at hf
          exact hf))⟩

/-- With the first foot alone the last handle is not put in. -/
theorem topHom_fill_one {P X Y : E.Obj} (f : X ⊗ P ⟶ Y) :
    topHom hθ E' ((F.comp (toFooted hθ E')).fill ((F.feet hθ).one P) f) = 0 :=
  (congrArg (topHom hθ E') (fill_footed hθ _ _)).trans (Footed.top_fill_firstFoot (R := E'.rings)
    (X := ⟨F.functor.obj X⟩) (Y := ⟨F.functor.obj Y⟩) (P := F.functor.obj P) (F.functor.map f))

/-- With the second foot alone the last handle is not put in. -/
theorem topHom_fill_two {P X Y : E.Obj} (f : X ⊗ Pᘁ ⟶ Y) :
    topHom hθ E' ((F.comp (toFooted hθ E')).fill ((F.feet hθ).two P) f) = 0 :=
  (congrArg (topHom hθ E') (fill_footed hθ _ _)).trans (Footed.top_fill_secondFoot (R := E'.rings)
    (X := ⟨F.functor.obj X⟩) (Y := ⟨F.functor.obj Y⟩) (P := F.functor.obj P) (F.functor.map f))

/-- If nothing runs over the last handle, putting it in gives back the morphism. -/
theorem topHom_beside {X Y : E.Obj} (f : X ⟶ Y) :
    topHom hθ E' ((F.comp (toFooted hθ E')).beside (F.feet hθ).empty f) = F.functor.map f := by
  have e : F.functor.map ((ρ_ X).hom ≫ f) = (ρ_ (F.functor.obj X)).hom ≫ F.functor.map f := by
    rw [Functor.map_comp, functor_map_rightUnitor]
    rfl
  exact (congrArg (topHom hθ E') (fill_footed hθ _ _)).trans
    ((Footed.top_fill_emptyHandle (R := E'.rings) (X := ⟨F.functor.obj X⟩)
      (Y := ⟨F.functor.obj Y⟩) (F.functor.map ((ρ_ X).hom ≫ f))).trans
        ((congrArg ((ρ_ (F.functor.obj X)).inv ≫ ·) e).trans (Iso.inv_hom_id_assoc _ _)))

/-- To put the last handle in and to apply a functor may be done in either order. -/
theorem topHom_footed {X Y : C} (f : (E.footed hθ).Hom X Y) :
    topHom hθ E' ((F.footed hθ).map f) = F.map (topHom hθ E f) :=
  ((F.feet hθ).apply_lift hθ (topHom hθ E') (fun _ => rfl) (fun _ => F.topHom_fill_one hθ)
    (fun _ => F.topHom_fill_two hθ) f).trans (F.topHom_beside hθ (X := ⟨X⟩) (Y := ⟨Y⟩) _)

/-- To put the last handle in and to fill an end elsewhere may be done in either order. -/
theorem topHom_footed_fill {P : E.Obj} {X Y : (E.footed hθ).Obj} (c : 𝟙_ E'.Obj ⟶ F.functor.obj P)
    (f : X ⊗ ⟨P.base⟩ ⟶ Y) : topHom hθ E'
      ((F.footed hθ).fill (X := X) (P := ⟨P.base⟩) ((toFooted hθ E').functor.map c) f) =
        F.fill (X := ⟨X.base⟩) (P := P) (Y := ⟨Y.base⟩) c (topHom hθ E f) := by
  refine (congrArg (topHom hθ E') (fill_footed hθ _ _)).trans
    ((Footed.top_fill_ofBase (R := E'.rings) (X := ⟨⟨X.base⟩⟩) (Z := ⟨⟨P.base⟩⟩) (Y := ⟨⟨Y.base⟩⟩)
      c _).trans ?_)
  exact congrArg (KirbyPlug.fill (X := (⟨X.base⟩ : E'.Obj)) (P := ⟨P.base⟩) c)
    (F.topHom_footed hθ f)

/-- To put the last handle in beside an endomorphism of the unit gives the morphism beside it. -/
theorem topHom_footed_beside {X Y : (E.footed hθ).Obj} (c : 𝟙_ E'.Obj ⟶ F.functor.obj (𝟙_ E.Obj))
    (f : X ⟶ Y) : topHom hθ E' ((F.footed hθ).beside ((toFooted hθ E').functor.map c) f) =
      F.beside (X := ⟨X.base⟩) (Y := ⟨Y.base⟩) c (topHom hθ E f) := by
  have e : topHom hθ E ((ρ_ X).hom ≫ f) = (ρ_ (⟨X.base⟩ : E.Obj)).hom ≫
      (topHom hθ E f : (⟨X.base⟩ : E.Obj) ⟶ ⟨Y.base⟩) :=
    Footed.top_ofBase_comp (R := E.rings) (X := ⟨⟨X.base ⊗ 𝟙_ C⟩⟩) (Y := ⟨⟨X.base⟩⟩)
      (Z := ⟨⟨Y.base⟩⟩) _ f
  have h := (F.topHom_footed_fill hθ (X := X) (Y := Y) c ((ρ_ X).hom ≫ f)).trans
    (congrArg (F.fill (X := ⟨X.base⟩) (Y := ⟨Y.base⟩) c) e)
  have h₁ := (F.footed hθ).beside_apply ((toFooted hθ E').functor.map c) f
  have h₂ := F.beside_apply c (topHom hθ E f : (⟨X.base⟩ : E.Obj) ⟶ ⟨Y.base⟩)
  exact ((congrArg (topHom hθ E') h₁).trans h).trans h₂.symm

end Map

variable (E : Enlargement.{w} R)

/-- **The exchange of the last two handles.** -/
def exchange : Map ((E.footed hθ).footed hθ) ((E.footed hθ).footed hθ) :=
  ((E.lastFeet hθ).map hθ ((toFooted hθ E).isFresh_feet hθ)).lift hθ

/-- The exchange takes the first foot of the last handle to that of the handle before it. -/
theorem exchange_firstLast (P : C) : (exchange hθ E).map ((E.footed hθ).firstLast hθ P) =
    (toFooted hθ (E.footed hθ)).map (E.firstLast hθ P) :=
  (E.lastFeet hθ).lift_map_firstLast hθ ((toFooted hθ E).isFresh_feet hθ) P

/-- The exchange takes the second foot of the last handle to that of the handle before it. -/
theorem exchange_secondLast (P : C) : (exchange hθ E).map ((E.footed hθ).secondLast hθ P) =
    (toFooted hθ (E.footed hθ)).map (E.secondLast hθ P) :=
  (E.lastFeet hθ).lift_map_secondLast hθ ((toFooted hθ E).isFresh_feet hθ) P

/-- The exchange takes the handle before the last one to the last one. -/
theorem exchange_toFooted {X Y : C} (f : (E.footed hθ).Hom X Y) :
    (exchange hθ E).map ((toFooted hθ (E.footed hθ)).map f) =
      ((toFooted hθ E).footed hθ).map f := by
  unfold exchange Map.footed
  exact (E.lastFeet hθ).lift_map_toFooted hθ ((toFooted hθ E).isFresh_feet hθ) f

/-- **The exchange of two handles changes nothing when both are put in.** -/
theorem topHom_exchange {X Y : C} (f : ((E.footed hθ).footed hθ).Hom X Y) :
    topHom hθ E (topHom hθ (E.footed hθ) ((exchange hθ E).map f)) =
      topHom hθ E (topHom hθ (E.footed hθ) f) := by
  have h := (E.lastFeet hθ).apply_lift_map hθ ((toFooted hθ E).isFresh_feet hθ)
    (X := X) (Y := Y) ((topHom hθ E).comp (topHom hθ (E.footed hθ))) (fun f => ?_)
    (fun P f => ?_) (fun P f => ?_) f
  · have h' := (toFooted hθ E).topHom_footed_beside hθ (X := ⟨X⟩) (Y := ⟨Y⟩)
      (E.lastFeet hθ).empty (topHom hθ (E.footed hθ) f)
    unfold Map.footed at h'
    unfold exchange
    exact h.trans ((congrArg (topHom hθ E) h').trans
      ((Map.id E).topHom_beside hθ (X := ⟨X⟩) (Y := ⟨Y⟩) _))
  · exact congrArg (topHom hθ E) ((toFooted hθ E).topHom_footed hθ f)
  · have h' := (toFooted hθ E).topHom_footed_fill hθ ((E.lastFeet hθ).one P) f
    unfold Map.footed at h'
    exact (congrArg (topHom hθ E) h').trans ((Map.id E).topHom_fill_one hθ _)
  · have h' := (toFooted hθ E).topHom_footed_fill hθ ((E.lastFeet hθ).two P) f
    unfold Map.footed at h'
    exact (congrArg (topHom hθ E) h').trans ((Map.id E).topHom_fill_two hθ (P := P) _)

end FurtherNotions.KirbyPlug.Enlargement

end
