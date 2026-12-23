/-
The category of morphisms with the feet of any number of 1-handles.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.Enlargement
import Canon.Lemmas.FurtherNotions.KirbyPlug.Footed
import Canon.Lemmas.FurtherNotions.KirbyPlug.KirbyRings

/-!
# The feet of several 1-handles

Let `R` be rings in a ribbon category `C`.  `FurtherNotions.KirbyPlug.handles hθ R N` has
integral linear combinations of morphisms of `C` and, for each of `N` 1-handles, the feet as new
morphisms (`FurtherNotions.KirbyPlug.Footed`).  Its objects, their tensor products and their duals are
those of `C` for every `N`.

## Main definitions

* `FurtherNotions.KirbyPlug.Enlargement.linear`: the enlargement by linear combinations.
* `FurtherNotions.KirbyPlug.Enlargement.footed`: the enlargement by the feet of one more handle.
* `FurtherNotions.KirbyPlug.handles`: the enlargement by linear combinations and by the feet
  of `N` handles.
* `FurtherNotions.KirbyPlug.firstFoot`, `FurtherNotions.KirbyPlug.secondFoot`: the feet.
* `FurtherNotions.KirbyPlug.contract`: the part of a morphism with all feet, with the handles put in.
-/

open CategoryTheory MonoidalCategory

universe w v u

noncomputable section

namespace FurtherNotions.KirbyPlug

section

variable {D : Type*} [Category D] [MonoidalCategory D]

/-- The left unitor is natural, with the identity of the unit written as a tensor factor. -/
theorem id_tensorHom_comp_leftUnitor {X Y : D} (f : X ⟶ Y) :
    (𝟙 (𝟙_ D) ⊗ₘ f) ≫ (λ_ Y).hom = (λ_ X).hom ≫ f := by
  rw [id_tensorHom, leftUnitor_naturality]

/-- The right unitor is natural, with the identity of the unit written as a tensor factor. -/
theorem tensorHom_id_comp_rightUnitor {X Y : D} (f : X ⟶ Y) :
    (f ⊗ₘ 𝟙 (𝟙_ D)) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f := by
  rw [tensorHom_id, rightUnitor_naturality]

/-- The tensor product of morphisms, as a map that is additive in both factors. -/
def tensorHomHom [Preadditive D] [MonoidalPreadditive D] (X Y X' Y' : D) :
    (X ⟶ Y) →+ (X' ⟶ Y') →+ (X ⊗ X' ⟶ Y ⊗ Y') :=
  AddMonoidHom.mk' (fun f => AddMonoidHom.mk' (fun g => f ⊗ₘ g) fun g g' =>
    MonoidalPreadditive.tensor_add f g g') fun f f' => by
      ext g
      exact MonoidalPreadditive.add_tensor f f' g

end

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {R : Rings θ}

namespace Footed

variable [Preadditive C] [MonoidalPreadditive C] {W X Y Z : Footed R}

/-- The inclusion of the given category is additive. -/
theorem ofBase_add (f g : X.base ⟶ Y.base) :
    (ofBase (f + g) : X ⟶ Y) = ofBase f + ofBase g := by
  refine hom_ext ?_ ?_ ?_ ?_ <;> simp

/-- The inclusion of the given category respects tensor products of morphisms. -/
theorem ofBase_tensorHom (f : W.base ⟶ X.base) (g : Y.base ⟶ Z.base) :
    (ofBase f : W ⟶ X) ⊗ₘ (ofBase g : Y ⟶ Z) = ofBase (f ⊗ₘ g) := by
  rw [tensorHom_def, tensorHom_def, ofBase_whiskerRight, whiskerLeft_ofBase]
  exact ofBase_comp _ _

end Footed

namespace Enlargement

/-- The enlargement by the feet of one more 1-handle. -/
def footed (hθ : TensorCat.IsRibbon θ) (E : Enlargement.{w} R) : Enlargement.{max u w} R where
  Hom X Y := (⟨⟨X⟩⟩ : Footed E.rings) ⟶ ⟨⟨Y⟩⟩
  addCommGroup _ _ := inferInstance
  of f := Footed.ofBase (incl f)
  comp := Preadditive.compHom
  tensor := tensorHomHom _ _ _ _
  of_comp f g := (congrArg Footed.ofBase (incl_comp f g).symm).trans (Footed.ofBase_comp _ _).symm
  of_tensor f g := (congrArg Footed.ofBase (incl_tensorHom f g).symm).trans
    (Footed.ofBase_tensorHom _ _).symm
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h
  tensor_comp f f' g g' := MonoidalCategory.tensorHom_comp_tensorHom f f' g g'
  associator f g h := MonoidalCategory.associator_naturality f g h
  leftUnitor {X Y} := id_tensorHom_comp_leftUnitor (X := (⟨⟨X⟩⟩ : Footed E.rings)) (Y := ⟨⟨Y⟩⟩)
  rightUnitor {X Y} := tensorHom_id_comp_rightUnitor (X := (⟨⟨X⟩⟩ : Footed E.rings)) (Y := ⟨⟨Y⟩⟩)
  braiding f g := BraidedCategory.braiding_naturality f g
  twist f := (Footed.twist (E.isRibbon_twistIso hθ).1).hom.naturality f
  ring f := (Footed.rings E.rings (E.isRibbon_twistIso hθ).1).naturality f

section

variable (hθ : TensorCat.IsRibbon θ) (E : Enlargement.{w} R)

/-- The morphisms of an enlargement among the morphisms with feet. -/
def toFooted : Map E (E.footed hθ) where
  map {X Y} :=
    { toFun := fun f => Footed.ofBase (X := (⟨⟨X⟩⟩ : Footed E.rings)) (Y := ⟨⟨Y⟩⟩) f
      map_zero' := rfl
      map_add' := Footed.ofBase_add (R := E.rings) (X := ⟨⟨X⟩⟩) (Y := ⟨⟨Y⟩⟩) }
  map_of _ := rfl
  map_comp {X Y Z} f g :=
    (Footed.ofBase_comp (R := E.rings) (X := ⟨⟨X⟩⟩) (Y := ⟨⟨Y⟩⟩) (Z := ⟨⟨Z⟩⟩) f g).symm
  map_tensor {X Y X' Y'} f g := (Footed.ofBase_tensorHom (R := E.rings) (W := ⟨⟨X⟩⟩) (X := ⟨⟨Y⟩⟩)
    (Y := ⟨⟨X'⟩⟩) (Z := ⟨⟨Y'⟩⟩) f g).symm

/-- The part of a morphism with both feet, with the handle put in. -/
def topHom {X Y : C} : (E.footed hθ).Hom X Y →+ E.Hom X Y where
  toFun f := Footed.top (X := (⟨⟨X⟩⟩ : Footed E.rings)) (Y := ⟨⟨Y⟩⟩) f
  map_zero' := rfl
  map_add' _ _ := rfl

end

section Linear

open LinearRibbon

attribute [local instance] LinearRibbon.monoidalCategory LinearRibbon.monoidalPreadditive
  LinearRibbon.braidedCategory LinearRibbon.rightRigidCategory

variable (R) in
/-- The enlargement by formal linear combinations of morphisms. -/
def linear (k : Type w) [CommRing k] : Enlargement.{max v w} R where
  Hom X Y := Free.of k X ⟶ Free.of k Y
  addCommGroup _ _ := inferInstance
  of := LinearRibbon.of k
  comp := Preadditive.compHom
  tensor {X Y X' Y'} := tensorHomHom (Free.of k X) (Free.of k Y) (Free.of k X') (Free.of k Y')
  of_comp := LinearRibbon.of_comp
  of_tensor f g := by
    refine Eq.trans (b := LinearRibbon.tensor (LinearRibbon.of k f) (LinearRibbon.of k g)) ?_ rfl
    rw [LinearRibbon.tensor, extend_of, extend_of, ← LinearRibbon.of_comp,
      ← MonoidalCategory.tensorHom_def]
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h
  tensor_comp f f' g g' := MonoidalCategory.tensorHom_comp_tensorHom f f' g g'
  associator f g h := MonoidalCategory.associator_naturality f g h
  leftUnitor {X Y} := id_tensorHom_comp_leftUnitor (X := Free.of k X) (Y := Free.of k Y)
  rightUnitor {X Y} := tensorHom_id_comp_rightUnitor (X := Free.of k X) (Y := Free.of k Y)
  braiding f g := BraidedCategory.braiding_naturality f g
  twist f := (LinearRibbon.twist k θ).hom.naturality f
  ring f := (R.linear k).naturality f

end Linear

end Enlargement

end

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) (R : Rings θ)

open Enlargement

/-- **The feet of `N` handles**: the enlargement by integral linear combinations of morphisms and by
the feet of `N` 1-handles. -/
def handles : ℕ → Enlargement.{max u v} R
  | 0 => linear R (ULift.{u} ℤ)
  | N + 1 => (handles N).footed hθ

variable {hθ R}

/-- The first foot of the handle `j`, when the strands `P` come out of it. -/
def firstFoot (P : C) : {N : ℕ} → Fin N → (𝟙_ (handles hθ R N).Obj ⟶ ⟨P⟩)
  | N + 1, j => Fin.lastCases (Footed.firstFoot (handles hθ R N).rings ⟨P⟩)
      (fun i => Footed.ofBase (firstFoot P i)) j

/-- The second foot of the handle `j`, when the strands `P` come out of the first one. -/
def secondFoot (P : C) : {N : ℕ} → Fin N → (𝟙_ (handles hθ R N).Obj ⟶ ⟨Pᘁ⟩)
  | N + 1, j => Fin.lastCases (Footed.secondFoot (handles hθ R N).rings ⟨P⟩)
      (fun i => Footed.ofBase (secondFoot P i)) j

/-- The part of a morphism with all feet, with all handles put in. -/
def contract : {N : ℕ} → {X Y : C} → (handles hθ R N).Hom X Y →+
    (linear R (ULift.{u} ℤ)).Hom X Y
  | 0, _, _ => AddMonoidHom.id _
  | N + 1, _, _ => contract.comp (topHom hθ (handles hθ R N))

variable {N : ℕ}

/-- The first foot of the last handle is that of the category with one more pair of feet. -/
theorem firstFoot_last (P : C) : firstFoot (hθ := hθ) (R := R) P (Fin.last N) =
    Footed.firstFoot (handles hθ R N).rings ⟨P⟩ :=
  Fin.lastCases_last

/-- The second foot of the last handle is that of the category with one more pair of feet. -/
theorem secondFoot_last (P : C) : secondFoot (hθ := hθ) (R := R) P (Fin.last N) =
    Footed.secondFoot (handles hθ R N).rings ⟨P⟩ :=
  Fin.lastCases_last

/-- The first foot of an earlier handle comes from the category with one pair of feet less. -/
theorem firstFoot_castSucc (P : C) (j : Fin N) : firstFoot (hθ := hθ) (R := R) P j.castSucc =
    (toFooted hθ (handles hθ R N)).functor.map (firstFoot P j) :=
  Fin.lastCases_castSucc _

/-- The second foot of an earlier handle comes from the category with one pair of feet less. -/
theorem secondFoot_castSucc (P : C) (j : Fin N) : secondFoot (hθ := hθ) (R := R) P j.castSucc =
    (toFooted hθ (handles hθ R N)).functor.map (secondFoot P j) :=
  Fin.lastCases_castSucc _

/-- **Strands pass over the handle** `j`: a morphism on the strands that come out of its first foot
may be moved through the handle to those that come out of the second one. -/
theorem firstFoot_comp_tensorHom {N : ℕ} (j : Fin N) {P Q : C} (f : P ⟶ Q) :
    (firstFoot (hθ := hθ) (R := R) P j ≫ incl f) ⊗ₘ secondFoot P j =
      firstFoot Q j ⊗ₘ (secondFoot Q j ≫ incl (rightAdjointMate f)) := by
  induction N with
  | zero => exact j.elim0
  | succ N ih =>
    induction j using Fin.lastCases with
    | last =>
      rw [firstFoot_last, secondFoot_last, firstFoot_last, secondFoot_last]
      have h := Footed.firstFoot_comp_tensorHom (handles hθ R N).rings
        (P := ⟨P⟩) (Q := ⟨Q⟩) (incl f)
      rw [rightAdjointMate_incl] at h
      exact h
    | cast j =>
      have h := congrArg (toFooted hθ (handles hθ R N)).functor.map (ih j)
      rw [Map.functor_map_tensorHom, Map.functor_map_tensorHom, Functor.map_comp,
        Functor.map_comp, Map.functor_map_incl, Map.functor_map_incl] at h
      rw [firstFoot_castSucc, secondFoot_castSucc, firstFoot_castSucc, secondFoot_castSucc]
      exact h

end FurtherNotions.KirbyPlug

end
