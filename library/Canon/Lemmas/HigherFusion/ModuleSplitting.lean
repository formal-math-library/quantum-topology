import Canon.HigherFusion.FusionTwo.ModuleComposite
import Canon.Lemmas.HigherFusion.FusionTwo.ModuleSum.Basic
import Canon.Lemmas.HigherFusion.FusionTwo.ModuleSum.Entries
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSum.LinearDirectSums

/-!
# A splitting of a module 2-category is a direct sum

The objects of a family that the action preserves form a module 2-category. When two families split
a linear module 2-category with direct sums, it is equivalent, as a module 2-category, to the direct
sum of these two parts.

* `HigherFusion.ModuleTwoCategory.Part P`: the full sub-2-category on a family of objects.
* `HigherFusion.ModuleTwoCategory.restrict A P hP`: the action on an invariant family.
* `HigherFusion.exists_equivalence_of_isSplitting`: a splitting gives an equivalence of module
  2-categories with the direct sum of the two parts.
* `HigherFusion.exists_equivalence_of_not_isIndecomposable`: a nonzero module 2-category that is not
  indecomposable is equivalent to a direct sum of two nonzero ones.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]

namespace ModuleTwoCategory

/-- The full sub-2-category on the objects of a family. -/
def Part (P : M → Prop) : Type u₂ := {m : M // P m}

instance (P : M → Prop) : Bicategory.{w₂, v₂} (Part P) where
  Hom x y := x.1 ⟶ y.1
  id x := 𝟙 x.1
  comp {x y z} f g := CategoryStruct.comp (X := x.1) (Y := y.1) (Z := z.1) f g
  homCategory x y := inferInstanceAs (Category (x.1 ⟶ y.1))
  whiskerLeft {x y z} f _ _ η := Bicategory.whiskerLeft (a := x.1) (b := y.1) (c := z.1) f η
  whiskerRight {x y z} _ _ η h := Bicategory.whiskerRight (a := x.1) (b := y.1) (c := z.1) η h
  associator {x y z t} f g h :=
    Bicategory.associator (a := x.1) (b := y.1) (c := z.1) (d := t.1) f g h
  leftUnitor {x y} f := Bicategory.leftUnitor (a := x.1) (b := y.1) f
  rightUnitor {x y} f := Bicategory.rightUnitor (a := x.1) (b := y.1) f
  whiskerLeft_id {x y z} f g :=
    Bicategory.whiskerLeft_id (a := x.1) (b := y.1) (c := z.1) f g
  whiskerLeft_comp {x y z} f _ _ _ η θ :=
    Bicategory.whiskerLeft_comp (a := x.1) (b := y.1) (c := z.1) f η θ
  id_whiskerLeft {x y} _ _ η := Bicategory.id_whiskerLeft (a := x.1) (b := y.1) η
  comp_whiskerLeft {x y z t} f g _ _ η :=
    Bicategory.comp_whiskerLeft (a := x.1) (b := y.1) (c := z.1) (d := t.1) f g η
  id_whiskerRight {x y z} f g :=
    Bicategory.id_whiskerRight (a := x.1) (b := y.1) (c := z.1) f g
  comp_whiskerRight {x y z} _ _ _ η θ i :=
    Bicategory.comp_whiskerRight (a := x.1) (b := y.1) (c := z.1) η θ i
  whiskerRight_id {x y} _ _ η := Bicategory.whiskerRight_id (a := x.1) (b := y.1) η
  whiskerRight_comp {x y z t} _ _ η g h :=
    Bicategory.whiskerRight_comp (a := x.1) (b := y.1) (c := z.1) (d := t.1) η g h
  whisker_assoc {x y z t} f _ _ η h :=
    Bicategory.whisker_assoc (a := x.1) (b := y.1) (c := z.1) (d := t.1) f η h
  whisker_exchange {x y z} _ _ _ _ η θ :=
    Bicategory.whisker_exchange (a := x.1) (b := y.1) (c := z.1) η θ
  pentagon {x y z t s} f g h i :=
    Bicategory.pentagon (a := x.1) (b := y.1) (c := z.1) (d := t.1) (e := s.1) f g h i
  triangle {x y z} f g := Bicategory.triangle (a := x.1) (b := y.1) (c := z.1) f g

/-- A family of objects that the action preserves. -/
abbrev IsInvariant (A : ModuleTwoCategory MC M) (P : M → Prop) : Prop :=
  ∀ (c : C) {m : M}, P m → P (A.actObj c m)

variable (A : ModuleTwoCategory MC M) {P : M → Prop} (hP : A.IsInvariant P)

namespace Restrict

/-- A 1-morphism and one of the part, as a 1-morphism of pairs. -/
abbrev pair {D : Type*} [Bicategory D] {x y : D × Part P} (f : x ⟶ y) :
    (x.1, x.2.1) ⟶ (y.1, y.2.1) :=
  Prod.mkHom (X₁ := x.1) (X₂ := y.1) (Y₁ := x.2.1) (Y₂ := y.2.1) f.1 f.2

/-- A 2-morphism and one of the part, as a 2-morphism of pairs. -/
abbrev pair₂ {D : Type*} [Bicategory D] {x y : D × Part P} {f g : x ⟶ y} (η : f ⟶ g) :
    pair f ⟶ pair g :=
  (η.1, η.2)

set_option backward.isDefEq.respectTransparency false in
/-- The action on the part. -/
@[reducible] def act : C × Part P ⥤ᵖ Part P where
  obj x := ⟨A.act.obj (x.1, x.2.1), hP x.1 x.2.2⟩
  map f := A.act.map (pair f)
  map₂ η := A.act.map₂ (pair₂ η)
  map₂_id f := A.act.map₂_id (pair f)
  map₂_comp η θ := A.act.map₂_comp (pair₂ η) (pair₂ θ)
  mapId x := A.act.mapId (x.1, x.2.1)
  mapComp f g := A.act.mapComp (pair f) (pair g)
  map₂_whisker_left f _ _ η := A.act.map₂_whisker_left (pair f) (pair₂ η)
  map₂_whisker_right η h := A.act.map₂_whisker_right (pair₂ η) (pair h)
  map₂_associator f g h := A.act.map₂_associator (pair f) (pair g) (pair h)
  map₂_left_unitor f := A.act.map₂_left_unitor (pair f)
  map₂_right_unitor f := A.act.map₂_right_unitor (pair f)

set_option backward.isDefEq.respectTransparency false in
/-- The associativity transformation of the part. -/
def assocHom : (MC.tensor.prod (Pseudofunctor.id (Part P))).comp (act A hP) ⟶
    (Prod.reassoc C C (Part P)).toPseudofunctor.comp
      (((Pseudofunctor.id C).prod (act A hP)).comp (act A hP)) where
  app x := A.assoc.hom.app (x.1, x.2.1)
  naturality f := A.assoc.hom.naturality (pair f)
  naturality_naturality η := A.assoc.hom.naturality_naturality (pair₂ η)
  naturality_id x := A.assoc.hom.naturality_id (x.1, x.2.1)
  naturality_comp f g := A.assoc.hom.naturality_comp (pair f) (pair g)

set_option backward.isDefEq.respectTransparency false in
/-- The unit transformation of the part. -/
def unitHom : (Prod.sectR MC.tensorUnit.unit (Part P)).toPseudofunctor.comp (act A hP) ⟶
    Pseudofunctor.id (Part P) where
  app x := A.unit.hom.app x.1
  naturality {x y} f := A.unit.hom.naturality (a := x.1) (b := y.1) f
  naturality_naturality {x y _ _} η :=
    A.unit.hom.naturality_naturality (a := x.1) (b := y.1) η
  naturality_id x := A.unit.hom.naturality_id x.1
  naturality_comp {x y z} f g :=
    A.unit.hom.naturality_comp (a := x.1) (b := y.1) (c := z.1) f g

/-- An equivalence of the 2-category between objects of the part is one of the part. -/
def partEquivalence {x y : Part P} (e : x.1 ≌ y.1) : x ≌ y where
  hom := e.hom
  inv := e.inv
  unit := e.unit
  counit := e.counit
  left_triangle := e.left_triangle

set_option backward.isDefEq.respectTransparency false in
/-- The components of the associativity transformation are equivalences. -/
theorem assocHom_isEquivalence :
    Pseudofunctor.StrongTrans.IsPseudonaturalEquivalence (assocHom A hP) := fun x =>
  ⟨partEquivalence (SumAction.equivalenceApp A.assoc (x.1, x.2.1)), rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The components of the unit transformation are equivalences. -/
theorem unitHom_isEquivalence :
    Pseudofunctor.StrongTrans.IsPseudonaturalEquivalence (unitHom A hP) := fun x =>
  ⟨partEquivalence (SumAction.equivalenceApp A.unit x.1), rfl⟩

/-- The action on the part with its associativity and unit. -/
def data : ActionData MC (Part P) where
  act := act A hP
  assoc := StatementNotions.equivalenceOfTrans (assocHom A hP) (assocHom_isEquivalence A hP)
  unit := StatementNotions.equivalenceOfTrans (unitHom A hP) (unitHom_isEquivalence A hP)

end Restrict

set_option backward.isDefEq.respectTransparency false in
/-- The module 2-category of the objects of an invariant family. -/
def restrict : ModuleTwoCategory MC (Part P) where
  toActionData := Restrict.data A hP
  pentagonator a b c m := A.pentagonator a b c m.1
  pentagonator_naturality {_ _ _ _ _ _ m m'} f g h x :=
    A.pentagonator_naturality (m := m.1) (m' := m'.1) f g h x
  lambda c m := A.lambda c m.1
  lambda_naturality {_ _ m m'} f x := A.lambda_naturality (m := m.1) (m' := m'.1) f x
  mu c m := A.mu c m.1
  mu_naturality {_ _ m m'} f x := A.mu_naturality (m := m.1) (m' := m'.1) f x
  associahedron a b c d m := A.associahedron a b c d m.1
  unitPrism₂ a c m := A.unitPrism₂ a c m.1
  unitPrism₃ a b m := A.unitPrism₃ a b m.1

end ModuleTwoCategory

open ModuleTwoCategory

namespace ModuleSplitting

section

variable (A : ModuleTwoCategory MC M) {P : M → Prop} (hP : A.IsInvariant P)

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion of a part as a pseudofunctor. -/
@[reducible] def inclusionFunctor : Part P ⥤ᵖ M where
  obj x := x.1
  map f := f
  map₂ η := η
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId x := Iso.refl (𝟙 x.1)
  mapComp {x y z} f g := Iso.refl (CategoryStruct.comp (X := x.1) (Y := y.1) (Z := z.1) f g)
  map₂_whisker_left {x y z} f _ _ η :=
    (Pseudofunctor.id M).map₂_whisker_left (a := x.1) (b := y.1) (c := z.1) f η
  map₂_whisker_right {x y z} _ _ η h :=
    (Pseudofunctor.id M).map₂_whisker_right (a := x.1) (b := y.1) (c := z.1) η h
  map₂_associator {x y z t} f g h :=
    (Pseudofunctor.id M).map₂_associator (a := x.1) (b := y.1) (c := z.1) (d := t.1) f g h
  map₂_left_unitor {x y} f := (Pseudofunctor.id M).map₂_left_unitor (a := x.1) (b := y.1) f
  map₂_right_unitor {x y} f := (Pseudofunctor.id M).map₂_right_unitor (a := x.1) (b := y.1) f

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion of a part commutes with the actions by identity 1-morphisms. -/
def inclusionχ : ((Pseudofunctor.id C).prod (inclusionFunctor (P := P))).comp A.act ⟶
    (A.restrict hP).act.comp (inclusionFunctor (P := P)) where
  app p := (idχ A).app (p.1, p.2.1)
  naturality f := (idχ A).naturality (Restrict.pair f)
  naturality_naturality η := (idχ A).naturality_naturality (Restrict.pair₂ η)
  naturality_id p := (idχ A).naturality_id (p.1, p.2.1)
  naturality_comp f g := (idχ A).naturality_comp (Restrict.pair f) (Restrict.pair g)

/-- The inclusion of a part without `ω` and `γ`. -/
def inclusionData : ModuleTwoFunctorData (A.restrict hP) A where
  toPseudofunctor := (inclusionFunctor (P := P))
  χ := inclusionχ A hP
  χ_isEquivalence p := idχ_isEquivalence A (p.1, p.2.1)

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion of a part as a module 2-functor. -/
def inclusion : ModuleTwoFunctor (A.restrict hP) A where
  toModuleTwoFunctorData := inclusionData A hP
  ω a b m := idω A a b m.1
  ω_naturality {_ _ _ _ m m'} f g x := idω_naturality A (m := m.1) (m' := m'.1) f g x
  γ m := idγ A m.1
  γ_naturality {m m'} x := idγ_naturality A (m := m.1) (m' := m'.1) x
  assoc_axiom a b c m := id_assoc_axiom A a b c m.1
  unit_axiom a m := id_unit_axiom A a m.1

end

section

variable (A : ModuleTwoCategory MC M) (B : ModuleTwoCategory MC N)

set_option backward.isDefEq.respectTransparency false in
/-- The projection of a direct sum to its first summand as a pseudofunctor. -/
@[reducible] def firstPartFunctor : M × N ⥤ᵖ M where
  obj x := x.1
  map f := f.1
  map₂ η := η.1
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId x := Iso.refl (𝟙 x.1)
  mapComp {x y z} f g := Iso.refl (CategoryStruct.comp (X := x.1) (Y := y.1) (Z := z.1) f.1 g.1)
  map₂_whisker_left {x y z} f _ _ η :=
    (Pseudofunctor.id M).map₂_whisker_left (a := x.1) (b := y.1) (c := z.1) f.1 η.1
  map₂_whisker_right {x y z} _ _ η h :=
    (Pseudofunctor.id M).map₂_whisker_right (a := x.1) (b := y.1) (c := z.1) η.1 h.1
  map₂_associator {x y z t} f g h :=
    (Pseudofunctor.id M).map₂_associator (a := x.1) (b := y.1) (c := z.1) (d := t.1) f.1 g.1 h.1
  map₂_left_unitor {x y} f := (Pseudofunctor.id M).map₂_left_unitor (a := x.1) (b := y.1) f.1
  map₂_right_unitor {x y} f := (Pseudofunctor.id M).map₂_right_unitor (a := x.1) (b := y.1) f.1

set_option backward.isDefEq.respectTransparency false in
/-- The projection of a direct sum to its first summand commutes with the actions by
identity 1-morphisms. -/
def firstPartχ : ((Pseudofunctor.id C).prod (firstPartFunctor (M := M) (N := N))).comp A.act ⟶
    (sumAction A B).act.comp (firstPartFunctor (M := M) (N := N)) where
  app p := (idχ A).app (p.1, p.2.1)
  naturality f := (idχ A).naturality (f.1 ×ₘ f.2.1)
  naturality_naturality {x y f g} η := (idχ A).naturality_naturality (a := (x.1, x.2.1))
    (b := (y.1, y.2.1)) (f := f.1 ×ₘ f.2.1) (g := g.1 ×ₘ g.2.1) (η.1 ×ₘ η.2.1)
  naturality_id p := (idχ A).naturality_id (p.1, p.2.1)
  naturality_comp f g := (idχ A).naturality_comp (f.1 ×ₘ f.2.1) (g.1 ×ₘ g.2.1)

/-- The projection of a direct sum to its first summand without `ω` and `γ`. -/
def firstPartData : ModuleTwoFunctorData (sumAction A B) A where
  toPseudofunctor := (firstPartFunctor (M := M) (N := N))
  χ := firstPartχ A B
  χ_isEquivalence p := idχ_isEquivalence A (p.1, p.2.1)

set_option backward.isDefEq.respectTransparency false in
/-- The projection of a direct sum to its first summand as a module 2-functor. -/
def firstPart : ModuleTwoFunctor (sumAction A B) A where
  toModuleTwoFunctorData := firstPartData A B
  ω a b m := idω A a b m.1
  ω_naturality {_ _ _ _ m m'} f g x := idω_naturality A (m := m.1) (m' := m'.1) f g x.1
  γ m := idγ A m.1
  γ_naturality {m m'} x := idγ_naturality A (m := m.1) (m' := m'.1) x.1
  assoc_axiom a b c m := id_assoc_axiom A a b c m.1
  unit_axiom a m := id_unit_axiom A a m.1

end

section

variable (A : ModuleTwoCategory MC M) (B : ModuleTwoCategory MC N)

set_option backward.isDefEq.respectTransparency false in
/-- The projection of a direct sum to its second summand as a pseudofunctor. -/
@[reducible] def secondPartFunctor : M × N ⥤ᵖ N where
  obj x := x.2
  map f := f.2
  map₂ η := η.2
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId x := Iso.refl (𝟙 x.2)
  mapComp {x y z} f g := Iso.refl (CategoryStruct.comp (X := x.2) (Y := y.2) (Z := z.2) f.2 g.2)
  map₂_whisker_left {x y z} f _ _ η :=
    (Pseudofunctor.id N).map₂_whisker_left (a := x.2) (b := y.2) (c := z.2) f.2 η.2
  map₂_whisker_right {x y z} _ _ η h :=
    (Pseudofunctor.id N).map₂_whisker_right (a := x.2) (b := y.2) (c := z.2) η.2 h.2
  map₂_associator {x y z t} f g h :=
    (Pseudofunctor.id N).map₂_associator (a := x.2) (b := y.2) (c := z.2) (d := t.2) f.2 g.2 h.2
  map₂_left_unitor {x y} f := (Pseudofunctor.id N).map₂_left_unitor (a := x.2) (b := y.2) f.2
  map₂_right_unitor {x y} f := (Pseudofunctor.id N).map₂_right_unitor (a := x.2) (b := y.2) f.2

set_option backward.isDefEq.respectTransparency false in
/-- The projection of a direct sum to its second summand commutes with the actions by
identity 1-morphisms. -/
def secondPartχ : ((Pseudofunctor.id C).prod (secondPartFunctor (M := M) (N := N))).comp B.act ⟶
    (sumAction A B).act.comp (secondPartFunctor (M := M) (N := N)) where
  app p := (idχ B).app (p.1, p.2.2)
  naturality f := (idχ B).naturality (f.1 ×ₘ f.2.2)
  naturality_naturality {x y f g} η := (idχ B).naturality_naturality (a := (x.1, x.2.2))
    (b := (y.1, y.2.2)) (f := f.1 ×ₘ f.2.2) (g := g.1 ×ₘ g.2.2) (η.1 ×ₘ η.2.2)
  naturality_id p := (idχ B).naturality_id (p.1, p.2.2)
  naturality_comp f g := (idχ B).naturality_comp (f.1 ×ₘ f.2.2) (g.1 ×ₘ g.2.2)

/-- The projection of a direct sum to its second summand without `ω` and `γ`. -/
def secondPartData : ModuleTwoFunctorData (sumAction A B) B where
  toPseudofunctor := (secondPartFunctor (M := M) (N := N))
  χ := secondPartχ A B
  χ_isEquivalence p := idχ_isEquivalence B (p.1, p.2.2)

set_option backward.isDefEq.respectTransparency false in
/-- The projection of a direct sum to its second summand as a module 2-functor. -/
def secondPart : ModuleTwoFunctor (sumAction A B) B where
  toModuleTwoFunctorData := secondPartData A B
  ω a b m := idω B a b m.2
  ω_naturality {_ _ _ _ m m'} f g x := idω_naturality B (m := m.2) (m' := m'.2) f g x.2
  γ m := idγ B m.2
  γ_naturality {m m'} x := idγ_naturality B (m := m.2) (m' := m'.2) x.2
  assoc_axiom a b c m := id_assoc_axiom B a b c m.2
  unit_axiom a m := id_unit_axiom B a m.2

end

section Local

variable [∀ a b : M, Preadditive (a ⟶ b)]

/-- A direct sum of two objects as a decomposition into a family. -/
def decompositionOfSum (a : Bool → M) (S : BinaryDirectSum (a true) (a false)) :
    Reduction.Decomposition a S.pt where
  ι := fun j => match j with | true => S.ι₁ | false => S.ι₂
  π := fun j => match j with | true => S.π₁ | false => S.π₂
  ιπ := fun j => match j with | true => S.ιπ₁ | false => S.ιπ₂
  isZero_ιπ := fun {i j} h => match i, j, h with
    | true, false, _ => S.isZero_ι₁_π₂
    | false, true, _ => S.isZero_ι₂_π₁
    | true, true, h => absurd rfl h
    | false, false, h => absurd rfl h
  s := fun j => match j with
    | true => S.biconeIso.inv ≫ S.bicone.fst
    | false => S.biconeIso.inv ≫ S.bicone.snd
  r := fun j => match j with
    | true => S.bicone.inl ≫ S.biconeIso.hom
    | false => S.bicone.inr ≫ S.biconeIso.hom
  total := by
    have := congrArg (fun m => S.biconeIso.inv ≫ m ≫ S.biconeIso.hom)
      (IsBilimit.binary_total S.isBilimit)
    simpa [Fintype.sum_bool, Preadditive.add_comp, Preadditive.comp_add] using this

/-- A 1-morphism to a direct sum with zero second component comes from the first summand. -/
theorem isEquivalence_postcomp_ι₁ [IsLocallyAdditive M] {p p' q' : M} (S : BinaryDirectSum p' q')
    (h : ∀ f : p ⟶ q', IsZero f) : (postcomp p S.ι₁).IsEquivalence := by
  have := isEquivalence_postcomp_π₁ S h
  have : (postcomp p S.ι₁ ⋙ postcomp p S.π₁).IsEquivalence :=
    Functor.isEquivalence_of_iso (associatorNatIsoLeft p S.ι₁ S.π₁ ≪≫
      (postcomposing p p' p').mapIso S.ιπ₁ ≪≫ rightUnitorNatIso p p').symm
  exact Functor.isEquivalence_of_comp_right (postcomp p S.ι₁) (postcomp p S.π₁)

end Local

/-- A pointwise sum of module 2-functors is a local equivalence when these are jointly one and every
1-morphism from a summand to a sum comes from the same summand. -/
theorem isEquivalence_mapFunctor {A : ModuleTwoCategory MC M}
    {B : ModuleTwoCategory MC N} {J : Type*} {F : J → ModuleTwoFunctor A B}
    (S : ModuleTwoFunctor.PointwiseSum F)
    (x y : M) (h : ∀ j, (postcomp ((F j).obj x) (S.left y j)).IsEquivalence)
    (h₂ : ∀ f g : x ⟶ y, Function.Bijective fun (φ : f ⟶ g) (j : J) => (F j).map₂ φ)
    (h₁ : ∀ u : ∀ j, (F j).obj x ⟶ (F j).obj y, ∃ f : x ⟶ y, ∀ j, Nonempty ((F j).map f ≅ u j)) :
    (S.sumModule.toPseudofunctor.mapFunctor x y).IsEquivalence where
  faithful := ⟨fun {f g φ φ'} e => (h₂ f g).1 <| funext fun j => by
    have e' : S.map₂ φ = S.map₂ φ' := e
    have s := S.squareComm_map₂ φ j
    rw [e'] at s
    exact (postcomp ((F j).obj x) (S.left y j)).map_injective
      ((cancel_epi (S.sq f j).hom).1 (s.symm.trans (S.squareComm_map₂ φ' j)))⟩
  full := ⟨fun {f g} t => by
    have t' : S.map f ⟶ S.map g := t
    choose s hs using fun j => (postcomp ((F j).obj x) (S.left y j)).map_surjective
      (X := (F j).map f) (Y := (F j).map g) ((S.sq f j).inv ≫ S.left x j ◁ t ≫ (S.sq g j).hom)
    obtain ⟨φ, hφ⟩ := (h₂ f g).2 s
    refine ⟨φ, (S.cover x).squareComm_unique (S.squareComm_map₂ φ) fun j => ?_⟩
    have e : (F j).map₂ φ ▷ S.left y j =
        (S.sq f j).inv ≫ S.left x j ◁ t ≫ (S.sq g j).hom :=
      (congrArg (· ▷ S.left y j) (congrFun hφ j)).trans (hs j)
    exact ((Iso.eq_inv_comp _).1 e).symm⟩
  essSurj := ⟨fun v => by
    choose f hf using h₁ fun j =>
      (postcomp ((F j).obj x) (S.left y j)).objPreimage (S.left x j ≫ v)
    obtain ⟨e, -⟩ := (S.cover x).exists_whiskerLeftIso (f := S.map f) (g := v) fun j =>
      S.sq f j ≪≫ whiskerRightIso (hf j).some (S.left y j) ≪≫
        (postcomp ((F j).obj x) (S.left y j)).objObjPreimageIso (S.left x j ≫ v)
    exact ⟨f, ⟨e⟩⟩⟩

end ModuleSplitting

section Splitting

variable (k : Type w) [Field k] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, CategoryTheory.Linear k (a ⟶ b)] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, CategoryTheory.Linear k (a ⟶ b)] [HasFiniteDirectSums M]
  {A : ModuleTwoCategory MC M} [A.IsLinear k] {P Q : M → Prop}

open Reduction ModuleTwoFunctor ModuleSplitting in
include k in
/-- **A module 2-category that splits is the direct sum of its two parts**: there is an equivalence
of module 2-categories from the direct sum of the two invariant parts to the whole. -/
theorem exists_equivalence_of_isSplitting (h : A.IsSplitting P Q) :
    ∃ F : ModuleTwoFunctor (sumAction (A.restrict h.act_left) (A.restrict h.act_right)) A,
      F.toPseudofunctor.IsBiequivalence := by
  let A₁ := A.restrict h.act_left
  let A₂ := A.restrict h.act_right
  let G : Bool → ModuleTwoFunctor (sumAction A₁ A₂) A := fun j => match j with
    | true => (firstPart A₁ A₂).comp (inclusion A h.act_left)
    | false => (secondPart A₁ A₂).comp (inclusion A h.act_right)
  let T (x : Part P × Part Q) : BinaryDirectSum ((G true).obj x) ((G false).obj x) :=
    (HasFiniteDirectSums.nonempty_binaryDirectSum _ _).some
  let E (x : Part P × Part Q) := decompositionOfSum (fun j => (G j).obj x) (T x)
  let S : PointwiseSum G := ⟨fun x => (T x).pt, fun x j => (E x).ι j, fun x => (E x).isCover,
    fun c x => (A.actDecomposition k c (E x)).isCover⟩
  refine ⟨S.sumModule, fun m => ?_, fun x y => isEquivalence_mapFunctor S x y ?_ ?_ ?_⟩
  · obtain ⟨p, q, S₀, hp, hq, ⟨e⟩⟩ := h.exists_directSum m
    let x : Part P × Part Q := (⟨p, hp⟩, ⟨q, hq⟩)
    let E₀ := decompositionOfSum (fun j => (G j).obj x) S₀
    obtain ⟨v, σ, -⟩ := (E x).isCover.exists_square (fun j => 𝟙 ((G j).obj x)) E₀.ι
    obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := Bicategory.IsEquivalence.comp
      ((E x).isCover.isEquivalence E₀.isCover
        (fun j => ⟨𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩) σ)
      (⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩ : Bicategory.IsEquivalence e.hom)
    exact ⟨x, ⟨.mkOfAdjointifyCounit η ε⟩⟩
  · rintro (_ | _)
    · exact isEquivalence_postcomp_ι₁ (swapSum (T y)) fun f => h.isZero_of_right f x.2.2 y.1.2
    · exact isEquivalence_postcomp_ι₁ (T y) fun f => h.isZero_of_left f x.1.2 y.2.2
  · exact fun f g => ⟨fun φ φ' e => Prod.ext (congrFun e true) (congrFun e false),
      fun s => ⟨(s true, s false), funext fun j => by cases j <;> rfl⟩⟩
  · exact fun u => ⟨(u true, u false), fun j => match j with
      | true => ⟨Iso.refl _⟩
      | false => ⟨Iso.refl _⟩⟩

include k in
/-- **A nonzero module 2-category that is not indecomposable is equivalent to a direct sum of two
nonzero ones**: the converse of `not_isIndecomposable_of_equivalence_directSum`. -/
theorem exists_equivalence_of_not_isIndecomposable (hM : ∃ m : M, ¬IsZero (𝟙 m))
    (h : ¬A.IsIndecomposable) :
    ∃ (P Q : M → Prop) (hP : A.IsInvariant P) (hQ : A.IsInvariant Q),
      (∃ m, P m ∧ ¬IsZero (𝟙 m)) ∧ (∃ m, Q m ∧ ¬IsZero (𝟙 m)) ∧
        ∃ F : ModuleTwoFunctor (sumAction (A.restrict hP) (A.restrict hQ)) A,
          F.toPseudofunctor.IsBiequivalence := by
  simp only [ModuleTwoCategory.IsIndecomposable, not_and, not_forall, not_or] at h
  obtain ⟨P, Q, hPQ, ⟨p, hp, hp'⟩, q, hq, hq'⟩ := h hM
  exact ⟨P, Q, hPQ.act_left, hPQ.act_right, ⟨p, hp, hp'⟩, ⟨q, hq, hq'⟩,
    exists_equivalence_of_isSplitting k hPQ⟩

end Splitting

end HigherFusion
