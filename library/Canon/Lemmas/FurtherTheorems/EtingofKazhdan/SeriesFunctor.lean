/-
Functors and comonoids for categories of formal series.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.SeriesEval
import Canon.Lemmas.Quantization.DrinfeldYetter.Category
import Canon.Lemmas.Quantization.OplaxComonoid

/-!
# Functors between categories of formal series

An additive functor acts on the coefficients of formal series.  The functor between the categories
of formal series is oplax monoidal and commutes with the braidings if the given functor does.  A
comonoid is a comonoid with constant structure maps in the category of formal series.

Morphisms that annihilate two endomorphisms absorb the values of a Drinfeld associator at them.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.Series.functor`: the functor between categories of formal series.
* `FurtherTheorems.EtingofKazhdan.Series.comonObj`: a comonoid with constant structure maps.
-/

noncomputable section

universe v u v' u' w

open CategoryTheory MonoidalCategory PowerSeries Associator Functor.OplaxMonoidal
open scoped ComonObj Polynomial

namespace FurtherTheorems.EtingofKazhdan.Series

variable {C : Type u} [Category.{v} C] [Preadditive C] {D : Type u'} [Category.{v'} D]
  [Preadditive D]

/-- A functor applied to the coefficients of formal series. -/
@[simps]
def functor (F : C ⥤ D) [F.Additive] : Series C ⥤ Series D where
  obj X := ⟨F.obj X.obj⟩
  map f := ⟨fun n => F.map (f.coeff n)⟩
  map_id X := by
    ext n
    cases n with
    | zero => simp
    | succ n =>
      exact (congrArg F.map (coeff_const_succ (𝟙 X.obj) n)).trans
        ((F.map_zero _ _).trans (coeff_const_succ (𝟙 (F.obj X.obj)) n).symm)
  map_comp f g := by
    ext n
    simp [coeff_comp, F.map_sum]

/-- A functor applied to a constant series. -/
theorem functor_map_const {F : C ⥤ D} [F.Additive] {X Y : Series C} (f : X.obj ⟶ Y.obj) :
    (functor F).map (const f : X ⟶ Y) =
      (const (F.map f) : (functor F).obj X ⟶ (functor F).obj Y) := by
  ext n
  cases n
  · exact (congrArg F.map (coeff_const_zero f)).trans (coeff_const_zero (F.map f)).symm
  · exact (congrArg F.map (coeff_const_succ f _)).trans
      ((F.map_zero _ _).trans (coeff_const_succ (F.map f) _).symm)

section Linear

variable (F : C ⥤ D) [F.Additive]

instance : (functor F).Additive where
  map_add := hom_ext fun _ => F.map_add

instance {k : Type*} [CommRing k] [Linear k C] [Linear k D] [F.Linear k] :
    (functor F).Linear k[X] where
  map_smul {X Y} f p := map_aeval (shift k X Y) (shift k ((functor F).obj X) ((functor F).obj Y))
    { toFun := (functor F).map
      map_add' := fun _ _ => (functor F).map_add
      map_smul' := fun a f => hom_ext fun n => F.map_smul a (f.coeff n) }
    (fun f => hom_ext fun n => by cases n with
      | zero => exact F.map_zero _ _
      | succ n => rfl) p f

end Linear

/-! ### Values of a Drinfeld associator -/

section Eval

variable {k : Type w} [CommRing k] [Algebra ℚ k] [Linear k C]

section Absorb

variable {X Y : Series C} {f : X.obj ⟶ Y.obj}

/-- A morphism that annihilates two endomorphisms absorbs the value of a Drinfeld associator at
them. -/
theorem const_comp_eval (Φ : LieBialgebra.UnitAssociator k) {a b : End Y.obj} (ha : f ≫ a = 0)
    (hb : f ≫ b = 0) : (const f : X ⟶ Y) ≫ ofPowerSeries (eval Φ.1 a b) = const f := by
  rw [← eval_comp_const (a := (0 : End X.obj)) (b := (0 : End X.obj))
    (Limits.zero_comp.trans ha.symm) (Limits.zero_comp.trans hb.symm),
    eval_zero_zero Φ.2.groupLike.component_zero, ofPowerSeries_one, Category.id_comp]

variable (k) in
/-- A morphism that annihilates an endomorphism absorbs its exponential series. -/
theorem const_comp_halfExp {a : End Y.obj} (ha : f ≫ a = 0) :
    (const f : X ⟶ Y) ≫ ofPowerSeries (halfExp k a) = const f := by
  rw [← halfExp_comp_const k (a := (0 : End X.obj)) (Limits.zero_comp.trans ha.symm),
    halfExp_zero, ofPowerSeries_one, Category.id_comp]

/-- A morphism that two endomorphisms annihilate absorbs the value of a Drinfeld associator at
them. -/
theorem eval_comp_const_of_eq_zero (Φ : LieBialgebra.UnitAssociator k) {a b : End X.obj}
    (ha : a ≫ f = 0) (hb : b ≫ f = 0) :
    ofPowerSeries (eval Φ.1 a b) ≫ (const f : X ⟶ Y) = const f := by
  rw [eval_comp_const (a' := (0 : End Y.obj)) (b' := (0 : End Y.obj))
    (ha.trans Limits.comp_zero.symm) (hb.trans Limits.comp_zero.symm),
    eval_zero_zero Φ.2.groupLike.component_zero, ofPowerSeries_one, Category.comp_id]

variable (k) in
/-- A morphism that an endomorphism annihilates absorbs its exponential series. -/
theorem halfExp_comp_const_of_eq_zero {a : End X.obj} (ha : a ≫ f = 0) :
    ofPowerSeries (halfExp k a) ≫ (const f : X ⟶ Y) = const f := by
  rw [halfExp_comp_const k (a' := (0 : End Y.obj)) (ha.trans Limits.comp_zero.symm),
    halfExp_zero, ofPowerSeries_one, Category.comp_id]

end Absorb

variable [Linear k D] {F : C ⥤ D} [F.Additive] [F.Linear k] {X : Series C} {Z : Series D}
  {f : F.obj X.obj ⟶ Z.obj}

/-- A functor applied to the value of a Drinfeld associator at two endomorphisms whose images
annihilate a morphism. -/
theorem functor_map_eval_comp (Φ : LieBialgebra.UnitAssociator k) {a b : End X.obj}
    (ha : F.map a ≫ f = 0) (hb : F.map b ≫ f = 0) :
    (functor F).map (ofPowerSeries (eval Φ.1 a b) : X ⟶ X) ≫ (const f : (functor F).obj X ⟶ Z) =
      const f :=
  (congrArg (· ≫ const f) (congrArg ofPowerSeries (map_eval (endAlgHom k F X.obj) Φ.1 a b))).trans
    (eval_comp_const_of_eq_zero Φ (X := (functor F).obj X) ha hb)

variable (k) in
/-- A functor applied to the exponential series of an endomorphism whose image annihilates a
morphism. -/
theorem functor_map_halfExp_comp {a : End X.obj} (ha : F.map a ≫ f = 0) :
    (functor F).map (ofPowerSeries (halfExp k a) : X ⟶ X) ≫ (const f : (functor F).obj X ⟶ Z) =
      const f :=
  (congrArg (· ≫ const f) (congrArg ofPowerSeries (map_halfExp k (endAlgHom k F X.obj) a))).trans
    (halfExp_comp_const_of_eq_zero k (X := (functor F).obj X) ha)

end Eval

/-! ### Monoidal functors and comonoids -/

variable [MonoidalCategory C] [MonoidalPreadditive C]

/-- A comonoid, with constant structure maps. -/
@[instance_reducible]
def comonObj (X : Series C) [ComonObj X.obj] : ComonObj X where
  counit := const ε[X.obj]
  comul := const Δ[X.obj]
  counit_comul := by
    rw [const_whiskerRight]
    exact (const_comp_const _ _).trans (congrArg const (ComonObj.counit_comul X.obj))
  comul_counit := by
    rw [whiskerLeft_const]
    exact (const_comp_const _ _).trans (congrArg const (ComonObj.comul_counit X.obj))
  comul_assoc := by
    rw [whiskerLeft_const, const_whiskerRight]
    exact (const_comp_const _ _).trans <| (congrArg const (ComonObj.comul_assoc X.obj)).trans <|
      (const_comp_const _ _).symm.trans (congrArg (_ ≫ ·) (const_comp_const _ _).symm)

variable [MonoidalCategory D] [MonoidalPreadditive D] (F : C ⥤ D) [F.Additive] [F.OplaxMonoidal]

instance : (functor F).OplaxMonoidal where
  η := const (η F)
  δ X Y := const (δ F X.obj Y.obj)
  δ_natural_left {X Y} f X' := hom_ext fun n =>
    (coeff_const_comp _ _ n).trans <| (δ_natural_left F (f.coeff n) X'.obj).trans
      (coeff_comp_const (X := (functor F).obj (X ⊗ X')) (Y := (functor F).obj (Y ⊗ X'))
        ((functor F).map (f ▷ X')) _ n).symm
  δ_natural_right {X Y} X' f := hom_ext fun n =>
    (coeff_const_comp _ _ n).trans <| (δ_natural_right F X'.obj (f.coeff n)).trans
      (coeff_comp_const (X := (functor F).obj (X' ⊗ X)) (Y := (functor F).obj (X' ⊗ Y))
        ((functor F).map (X' ◁ f)) _ n).symm
  oplax_associativity X Y Z := by
    let U : Series D := ⟨F.obj X.obj⟩
    let V : Series D := ⟨F.obj Y.obj⟩
    let W : Series D := ⟨F.obj Z.obj⟩
    have h₂ : (const (δ F X.obj Y.obj) : (⟨F.obj (X.obj ⊗ Y.obj)⟩ : Series D) ⟶ U ⊗ V) ▷ W =
        const (δ F X.obj Y.obj ▷ F.obj Z.obj) := const_whiskerRight _ _
    have h₃ : U ◁ (const (δ F Y.obj Z.obj) : (⟨F.obj (Y.obj ⊗ Z.obj)⟩ : Series D) ⟶ V ⊗ W) =
        const (F.obj X.obj ◁ δ F Y.obj Z.obj) := whiskerLeft_const _ _
    change const (δ F (X.obj ⊗ Y.obj) Z.obj) ≫ const (δ F X.obj Y.obj) ▷ W ≫
        const (α_ (F.obj X.obj) (F.obj Y.obj) (F.obj Z.obj)).hom =
      (functor F).map (const (α_ X.obj Y.obj Z.obj).hom) ≫
        const (δ F X.obj (Y.obj ⊗ Z.obj)) ≫ U ◁ const (δ F Y.obj Z.obj)
    rw [h₂, h₃, functor_map_const]
    exact (congrArg (_ ≫ ·) (const_comp_const _ _)).trans <| (const_comp_const _ _).trans <|
      (congrArg const (associativity F X.obj Y.obj Z.obj)).trans <|
        (const_comp_const _ _).symm.trans (congrArg (_ ≫ ·) (const_comp_const _ _).symm)
  oplax_left_unitality X := by
    let U : Series D := ⟨F.obj X.obj⟩
    have h₁ : (const (η F) : (⟨F.obj (𝟙_ C)⟩ : Series D) ⟶ 𝟙_ _) ▷ U =
        const (η F ▷ F.obj X.obj) := const_whiskerRight _ _
    change const (λ_ (F.obj X.obj)).inv =
      (functor F).map (const (λ_ X.obj).inv) ≫ const (δ F (𝟙_ C) X.obj) ≫ const (η F) ▷ U
    rw [h₁, functor_map_const]
    exact (congrArg const (left_unitality F X.obj)).trans <|
      (const_comp_const _ _).symm.trans (congrArg (_ ≫ ·) (const_comp_const _ _).symm)
  oplax_right_unitality X := by
    let U : Series D := ⟨F.obj X.obj⟩
    have h₁ : U ◁ (const (η F) : (⟨F.obj (𝟙_ C)⟩ : Series D) ⟶ 𝟙_ _) =
        const (F.obj X.obj ◁ η F) := whiskerLeft_const _ _
    change const (ρ_ (F.obj X.obj)).inv =
      (functor F).map (const (ρ_ X.obj).inv) ≫ const (δ F X.obj (𝟙_ C)) ≫ U ◁ const (η F)
    rw [h₁, functor_map_const]
    exact (congrArg const (right_unitality F X.obj)).trans <|
      (const_comp_const _ _).symm.trans (congrArg (_ ≫ ·) (const_comp_const _ _).symm)

/-- The functor between categories of formal series commutes with the braidings if the given one
does. -/
theorem isBraidedOplax_functor [BraidedCategory C] [BraidedCategory D] {F : C ⥤ D} [F.Additive]
    [F.OplaxMonoidal] (hF : Quantization.IsBraidedOplax F) :
    Quantization.IsBraidedOplax (functor F) := fun X Y => by
  have h : (functor F).map (β_ X Y).hom = const (F.map (β_ X.obj Y.obj).hom) :=
    functor_map_const _
  rw [h]
  exact (const_comp_const _ _).trans <| (congrArg const (hF X.obj Y.obj)).trans
    (const_comp_const _ _).symm

end FurtherTheorems.EtingofKazhdan.Series

end
