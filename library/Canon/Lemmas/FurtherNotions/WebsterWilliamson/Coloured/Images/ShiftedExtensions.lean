import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedShift
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedSingle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.InverseImageCoherence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ShiftedMaps
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Extensions as maps between shifted objects

An extension of degree `n` is a map `P[s] ⟶ Q[s + n]` in the bounded below derived category, for
every integer `s`. The product of extensions is the composition of maps, and exact functors act on
both in the same way.

## Main definitions

* `FurtherNotions.WebsterWilliamson.extShift x h`: the extension `x` as a map between shifted objects.
* `FurtherNotions.WebsterWilliamson.shiftSingleIso F s P`: an exact functor on a shifted object.

## Main results

* `FurtherNotions.WebsterWilliamson.extShift_comp`: products.
* `FurtherNotions.WebsterWilliamson.bijective_extShift`: all maps between shifted objects are of this
  form.
* `FurtherNotions.WebsterWilliamson.map_extShift`: the action of an exact functor.
-/

open CategoryTheory Limits Abelian DerivedCategory StatementNotions.WebsterWilliamson

universe w w'

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section ShiftedHom

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] {X Y Z : C} {a : ℤ}

/-- A fully faithful functor is bijective on the maps of every degree. -/
theorem bijective_map_shiftedHom (F : C ⥤ D) [F.CommShift ℤ] [F.Full] [F.Faithful] :
    Function.Bijective fun f : ShiftedHom X Y a ↦ f.map F :=
  (((F.commShiftIso a).app Y).homToEquiv.bijective).comp
    ((Functor.FullyFaithful.ofFullyFaithful F).map_bijective _ _)

variable {s s' : ℤ} (h : s + a = s') (f : ShiftedHom X Y a)

/-- The maps of degree `a` are the maps between shifts whose degrees differ by `a`. -/
theorem bijective_between : Function.Bijective fun f : ShiftedHom X Y a ↦ between f h :=
  ((shiftFunctorAdd' C a s s' (by rw [add_comm, h])).symm.app Y).homToEquiv.bijective.comp
    ((shiftEquiv C s).fullyFaithfulFunctor.map_bijective _ _)

/-- A map of degree `a` as a map between shifts, followed by the shift of a map. -/
theorem between_comp_shift (g : Y ⟶ Z) :
    between f h ≫ g⟦s'⟧' = between (f ≫ g⟦a⟧' : ShiftedHom X Z a) h := by
  rw [between, between, Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) ((shiftFunctorAdd' C a s s' (by rw [add_comm, h])).inv.naturality g).symm

/-- The shift of a map, followed by a map of degree `a` as a map between shifts. -/
theorem shift_comp_between (g : Z ⟶ X) :
    g⟦s⟧' ≫ between f h = between (g ≫ f : ShiftedHom Z Y a) h := by
  rw [between, between, Functor.map_comp, Category.assoc]

/-- A map of degree zero as a map between shifts. -/
theorem between_mk₀ (ha : a = 0) (f : X ⟶ Y) (h : s + a = s) :
    between (.mk₀ a ha f) h = f⟦s⟧' := by
  subst ha
  rw [between, shiftFunctorAdd'_zero_add_inv_app, ← Functor.map_comp]
  simp [ShiftedHom.mk₀, shiftFunctorZero']

/-- A functor on the composite of a map of degree `a` and a map. -/
theorem map_comp_shift (F : C ⥤ D) [F.CommShift ℤ] (g : Y ⟶ Z) :
    ShiftedHom.map (f ≫ g⟦a⟧' : ShiftedHom X Z a) F = f.map F ≫ (F.map g)⟦a⟧' := by
  simp [ShiftedHom.map]

/-- A functor on the composite of a map and a map of degree `a`. -/
theorem map_precomp (F : C ⥤ D) [F.CommShift ℤ] (g : Z ⟶ X) :
    ShiftedHom.map (g ≫ f : ShiftedHom Z Y a) F = F.map g ≫ f.map F := by
  simp [ShiftedHom.map]

end ShiftedHom

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C] [HasExt.{w} A] [HasExt.{w'} B] [HasDerivedCategory A] [HasDerivedCategory B]
  [HasDerivedCategory C] {P Q V : A} {m n : ℕ}

/-- An extension as a map in the bounded below derived category. -/
def extPlus (x : Ext P Q n) :
    ShiftedHom ((Plus.singleFunctor A 0).obj P) ((Plus.singleFunctor A 0).obj Q) (n : ℤ) :=
  Plus.ι.preimage (X := (Plus.singleFunctor A 0).obj P)
    (x.hom ≫ (Plus.ι.commShiftIso (n : ℤ)).inv.app ((Plus.singleFunctor A 0).obj Q))

/-- The image of an extension in the derived category. -/
theorem map_extPlus (x : Ext P Q n) : (extPlus x).map Plus.ι = x.hom := by
  have h : Plus.ι.map (extPlus x) = _ := Plus.ι.map_preimage _
  rw [ShiftedHom.map, h]
  exact (Category.assoc _ _ _).trans ((congrArg (x.hom ≫ ·)
    ((Plus.ι.commShiftIso (n : ℤ)).inv_hom_id_app _)).trans (Category.comp_id _))

/-- A map as an extension of degree zero. -/
theorem extPlus_mk₀ (f : P ⟶ Q) :
    extPlus (Ext.mk₀ f) = .mk₀ _ Nat.cast_zero ((Plus.singleFunctor A 0).map f) :=
  (bijective_map_shiftedHom Plus.ι).1 ((map_extPlus _).trans ((Ext.mk₀_hom f).trans
    (ShiftedHom.map_mk₀ _ _ ((Plus.singleFunctor A 0).map f) Plus.ι).symm))

/-- The product of extensions is the composition in the derived category. -/
theorem extPlus_comp (x : Ext P Q m) (y : Ext Q V n) {p : ℕ} (h : m + n = p) :
    extPlus (x.comp y h) = (extPlus x).comp (extPlus y) (show (n : ℤ) + m = p by lia) := by
  refine (bijective_map_shiftedHom Plus.ι).1
    ((map_extPlus _).trans (Eq.trans ?_ (ShiftedHom.map_comp ..).symm))
  rw [map_extPlus, map_extPlus]
  exact Ext.comp_hom ..

/-- The sum of extensions is the sum in the derived category. -/
theorem extPlus_add (x y : Ext P Q n) : extPlus (x + y) = extPlus x + extPlus y := by
  refine (bijective_map_shiftedHom Plus.ι).1
    ((map_extPlus _).trans (Eq.trans ?_ (ShiftedHom.map_add ..).symm))
  rw [map_extPlus, map_extPlus]
  exact Ext.add_hom ..

/-- The maps between single objects in the derived category are the extensions. -/
theorem bijective_extPlus : Function.Bijective (extPlus : Ext P Q n → _) :=
  (Function.Bijective.of_comp_iff' (bijective_map_shiftedHom Plus.ι) _).1
    ((congrArg Function.Bijective (funext map_extPlus)).mpr Ext.homEquiv.bijective)

section Shift

variable {s s' s'' : ℤ}

/-- An extension as a map between shifted objects. -/
def extShift (x : Ext P Q n) (h : s + n = s') :
    ((Plus.singleFunctor A 0).obj P)⟦s⟧ ⟶ ((Plus.singleFunctor A 0).obj Q)⟦s'⟧ :=
  between (extPlus x) h

/-- A map as an extension of degree zero, between shifted objects. -/
theorem extShift_mk₀ (f : P ⟶ Q) (h : s + (0 : ℕ) = s) :
    extShift (Ext.mk₀ f) h = ((Plus.singleFunctor A 0).map f)⟦s⟧' :=
  (congrArg (between · h) (extPlus_mk₀ f)).trans (between_mk₀ ..)

/-- The product of extensions, as maps between shifted objects. -/
theorem extShift_comp (x : Ext P Q m) (y : Ext Q V n) {p : ℕ} (hp : m + n = p) (h : s + m = s')
    (h' : s' + n = s'') : extShift x h ≫ extShift y h' =
      extShift (x.comp y hp) (show s + p = s'' by lia) := by
  rw [extShift, extShift, between_comp _ _ (show (n : ℤ) + m = p by lia), ← extPlus_comp]
  rfl

/-- The sum of extensions, as maps between shifted objects. -/
theorem extShift_add (x y : Ext P Q n) (h : s + n = s') :
    extShift (x + y) h = extShift x h + extShift y h :=
  (congrArg (between · h) (extPlus_add x y)).trans (between_add ..)

/-- The zero extension, as a map between shifted objects. -/
theorem extShift_zero (h : s + n = s') : extShift (0 : Ext P Q n) h = 0 :=
  map_zero (AddMonoidHom.mk' (fun x : Ext P Q n ↦ extShift x h) fun x y ↦ extShift_add x y h)

/-- A finite sum of extensions, as maps between shifted objects. -/
theorem extShift_sum {ι : Type*} (t : Finset ι) (x : ι → Ext P Q n) (h : s + n = s') :
    extShift (∑ i ∈ t, x i) h = ∑ i ∈ t, extShift (x i) h :=
  map_sum (AddMonoidHom.mk' (fun x : Ext P Q n ↦ extShift x h) fun x y ↦ extShift_add x y h) x t

/-- The maps between shifted objects are the extensions. -/
theorem bijective_extShift (h : s + n = s') :
    Function.Bijective fun x : Ext P Q n ↦ extShift x h :=
  (bijective_between h).comp bijective_extPlus

omit [HasExt.{w} A] in
/-- There are no maps of negative degree between shifted objects. -/
theorem eq_zero_of_single_shift_lt (h : s' < s) (f : ((Plus.singleFunctor A 0).obj P)⟦s⟧ ⟶
    ((Plus.singleFunctor A 0).obj Q)⟦s'⟧) : f = 0 := by
  let t : Triangulated.TStructure (Plus A) := Plus.TStructure.t
  have := t.isLE_shift ((Plus.singleFunctor A 0).obj P) 0 s (-s) (by lia)
  have := t.isGE_shift ((Plus.singleFunctor A 0).obj Q) 0 s' (-s') (by lia)
  exact t.zero f (-s) (-s') (by lia)

end Shift

section Functor

variable (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

omit [HasExt.{w} A] [HasExt.{w'} B] in
/-- The image of a single object under an exact functor, in the derived category. -/
theorem ι_map_singlePlusIso_hom_app : Plus.ι.map ((singlePlusIso F).hom.app P) =
    (F.mapDerivedCategorySingleFunctor 0).hom.app P :=
  (TStructure.t (C := B)).plus.fullyFaithfulι.map_preimage _

omit [HasExt.{w'} B] in
/-- An exact functor on an extension, in the derived category. -/
theorem map_map_extPlus (x : Ext P Q n) :
    ((extPlus x).map F.mapDerivedPlus).map Plus.ι = x.hom.map F.mapDerivedCategory := by
  have h := (extPlus x).map_naturality (mapDerivedPlusι F).hom
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp] at h
  have h₁ : (extPlus x).map (Plus.ι ⋙ F.mapDerivedCategory) = x.hom.map F.mapDerivedCategory :=
    (ShiftedHom.comp_map ..).trans (congrArg (ShiftedHom.map · _) (map_extPlus x))
  refine (ShiftedHom.comp_map ..).symm.trans (Eq.trans ?_ h₁)
  have h₂ (X : Plus A) : (mapDerivedPlusι F).hom.app X = 𝟙 _ := rfl
  rw [h₂, h₂] at h
  exact ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
    (Category.comp_id _)).symm.trans (h.trans (Category.id_comp _))

/-- The image of an extension under an exact functor. -/
theorem extPlus_mapExactFunctor (x : Ext P Q n) :
    (extPlus x).map F.mapDerivedPlus ≫ ((singlePlusIso F).hom.app Q)⟦(n : ℤ)⟧' =
      (singlePlusIso F).hom.app P ≫ extPlus (x.mapExactFunctor F) := by
  refine (bijective_map_shiftedHom Plus.ι).1
    ((map_comp_shift ..).trans (Eq.trans ?_ (map_precomp ..).symm))
  rw [map_map_extPlus, map_extPlus, ι_map_singlePlusIso_hom_app, ι_map_singlePlusIso_hom_app,
    Ext.mapExactFunctor_hom]
  exact ((F.mapDerivedCategorySingleFunctor 0).hom_inv_id_app_assoc P _).symm

/-- An exact functor on a shifted object. -/
def shiftSingleIso (s : ℤ) (P : A) : F.mapDerivedPlus.obj (((Plus.singleFunctor A 0).obj P)⟦s⟧) ≅
    ((Plus.singleFunctor B 0).obj (F.obj P))⟦s⟧ :=
  (F.mapDerivedPlus.commShiftIso s).app _ ≪≫ (shiftFunctor _ s).mapIso ((singlePlusIso F).app P)

omit [HasExt.{w} A] [HasExt.{w'} B] in
/-- The image of a shifted map under an exact functor. -/
theorem map_comp_shiftSingleIso (s : ℤ) (f : P ⟶ Q) :
    F.mapDerivedPlus.map ((shiftFunctor _ s).map ((Plus.singleFunctor A 0).map f)) ≫
        (shiftSingleIso F s Q).hom =
      (shiftSingleIso F s P).hom ≫ ((Plus.singleFunctor B 0).map (F.map f))⟦s⟧' :=
  (Functor.isoWhiskerLeft (Plus.singleFunctor A 0) (F.mapDerivedPlus.commShiftIso s) ≪≫
    Functor.isoWhiskerRight (singlePlusIso F) (shiftFunctor _ s)).hom.naturality f

/-- An exact functor on an extension, as a map between shifted objects. -/
theorem map_extShift (x : Ext P Q n) {s s' : ℤ} (h : s + n = s') :
    F.mapDerivedPlus.map (extShift x h) ≫ (shiftSingleIso F s' Q).hom =
      (shiftSingleIso F s P).hom ≫ extShift (x.mapExactFunctor F) h := by
  have h₁ := map_between F.mapDerivedPlus (extPlus x) h
  have h₂ := extPlus_mapExactFunctor F x
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)))
  exact congrArg (_ ≫ ·) ((between_comp_shift ..).trans
    ((congrArg (between · h) h₂).trans (shift_comp_between ..).symm))

section Iso

variable {P' Q' : B} (s : ℤ) {s' : ℤ} (e : F.obj P ≅ P') {e' : F.obj Q ≅ Q'}

/-- An exact functor on a shifted object, up to an isomorphism. -/
def shiftIso : F.mapDerivedPlus.obj (((Plus.singleFunctor A 0).obj P)⟦s⟧) ≅
    ((Plus.singleFunctor B 0).obj P')⟦s⟧ :=
  shiftSingleIso F s P ≪≫ (Plus.singleFunctor B 0 ⋙ shiftFunctor _ s).mapIso e

variable {s e} in
/-- The image of an extension between shifted objects, up to isomorphisms. -/
theorem map_comp_shiftIso {x : Ext P Q n} {y : Ext P' Q' n} (hx :
      (x.mapExactFunctor F).comp (Ext.mk₀ e'.hom) (add_zero n) =
        (Ext.mk₀ e.hom).comp y (zero_add n)) (h : s + n = s') :
    F.mapDerivedPlus.map (extShift x h) ≫ (shiftIso F s' e').hom =
      (shiftIso F s e).hom ≫ extShift y h := by
  have h₁ := extShift_comp (x.mapExactFunctor F) (Ext.mk₀ e'.hom) (add_zero n) h (add_zero s')
  have h₂ := extShift_comp (Ext.mk₀ e.hom) y (zero_add n) (add_zero s) h
  rw [extShift_mk₀] at h₁ h₂
  have h₃ := congrArg (extShift · h) hx
  simp only [shiftIso, Iso.trans_hom, Category.assoc]
  rw [reassoc_of% map_extShift F x h]
  exact congrArg (_ ≫ ·) (h₁.trans (h₃.trans h₂.symm))

end Iso

variable {F} {G : B ⥤ C} {H : A ⥤ C} [G.Additive] [H.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] [PreservesFiniteLimits H] [PreservesFiniteColimits H] (c : F ⋙ G ≅ H)

omit [HasExt.{w} A] [HasExt.{w'} B]

variable (P) in
/-- A composite of exact functors on a single object. -/
theorem derivedPlusCompIso_comp_singlePlusIso :
    (derivedPlusCompIso c).hom.app ((Plus.singleFunctor A 0).obj P) ≫ (singlePlusIso H).hom.app P =
      G.mapDerivedPlus.map ((singlePlusIso F).hom.app P) ≫ (singlePlusIso G).hom.app (F.obj P) ≫
        (Plus.singleFunctor C 0).map (c.hom.app P) := by
  have := comp_preservesFiniteLimits F G
  have := comp_preservesFiniteColimits F G
  exact mapDerivedPlusComp_inv_comp_mapDerivedPlus c.hom P

variable (P) in
/-- A composite of exact functors on a shifted object. -/
theorem derivedPlusCompIso_comp_shiftSingleIso (s : ℤ) :
    (derivedPlusCompIso c).hom.app (((Plus.singleFunctor A 0).obj P)⟦s⟧) ≫
        (shiftSingleIso H s P).hom =
      G.mapDerivedPlus.map (shiftSingleIso F s P).hom ≫ (shiftSingleIso G s (F.obj P)).hom ≫
        ((Plus.singleFunctor C 0).map (c.hom.app P))⟦s⟧' := by
  have h₁ := NatTrans.shift_app_comm (derivedPlusCompIso c).hom s ((Plus.singleFunctor A 0).obj P)
  have h₂ := congrArg (shiftFunctor _ s).map (derivedPlusCompIso_comp_singlePlusIso P c)
  have h₃ := G.mapDerivedPlus.commShiftIso_hom_naturality ((singlePlusIso F).hom.app P) s
  rw [Functor.commShiftIso_comp_hom_app] at h₁
  simp only [Functor.map_comp] at h₂
  simp only [shiftSingleIso, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc,
    Iso.app_hom]
  rw [← reassoc_of% h₁, h₂]
  exact congrArg (_ ≫ ·) ((reassoc_of% h₃) _).symm

variable {c} in
/-- A composite of exact functors on a shifted object, up to isomorphisms. -/
theorem derivedPlusCompIso_comp_shiftIso {P' : B} {P'' : C} {e : F.obj P ≅ P'}
    {e' : G.obj P' ≅ P''} {e'' : H.obj P ≅ P''} (h : G.map e.hom ≫ e'.hom = c.hom.app P ≫ e''.hom)
    (s : ℤ) :
    (derivedPlusCompIso c).hom.app (((Plus.singleFunctor A 0).obj P)⟦s⟧) ≫ (shiftIso H s e'').hom =
      G.mapDerivedPlus.map (shiftIso F s e).hom ≫ (shiftIso G s e').hom := by
  have h₁ := derivedPlusCompIso_comp_shiftSingleIso P c s
  have h₂ := map_comp_shiftSingleIso G s e.hom
  have h₃ := congrArg (Plus.singleFunctor C 0 ⋙ shiftFunctor _ s).map h
  rw [Functor.map_comp, Functor.map_comp] at h₃
  simp only [shiftIso, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  rw [reassoc_of% h₁]
  refine congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) h₃.symm).trans ((reassoc_of% h₂) _).symm)

end Functor

end FurtherNotions.WebsterWilliamson
