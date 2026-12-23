import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClassSections
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.GradedMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.SupportLifts

/-!
# Maps from a sheaf to direct images as classes

Let `X` be a sheaf on a quotient stack `S`, and let `P` be a smooth quotient stack over `S`, without
conditions on the sections of the constant sheaf. The maps from a shift of `X` to the direct images
of the twists of the constant sheaf are classes of the inverse image of `X` on `P`.

## Main definitions

* `FurtherNotions.WebsterWilliamson.extAdjunct adj hs i`: an extension as a map to the image under a
  right adjoint.
* `FurtherNotions.WebsterWilliamson.ClosedOver.IsWhole`: there are no conditions on the sections.
* `FurtherNotions.WebsterWilliamson.ClosedOver.toClasses hP`: the maps to the direct images as classes.

## Main results

* `FurtherNotions.WebsterWilliamson.ClosedOver.injective_toClasses`: the classes determine the maps.
* `FurtherNotions.WebsterWilliamson.ClosedOver.toClasses_mulMaps`: products with Chern classes.
* `FurtherNotions.WebsterWilliamson.ClosedOver.toClasses_pullMaps`: inverse images.
-/

open CategoryTheory DerivedCategory Limits Abelian WebsterWilliamson QuotientStack
open _root_.StatementNotions.EtaleCohomology _root_.StatementNotions.WebsterWilliamson

universe w w'

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Generic

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C] [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasExt.{w} B]
  [HasExt.{w'} C] {V : A ⥤ B} [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]
  {G : Plus B ⥤ Plus A} (adj : V.mapDerivedPlus ⊣ G) {O : ℤ → B} {X : A} {Z Z' : Plus B}
  {b b' s : ℤ} {n n' : ℕ} (hs : s + n = 2 * b) (hs' : s + n' = 2 * b') (i : twist O b ⟶ Z)

/-- An extension of the image of an object as a map to the image under a right adjoint. -/
def extAdjunct : Ext (V.obj X) (O b) n →+ (((Plus.singleFunctor A 0).obj X)⟦s⟧ ⟶ G.obj Z) :=
  AddMonoidHom.mk' (fun y ↦ adj.homEquiv _ _ ((shiftSingleIso V s X).hom ≫ toTwist hs y ≫ i))
    fun x y ↦ by
      rw [toTwist_add, Preadditive.add_comp, Preadditive.comp_add]
      exact map_add (adj.homAddEquiv _ _) _ _

theorem extAdjunct_apply (y : Ext (V.obj X) (O b) n) :
    extAdjunct adj hs i y = adj.homEquiv _ _ ((shiftSingleIso V s X).hom ≫ toTwist hs y ≫ i) :=
  rfl

/-- All maps from a shifted object are of this form. -/
theorem bijective_extAdjunct [IsIso i] : Function.Bijective (extAdjunct adj (X := X) hs i) :=
  (adj.homEquiv _ _).bijective.comp ((shiftSingleIso V s X).homFromEquiv.symm.bijective.comp
    ((asIso i).homToEquiv.bijective.comp (bijective_extShift hs)))

variable {i}

/-- Products of extensions. -/
theorem extAdjunct_comp_map {i' : twist O b' ⟶ Z'} {g : Z ⟶ Z'} {d : ℕ} (z : Ext (O b) (O b') d)
    (hd : 2 * b + d = 2 * b') (h : i ≫ g = twistExt z hd ≫ i') (hn : n + d = n')
    (y : Ext (V.obj X) (O b) n) :
    extAdjunct adj hs i y ≫ G.map g = extAdjunct adj hs' i' (y.comp z hn) := by
  have h₁ : toTwist hs y ≫ twistExt z hd = toTwist (O := O) hs' (y.comp z hn) :=
    extShift_comp y z hn hs hd
  rw [extAdjunct_apply, extAdjunct_apply, ← adj.homEquiv_naturality_right, Category.assoc,
    Category.assoc, h, ← h₁, Category.assoc]

variable {V' : A ⥤ C} [V'.Additive] [PreservesFiniteLimits V'] [PreservesFiniteColimits V']
  {G' : Plus C ⥤ Plus A} (adj' : V'.mapDerivedPlus ⊣ G') {U : B ⥤ C} [U.Additive]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U] (c : V ⋙ U ≅ V') {O' : ℤ → C}
  (e : ∀ b, U.obj (O b) ≅ O' b) {Z₁ : Plus C} {ν : U.mapDerivedPlus.obj Z ⟶ Z₁}
  {i' : twist O' b ⟶ Z₁}

/-- Images of extensions under an exact functor. -/
theorem extAdjunct_comp_adjunctMap (h : U.mapDerivedPlus.map i ≫ ν = (twistIso e b).hom ≫ i')
    {y : Ext (V.obj X) (O b) n} {y' : Ext (V'.obj X) (O' b) n}
    (hy : (y.mapExactFunctor U).comp (Ext.mk₀ (e b).hom) (add_zero n) =
      (Ext.mk₀ (c.hom.app X)).comp y' (zero_add n)) :
    extAdjunct adj hs i y ≫ adjunctMap adj adj' (derivedPlusCompIso c) ν =
      extAdjunct adj' hs i' y' := by
  let cX : U.obj (V.obj X) ≅ V'.obj X := c.app X
  have h₁ : U.mapDerivedPlus.map (toTwist hs y) ≫ (twistIso e b).hom =
      (shiftIso U s cX).hom ≫ toTwist hs y' :=
    map_comp_shiftIso U (e := cX) (e' := e b) hy hs
  have h₂ : (derivedPlusCompIso c).hom.app (((Plus.singleFunctor A 0).obj X)⟦s⟧) ≫
      (shiftSingleIso V' s X).hom =
        U.mapDerivedPlus.map (shiftSingleIso V s X).hom ≫ (shiftIso U s cX).hom :=
    derivedPlusCompIso_comp_shiftSingleIso X c s
  rw [extAdjunct_apply, extAdjunct_apply]
  refine homEquiv_comp_adjunctMap adj adj' h₂ ?_
  rw [Functor.map_comp, Category.assoc, h, reassoc_of% h₁]

end Generic

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime]

/-- The inverse image of a class, up to an isomorphism. -/
theorem mapExactFunctor_comp_constantIso [NeZero (ℓ : k)]
    [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
    {S T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth) {b : ℤ} {n : ℕ}
    {X : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])}
    {Y : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
    (i : (inverseImage hφ ℤ_[ℓ]).obj X ≅ Y) (x : Classes X) :
    ((x b n).mapExactFunctor (inverseImage hφ ℤ_[ℓ])).comp (Ext.mk₀ (constantIso F hφ ℓ b).hom)
        (add_zero n) =
      (Ext.mk₀ i.hom).comp (Classes.comap i.inv (Classes.pull @hφ X x) b n) (zero_add n) := by
  rw [Classes.comap_apply, Ext.mk₀_comp_mk₀_assoc, i.hom_inv_id, Ext.mk₀_id_comp,
    Classes.pull_apply, _root_.StatementNotions.EtaleCohomology.extMap_apply]
  exact congrArg (Ext.comp · _ _) (Ext.mk₀_id_comp _).symm

namespace ClosedOver

/-- There are no conditions on the sections. -/
structure IsWhole {k : Type} [Field k] {S : QuotientStack k} (P : ClosedOver S) : Prop where
  hasFullSupport : P.HasFullSupport
  subsingleton (A : Type) [CommRing A] [Algebra k A] (x : P.source.Points A) :
    x ∈ P.closed.1 A → Subsingleton A

variable {S : QuotientStack k} {P Q : ClosedOver S} (hP : P.IsWhole) (hQ : Q.IsWhole)

/-- Without conditions, the sections are the given complex. -/
theorem isIso_toSections (M : Plus (WeilSheaf P.source F ℤ_[ℓ])) :
    IsIso (toSections hP.hasFullSupport M) := by
  have h : IsIso ((toClosed F ℤ_[ℓ] P.closed).app M) :=
    isIso_toClosed_app_of_isZero ((isZero_extension_iff (extensionByZeroAdjunction F ℤ_[ℓ] P.closed)
      (Charts.restrictionAdjunction F ℤ_[ℓ] P.closed) M).2 fun n ↦
        (isZero_restriction_iff_subsingleton _).2 fun p hp ↦ by
          have := hP.subsingleton _ _ hp
          exact subsingleton_section _)
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h (Iso.isIso_inv _)

variable [NeZero (ℓ : k)] {X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} {s b b' : ℤ}

variable (P) in
/-- There are no maps of negative degree to a direct image. -/
theorem eq_zero_of_lt (h : 2 * b < s) (u : ((Plus.singleFunctor _ 0).obj X)⟦s⟧ ⟶ P.image F ℓ b) :
    u = 0 := by
  have h₁ : (constantTwist F ℓ P.source b).IsGE (-(2 * b)) := Plus.TStructure.t.isGE_shift _ 0 _ _
  have h₂ : (P.image F ℓ b).IsGE (-(2 * b)) := isGE_rightDerivedFunctorPlus
    (inverseImage P.isSmooth ℤ_[ℓ]).rightAdjoint
    (isGE_rightDerivedFunctorPlus _ (isGE_rightDerivedFunctorPlus _ h₁))
  have h₃ := Plus.TStructure.t.isLE_shift ((Plus.singleFunctor _ 0).obj X) 0 s (-s) (by lia)
  exact Plus.TStructure.t.zero u (-s) (-(2 * b)) (by lia)

variable [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {n n' : ℕ} (hs : s + n = 2 * b) (hs' : s + n' = 2 * b')

/-- The maps to the direct image for one twist are the classes of one degree. -/
def ofExt : Ext ((inverseImage P.isSmooth ℤ_[ℓ]).obj X) (constantSheaf F ℓ ∅ b) n ≃+
    (((Plus.singleFunctor _ 0).obj X)⟦s⟧ ⟶ P.image F ℓ b) :=
  have := isIso_toSections hP (constantTwist F ℓ P.source b)
  .ofBijective (extAdjunct (P.directAdjunction F ℓ) hs (toSections hP.hasFullSupport _))
    (bijective_extAdjunct _ _ _)

/-- Products with a power of a Chern class. -/
theorem ofExt_comp_mulPow (c : ChernClasses.{w} k F ℓ) (χ : Character P.source) {i : ℕ}
    (h : b + i = b') (hn : n + 2 * i = n')
    (y : Ext ((inverseImage P.isSmooth ℤ_[ℓ]).obj X) (constantSheaf F ℓ ∅ b) n) :
    ofExt hP hs y ≫ mulPow c χ h = ofExt hP hs' (y.comp (c.pow χ i h) hn) :=
  extAdjunct_comp_map (P.directAdjunction F ℓ) hs hs' (c.pow χ i h) (by push_cast; lia)
    (toSections_naturality (F := F) (ℓ := ℓ) hP.hasFullSupport (chernPow c χ i h)) hn y

/-- The inverse image of a class of one degree. -/
theorem ofExt_comp_pull (f : P.Hom Q)
    (x : Classes ((inverseImage (F := F) Q.isSmooth ℤ_[ℓ]).obj X)) :
    ofExt hQ hs (x b n) ≫ f.pull F ℓ b = ofExt hP hs (Classes.comap ((compositeIso F ℓ Q.isSmooth
      f.isSmooth P.isSmooth f.comp_toMap).inv.app X) (Classes.pull @f.isSmooth _ x) b n) :=
  let c := compositeIso F ℓ Q.isSmooth f.isSmooth P.isSmooth f.comp_toMap
  extAdjunct_comp_adjunctMap (Q.directAdjunction F ℓ) hs (P.directAdjunction F ℓ) c
    (constantIso F f.isSmooth ℓ) (f.map_toSections (F := F) (ℓ := ℓ) hP.hasFullSupport
      hQ.hasFullSupport (twistIso (constantIso F f.isSmooth ℓ) b).hom)
    (mapExactFunctor_comp_constantIso @f.isSmooth (c.app X) x)

/-- The maps to the direct images for all twists, as classes. -/
def toClasses : Maps F ℓ (((Plus.singleFunctor _ 0).obj X)⟦s⟧) P →+
    Classes ((inverseImage P.isSmooth ℤ_[ℓ]).obj X) :=
  AddMonoidHom.pi fun b ↦ AddMonoidHom.pi fun n ↦ if h : s + n = 2 * b then
    (ofExt hP h).symm.toAddMonoidHom.comp (Pi.evalAddMonoidHom _ b) else 0

variable (u : Maps F ℓ (((Plus.singleFunctor _ 0).obj X)⟦s⟧) P)

theorem ofExt_toClasses : ofExt hP hs (toClasses hP u b n) = u b :=
  (congrArg (fun f : _ →+ _ ↦ ofExt hP hs (f u)) (dif_pos hs)).trans
    ((ofExt hP hs).apply_symm_apply (u b))

theorem toClasses_apply_of_ne (h : s + n ≠ 2 * b) : toClasses hP u b n = 0 :=
  congrArg (fun f : _ →+ _ ↦ f u) (dif_neg h)

variable {u} in
theorem toClasses_eq {x : Classes ((inverseImage P.isSmooth ℤ_[ℓ]).obj X)}
    (h₀ : ∀ (b : ℤ) (n : ℕ), s + n ≠ 2 * b → x b n = 0)
    (h : ∀ {b : ℤ} {n : ℕ} (h : s + n = 2 * b), ofExt hP h (x b n) = u b) : toClasses hP u = x := by
  funext b n
  by_cases hs : s + n = 2 * b
  · exact (ofExt hP hs).injective ((ofExt_toClasses hP hs u).trans (h hs).symm)
  · rw [toClasses_apply_of_ne hP u hs, h₀ b n hs]

/-- The classes determine the maps. -/
theorem injective_toClasses :
    Function.Injective (toClasses (F := F) (ℓ := ℓ) (X := X) (s := s) hP) :=
  (injective_iff_map_eq_zero _).2 fun u hu ↦ funext fun b ↦ by
    obtain h | h := lt_or_ge (2 * b) s
    · exact eq_zero_of_lt P h (u b)
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
      have hs : s + n = 2 * b := by omega
      rw [← ofExt_toClasses hP hs u, hu]
      exact map_zero (ofExt hP hs)

/-- Products with a power of a Chern class. -/
theorem toClasses_mulMaps (c : ChernClasses.{w} k F ℓ) (χ : Character P.source) (i : ℕ) :
    toClasses hP (mulMaps c χ i u) = (c.mul χ ^ i) (toClasses hP u) := by
  rw [c.mul_pow_eq_product]
  refine toClasses_eq hP (fun b n hs ↦ ?_) fun {b n} hs ↦ ?_
  · obtain hn | hn := lt_or_ge n (2 * i)
    · exact Classes.product_apply_of_lt _ hn _
    · exact Classes.product_apply_eq_zero _ (sub_add_cancel b i) (Nat.sub_add_cancel hn)
        (toClasses_apply_of_ne hP u (by omega))
  · rw [mulMaps_apply c χ u (sub_add_cancel b i)]
    obtain hn | hn := lt_or_ge n (2 * i)
    · rw [Classes.product_apply_of_lt _ hn, map_zero, eq_zero_of_lt P (by omega) (u (b - i)),
        zero_comp]
    · have hs' : s + (n - 2 * i : ℕ) = 2 * (b - i) := by omega
      rw [Classes.product_apply _ (sub_add_cancel b i) (Nat.sub_add_cancel hn),
        ← ofExt_comp_mulPow hP hs' hs, ofExt_toClasses]

/-- The inverse images of maps to direct images are the inverse images of classes. -/
theorem toClasses_pullMaps (f : P.Hom Q) (u : Maps F ℓ (((Plus.singleFunctor _ 0).obj X)⟦s⟧) Q) :
    toClasses hP (f.pullMaps u) = Classes.comap ((compositeIso F ℓ Q.isSmooth f.isSmooth P.isSmooth
      f.comp_toMap).inv.app X) (Classes.pull @f.isSmooth _ (toClasses hQ u)) := by
  refine toClasses_eq hP (fun b n hs ↦ ?_) fun {b n} hs ↦ ?_
  · rw [Classes.comap_apply, Classes.pull_apply, toClasses_apply_of_ne hQ u hs, map_zero,
      Ext.comp_zero]
  · rw [← ofExt_comp_pull hP hQ, ofExt_toClasses]
    rfl

end ClosedOver

end FurtherNotions.WebsterWilliamson
