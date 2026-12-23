import Canon.Lemmas.Homology.ExtConnectingNatural
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Extensions in the two variables of an exact bifunctor

For an exact bifunctor `B` and classes `a ∈ Ext^p(X, X')`, `b ∈ Ext^q(Y, Y')` the two composites
of the images of `a` and `b` differ by `(-1)^{pq}`. For classes of short exact sequences this is
the anticommutation of the connecting classes of the diagram of nine terms; the general case
follows by writing a class as a composite with classes of extensions by injectives.

* `ExtExternal.classLeft_comp_classRight`: the case of two short exact sequences.
* `ExtExternal.interchange`: the general case.
-/

universe w w₁ w₂ w₃ v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Limits Abelian

noncomputable section

namespace ExtExternal

section Injectives

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]

/-- An object, an injective containing it, and the quotient form a short exact sequence. -/
theorem shortExact_injective (Y : C) :
    (ShortComplex.mk (Injective.ι Y) (cokernel.π _) (cokernel.condition _)).ShortExact :=
  { exact := ShortComplex.exact_cokernel _ }

variable [HasExt.{w} C]

/-- A class of positive degree is a composite with the class of an extension by an injective. -/
theorem exists_comp_extClass {X Y : C} {n : ℕ} (a : Ext.{w} X Y (n + 1)) :
    ∃ b : Ext.{w} X (cokernel (Injective.ι Y)) n,
      b.comp (shortExact_injective Y).extClass rfl = a :=
  Ext.covariant_sequence_exact₁ _ (shortExact_injective Y) a (Ext.eq_zero_of_injective _) rfl

end Injectives

section Natural

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C] [HasExt.{w} C]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [HasExt.{w₃} D] {F G : C ⥤ D}
  [F.Additive] [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- A transformation of exact functors commutes with the images of classes. -/
theorem mapExactFunctor_naturality (η : F ⟶ G) {X Y : C} {n : ℕ} (a : Ext.{w} X Y n) :
    (a.mapExactFunctor F).comp (Ext.mk₀ (η.app Y)) (add_zero n) =
      (Ext.mk₀ (η.app X)).comp (a.mapExactFunctor G) (zero_add n) := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 a
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀,
      η.naturality]
  | succ n ih =>
    obtain ⟨b, rfl⟩ := exists_comp_extClass a
    let hI := shortExact_injective Y
    let cF : Ext.{w₃} (F.obj (cokernel (Injective.ι Y))) (F.obj Y) 1 :=
      (hI.map_of_exact F).extClass
    let cG : Ext.{w₃} (G.obj (cokernel (Injective.ι Y))) (G.obj Y) 1 :=
      (hI.map_of_exact G).extClass
    have h : cF.comp (Ext.mk₀ (η.app Y)) (add_zero 1) =
        (Ext.mk₀ (η.app (cokernel (Injective.ι Y)))).comp cG (zero_add 1) :=
      (hI.map_of_exact F).extClass_naturality (hI.map_of_exact G)
        ((ShortComplex.mk (Injective.ι Y) (cokernel.π _) (cokernel.condition _)).mapNatTrans η)
    have eF : hI.extClass.mapExactFunctor F = cF := Ext.mapExactFunctor_extClass F hI
    have eG : hI.extClass.mapExactFunctor G = cG := Ext.mapExactFunctor_extClass G hI
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, eF, eG,
      Ext.comp_assoc _ _ _ rfl (add_zero 1) (by omega), h,
      ← Ext.comp_assoc_of_second_deg_zero, ih b, Ext.comp_assoc _ _ _ _ rfl (by omega)]

end Natural

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  [Abelian C₂] {D : Type u₃} [Category.{v₃} D] [Abelian D] [HasExt.{w₃} D] (B : C₁ ⥤ C₂ ⥤ D)
  [∀ X, (B.obj X).Additive] [∀ X, PreservesFiniteLimits (B.obj X)]
  [∀ X, PreservesFiniteColimits (B.obj X)] [∀ Y, (B.flip.obj Y).Additive]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]

section Classes

variable {S : ShortComplex C₁} (hS : S.ShortExact) {T : ShortComplex C₂} (hT : T.ShortExact)

/-- The class of the image of a short exact sequence in the first variable. -/
def classLeft (Y : C₂) : Ext.{w₃} ((B.obj S.X₃).obj Y) ((B.obj S.X₁).obj Y) 1 :=
  (hS.map_of_exact (B.flip.obj Y)).extClass

/-- The class of the image of a short exact sequence in the second variable. -/
def classRight (X : C₁) : Ext.{w₃} ((B.obj X).obj T.X₃) ((B.obj X).obj T.X₁) 1 :=
  (hT.map_of_exact (B.obj X)).extClass

/-- The connecting classes in the two variables anticommute. -/
theorem classLeft_comp_classRight :
    (classLeft B hS T.X₃).comp (classRight B hT S.X₁) (rfl : 1 + 1 = 2) +
      (classRight B hT S.X₃).comp (classLeft B hS T.X₁) rfl = 0 :=
  extClass_anticomm (f := B.map S.f) (g := B.map S.g)
    (z := fun Y => (S.map (B.flip.obj Y)).zero) (fun Y => hS.map_of_exact (B.flip.obj Y)) hT

end Classes

section Smul

variable {X Y Z : D} {a b c : ℕ} (h : a + b = c) (r : ℤ) (α : Ext.{w₃} X Y a) (β : Ext.{w₃} Y Z b)

/-- Composition of classes respects integer multiples on the left. -/
theorem zsmul_comp : (r • α).comp β h = r • α.comp β h :=
  map_zsmul ((Ext.bilinearComp X Y Z a b c h).flip β) r α

/-- Composition of classes respects integer multiples on the right. -/
theorem comp_zsmul : α.comp (r • β) h = r • α.comp β h :=
  map_zsmul (Ext.bilinearComp X Y Z a b c h α) r β

end Smul

variable [HasExt.{w₁} C₁] [HasExt.{w₂} C₂] [EnoughInjectives C₁] [EnoughInjectives C₂]

omit [HasExt.{w₁} C₁] [EnoughInjectives C₁] in
/-- A class in one variable anticommutes with a connecting class in the other, up to degree. -/
theorem interchange_extClass {S : ShortComplex C₁} (hS : S.ShortExact) {Y Y' : C₂} {q : ℕ}
    (b : Ext.{w₂} Y Y' q) :
    (classLeft B hS Y).comp (b.mapExactFunctor (B.obj S.X₁)) (add_comm 1 q) =
      (-1 : ℤ) ^ q • (b.mapExactFunctor (B.obj S.X₃)).comp (classLeft B hS Y') rfl := by
  induction q generalizing Y' with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective Y Y').2 b
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, pow_zero, one_smul]
    exact ShortComplex.ShortExact.extClass_naturality _ _ (S.mapNatTrans (B.flip.map f))
  | succ q ih =>
    obtain ⟨c, rfl⟩ := exists_comp_extClass b
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp]
    have hT := shortExact_injective Y'
    rw [← Ext.comp_assoc _ _ _ (add_comm 1 q) rfl (by omega), ih c, zsmul_comp,
      Ext.comp_assoc _ _ _ rfl rfl (by omega), Ext.comp_assoc _ _ _ rfl rfl (by omega),
      pow_succ, mul_smul, neg_one_smul]
    refine congrArg ((-1 : ℤ) ^ q • ·) ((congrArg (fun z => Ext.comp _ z rfl)
      (eq_neg_of_add_eq_zero_left ?_)).trans (Ext.comp_neg _ _ _))
    rw [Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_extClass]
    exact classLeft_comp_classRight B hS hT

/-- The two composites of the images of classes in the two variables differ by the sign of their
degrees. -/
theorem interchange {X X' : C₁} {Y Y' : C₂} {p q n : ℕ} (hpq : p + q = n)
    (a : Ext.{w₁} X X' p) (b : Ext.{w₂} Y Y' q) :
    (a.mapExactFunctor (B.flip.obj Y)).comp (b.mapExactFunctor (B.obj X')) hpq =
      (-1 : ℤ) ^ (p * q) •
        (b.mapExactFunctor (B.obj X)).comp (a.mapExactFunctor (B.flip.obj Y'))
          ((add_comm q p).trans hpq) := by
  induction p generalizing X' n with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X X').2 a
    obtain rfl : q = n := by omega
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, zero_mul, pow_zero, one_smul]
    exact (mapExactFunctor_naturality (B.map f) b).symm
  | succ p ih =>
    obtain ⟨c, rfl⟩ := exists_comp_extClass a
    have hS := shortExact_injective X'
    have h := interchange_extClass B hS b
    rw [classLeft, classLeft, ← Ext.mapExactFunctor_extClass (B.flip.obj Y) hS,
      ← Ext.mapExactFunctor_extClass (B.flip.obj Y') hS] at h
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
      Ext.comp_assoc _ _ _ rfl (add_comm 1 q) (by omega)]
    refine (congrArg (fun z => Ext.comp _ z (by omega)) h).trans ?_
    rw [comp_zsmul, ← Ext.comp_assoc _ _ _ rfl rfl (by omega), ih rfl c, zsmul_comp,
      smul_smul, Ext.comp_assoc _ _ _ _ rfl (by omega)]
    congr 1
    rw [← pow_add, add_mul, one_mul, add_comm]

end ExtExternal

end
