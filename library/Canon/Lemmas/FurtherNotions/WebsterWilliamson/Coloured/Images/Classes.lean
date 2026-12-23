import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.Correspondences
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WeightedCohomology

/-!
# Cohomology classes as maps to direct images

A cohomology class of a quotient stack with values in a complex is a map from a shift of the regular
sheaf. Smooth maps give inverse images of classes. The classes with values in the direct image of a
complex are the classes with values in the complex.

## Main definitions

* `FurtherNotions.WebsterWilliamson.regularShift F ℓ S s`: the regular sheaf with a shift.
* `FurtherNotions.WebsterWilliamson.classPull hφ ν`: the inverse image of classes.
* `FurtherNotions.WebsterWilliamson.ClosedOver.toClass P b`: a map to a direct image as a class.
* `FurtherNotions.WebsterWilliamson.pieceClass`: the classes with values in twists of the constant
  sheaf.

## Main results

* `FurtherNotions.WebsterWilliamson.classPull_classPull`: the inverse image for a composite of maps.
* `FurtherNotions.WebsterWilliamson.Correspondence.exists_classPull_eq`: the effect of a correspondence.
-/

open CategoryTheory DerivedCategory Functor Limits Abelian WebsterWilliamson QuotientStack
open _root_.StatementNotions.EtaleCohomology _root_.StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

section Generic

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] {G : A ⥤ B} {G' : B ⥤ C}
  {G'' : A ⥤ C} (c : G ⋙ G' ≅ G'') {R M : A} {R' M' : B} {R'' M'' : C} {i : G.obj R ≅ R'}
  {i' : G'.obj R' ≅ R''} {i'' : G''.obj R ≅ R''}

/-- Two functors on a map from an object, and their composite on it. -/
theorem inv_comp_map_inv_comp_map (h : c.hom.app R ≫ i''.hom = G'.map i.hom ≫ i'.hom)
    {ν : G.obj M ⟶ M'} {ν' : G'.obj M' ⟶ M''} {ν'' : G''.obj M ⟶ M''}
    (hν : c.hom.app M ≫ ν'' = G'.map ν ≫ ν') (x : R ⟶ M) :
    i'.inv ≫ G'.map (i.inv ≫ G.map x ≫ ν) ≫ ν' = i''.inv ≫ G''.map x ≫ ν'' := by
  have h₁ : i'.inv ≫ G'.map i.inv ≫ c.hom.app _ = i''.inv := by
    rw [Iso.inv_comp_eq, ← cancel_epi (G'.map i.hom), ← Functor.map_comp_assoc, i.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp, ← reassoc_of% h, i''.hom_inv_id]
    exact (Category.comp_id _).symm
  have h₂ : G'.map (G.map x) ≫ c.hom.app M = c.hom.app _ ≫ G''.map x := c.hom.naturality x
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, ← hν, reassoc_of% h₂,
    ← reassoc_of% h₁]

/-- An endomorphism and a functor on a map from an object. -/
theorem inv_comp_map_comp {e : R ⟶ R} {e' : R' ⟶ R'} (h : G.map e ≫ i.hom = i.hom ≫ e') (x : R ⟶ M)
    (ν : G.obj M ⟶ M') : i.inv ≫ G.map (e ≫ x) ≫ ν = e' ≫ i.inv ≫ G.map x ≫ ν := by
  have h₁ : i.inv ≫ G.map e = e' ≫ i.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, i.hom_inv_id, Category.comp_id]
  rw [Functor.map_comp, Category.assoc, reassoc_of% h₁]

variable {G₁ : C ⥤ A} {G₀ : B ⥤ A} (adj : G ⊣ G₀) (adj' : G'' ⊣ G₁)

/-- The maps to the image under a right adjoint, as maps from an object isomorphic to the image
under the left adjoint. -/
theorem bijective_inv_comp_map_comp {A B : Type*} [Category* A] [Category* B] {L : A ⥤ B}
    {G : B ⥤ A} (adj : L ⊣ G) {X : A} {Y : B} (i : L.obj X ≅ Y) (Z : B) :
    Function.Bijective fun x : X ⟶ G.obj Z ↦ i.inv ≫ L.map x ≫ adj.counit.app Z := by
  refine (congrArg Function.Bijective (funext fun x ↦ ?_)).mpr
    (i.homFromEquiv.bijective.comp (adj.homEquiv X Z).symm.bijective)
  exact congrArg (i.inv ≫ ·) (adj.homEquiv_counit ..).symm

include c in
/-- Inverse images of maps to direct images. -/
theorem inv_comp_map_adjunctMap (h : c.hom.app R ≫ i''.hom = G'.map i.hom ≫ i'.hom)
    (ν : G'.obj M' ⟶ M'') (x : R ⟶ G₀.obj M') :
    i''.inv ≫ G''.map (x ≫ adjunctMap adj adj' c ν) ≫ adj'.counit.app M'' =
      i'.inv ≫ G'.map (i.inv ≫ G.map x ≫ adj.counit.app M') ≫ ν := by
  have h₁ : G''.map (adjunctMap adj adj' c ν) ≫ adj'.counit.app M'' =
      c.inv.app _ ≫ G'.map (adj.counit.app M') ≫ ν :=
    (adj'.homEquiv_counit ..).symm.trans (Equiv.symm_apply_apply _ _)
  rw [Functor.map_comp, Category.assoc, h₁]
  exact (inv_comp_map_inv_comp_map c h (c.hom_inv_id_app_assoc ..) x).symm

end Generic

section Shift

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] {P Q : A} {P' Q' : B} {e : G.obj P ≅ P'} {e' : G.obj Q ≅ Q'}

/-- An exact functor on the shift of a map, up to isomorphisms. -/
theorem map_shift_comp_shiftIso {f : P ⟶ Q} {g : P' ⟶ Q'} (h : G.map f ≫ e'.hom = e.hom ≫ g)
    (s : ℤ) : G.mapDerivedPlus.map ((shiftFunctor _ s).map ((Plus.singleFunctor A 0).map f)) ≫
      (shiftIso G s e').hom = (shiftIso G s e).hom ≫ ((Plus.singleFunctor B 0).map g)⟦s⟧' := by
  have h₁ := map_comp_shiftSingleIso G s f
  have h₂ := congrArg (Plus.singleFunctor _ 0 ⋙ shiftFunctor _ s).map h
  rw [Functor.map_comp, Functor.map_comp] at h₂
  simp only [shiftIso, Iso.trans_hom, Category.assoc]
  rw [reassoc_of% h₁]
  exact congrArg (_ ≫ ·) h₂

end Shift

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] {S T U : QuotientStack k} {s : ℤ}

variable (F ℓ S s) in
/-- The regular sheaf, with a shift. -/
abbrev regularShift : Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) :=
  ((Plus.singleFunctor _ 0).obj (regularSheaf S F ℓ))⟦s⟧

variable (F ℓ) in
/-- The inverse image of the regular sheaf, for a composite of two maps. -/
theorem map_regularIso_comp {φ : Map S T} (hφ : φ.IsSmooth) {θ : Map U S} (hθ : θ.IsSmooth)
    {π : Map U T} (hπ : π.IsSmooth) (h : φ.comp θ = π) :
    (inverseImage hθ ℤ_[ℓ]).map (regularIso F hφ ℓ).hom ≫ (regularIso F hθ ℓ).hom =
      (compositeIso F ℓ hφ hθ hπ h).hom.app (regularSheaf T F ℓ) ≫ (regularIso F hπ ℓ).hom := by
  subst h
  exact map_regularIso hθ hφ

section Pull

variable {φ : Map S T} (hφ : φ.IsSmooth)
  {M M₁ : Plus (Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))}
  {M' M₁' : Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))}

/-- The inverse image of classes, for a map from the inverse image of the values. -/
def classPull (ν : (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.obj M ⟶ M') :
    (regularShift F ℓ T s ⟶ M) →+ (regularShift F ℓ S s ⟶ M') :=
  .mk' (fun x ↦ (shiftIso (inverseImage hφ ℤ_[ℓ]) s (regularIso F hφ ℓ)).inv ≫
    (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map x ≫ ν) fun x y ↦ by
      rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

variable {ν : (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.obj M ⟶ M'} (x : regularShift F ℓ T s ⟶ M)

/-- The inverse image of a class, followed by a map of the values. -/
theorem classPull_comp (g : M' ⟶ M₁') : classPull hφ ν x ≫ g = classPull hφ (ν ≫ g) x := by
  simp [classPull]

/-- The inverse image of a class that is followed by a map of the values. -/
theorem classPull_map (g : M ⟶ M₁) {ν₁ : (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.obj M₁ ⟶ M'} :
    classPull hφ ν₁ (x ≫ g) =
      classPull hφ ((inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map g ≫ ν₁) x := by
  simp [classPull]

/-- The inverse image commutes with maps of the values. -/
theorem classPull_naturality {ν₁ : (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.obj M₁ ⟶ M₁'} {g : M ⟶ M₁}
    {g' : M' ⟶ M₁'} (h : (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map g ≫ ν₁ = ν ≫ g') :
    classPull hφ ν₁ (x ≫ g) = classPull hφ ν x ≫ g' := by
  rw [classPull_map, classPull_comp, h]

variable (F ℓ S s) in
/-- The Frobenius map of the regular sheaf with a shift. -/
def regularShiftEnd : regularShift F ℓ S s ⟶ regularShift F ℓ S s :=
  ((Plus.singleFunctor (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) 0).map
    (X := regularSheaf S F ℓ) (Y := regularSheaf S F ℓ) (regularEnd F ℓ S))⟦s⟧'

/-- The inverse image of classes commutes with the Frobenius map. -/
theorem classPull_regularShiftEnd :
    classPull hφ ν (regularShiftEnd F ℓ T s ≫ x) = regularShiftEnd F ℓ S s ≫ classPull hφ ν x :=
  inv_comp_map_comp (map_shift_comp_shiftIso (inverseImage hφ ℤ_[ℓ])
    (e := regularIso F hφ ℓ) (e' := regularIso F hφ ℓ) rfl s) x ν

variable {θ : Map U S} (hθ : θ.IsSmooth) {π : Map U T} (hπ : π.IsSmooth) (h : φ.comp θ = π)
  {M'' : Plus (Sheaf (etaleTopology U F) (ModuleCat.{0} ℤ_[ℓ]))}
  {ν' : (inverseImage hθ ℤ_[ℓ]).mapDerivedPlus.obj M' ⟶ M''}
  {ν'' : (inverseImage hπ ℤ_[ℓ]).mapDerivedPlus.obj M ⟶ M''}

/-- The inverse image of classes for a composite of two maps. -/
theorem classPull_classPull (hν : (derivedPlusCompIso (compositeIso F ℓ hφ hθ hπ h)).hom.app M ≫
      ν'' = (inverseImage hθ ℤ_[ℓ]).mapDerivedPlus.map ν ≫ ν') :
    classPull hθ ν' (classPull hφ ν x) = classPull hπ ν'' x :=
  inv_comp_map_inv_comp_map _ (derivedPlusCompIso_comp_shiftIso
    (map_regularIso_comp F ℓ hφ hθ hπ h) s) hν x

section Direct

variable {G : Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) ⥤
    Plus (Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))}
  {G' : Plus (Sheaf (etaleTopology U F) (ModuleCat.{0} ℤ_[ℓ])) ⥤
    Plus (Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))}
  (adj : (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus ⊣ G)
  (adj' : (inverseImage hπ ℤ_[ℓ]).mapDerivedPlus ⊣ G')

/-- The inverse image of direct images takes a class to its inverse image. -/
theorem classPull_adjunctMap (x : regularShift F ℓ T s ⟶ G.obj M') :
    classPull hπ (adj'.counit.app M'') (x ≫ adjunctMap adj adj'
        (derivedPlusCompIso (compositeIso F ℓ hφ hθ hπ h)) ν') =
      classPull hθ ν' (classPull hφ (adj.counit.app M') x) :=
  inv_comp_map_adjunctMap _ adj adj' (derivedPlusCompIso_comp_shiftIso
    (map_regularIso_comp F ℓ hφ hθ hπ h) s) ν' x

end Direct

end Pull

namespace ClosedOver

variable [NeZero (ℓ : k)] {P Q : ClosedOver S} {b b' : ℤ}

variable (P b) in
/-- A map to a direct image gives a class with values in the complex. -/
def toClass : (regularShift F ℓ S s ⟶ P.image F ℓ b) →+
    (regularShift F ℓ P.source s ⟶ (P.sections F ℓ).obj (constantTwist F ℓ P.source b)) :=
  classPull P.isSmooth ((P.directAdjunction F ℓ).counit.app _)

/-- The maps to a direct image are the classes with values in the complex. -/
theorem bijective_toClass : Function.Bijective (P.toClass (F := F) (ℓ := ℓ) (s := s) b) :=
  bijective_inv_comp_map_comp (P.directAdjunction F ℓ)
    (shiftIso (inverseImage (F := F) P.isSmooth ℤ_[ℓ]) s (regularIso F P.isSmooth ℓ)) _

/-- The inverse image of direct images takes a class to its inverse image. -/
theorem toClass_pull (f : P.Hom Q) (x : regularShift F ℓ S s ⟶ Q.image F ℓ b) :
    P.toClass b (x ≫ f.pull F ℓ b) = classPull f.isSmooth
      (f.sectionsMap (twistIso (constantIso F f.isSmooth ℓ) b).hom) (Q.toClass b x) :=
  classPull_adjunctMap Q.isSmooth f.isSmooth P.isSmooth f.comp_toMap (Q.directAdjunction F ℓ)
    (P.directAdjunction F ℓ) x

/-- Products of classes with powers of Chern classes. -/
theorem toClass_mulPow
    [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
    (c : ChernClasses.{w} k F ℓ) (χ : Character P.source) {i : ℕ} (h : b + i = b')
    (x : regularShift F ℓ S s ⟶ P.image F ℓ b) : P.toClass b' (x ≫ mulPow c χ h) =
      P.toClass b x ≫ (P.sections F ℓ).map (chernPow c χ i h) :=
  classPull_naturality P.isSmooth x ((P.directAdjunction F ℓ).counit.naturality _)

/-- The Frobenius map on classes. -/
theorem toClass_regularShiftEnd (x : regularShift F ℓ S s ⟶ P.image F ℓ b) :
    P.toClass b (regularShiftEnd F ℓ S s ≫ x) = regularShiftEnd F ℓ _ s ≫ P.toClass b x :=
  classPull_regularShiftEnd P.isSmooth x

end ClosedOver

/-- The map that a correspondence gives takes a class to the last coefficient of its inverse
image. -/
theorem Correspondence.exists_classPull_eq [NeZero (ℓ : k)]
    [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
    {c : ChernClasses.{w} k F ℓ} {Q Q' : ClosedOver S} {K : Correspondence Q Q'} {n : ℕ}
    (hK : K.right.IsSplit c K.character n) {b : ℤ} {t : Fin (n + 1) → ℤ}
    (ht : ∀ i, t i + (i : ℕ) = b) (x : regularShift F ℓ S s ⟶ Q.image F ℓ b) :
    ∃ y : ∀ i, regularShift F ℓ S s ⟶ Q'.image F ℓ (t i),
      y (Fin.last n) = x ≫ arrow hK (ht (Fin.last n)) ∧
        classPull K.left.isSmooth (K.left.sectionsMap
            (twistIso (constantIso F K.left.isSmooth ℓ) b).hom) (Q.toClass b x) =
          ∑ i, classPull K.right.isSmooth (K.right.sectionsMap
              (twistIso (constantIso F K.right.isSmooth ℓ) (t i)).hom) (Q'.toClass (t i) (y i)) ≫
            (K.middle.sections F ℓ).map (chernPow c K.character i (ht i)) := by
  refine ⟨fun i ↦ x ≫ (hK b t ht).coefficient (K.left.pull F ℓ b) i,
    congrArg (x ≫ ·) (arrow_eq hK ht).symm, ?_⟩
  have h₁ := (hK b t ht).sum_coefficient (K.left.pull F ℓ b)
  refine (ClosedOver.toClass_pull K.left x).symm.trans
    ((congrArg (fun f ↦ K.middle.toClass b (x ≫ f)) h₁.symm).trans ?_)
  refine (congrArg (K.middle.toClass b) (Preadditive.comp_sum ..)).trans
    ((_root_.map_sum ..).trans (Finset.sum_congr rfl fun i _ ↦ ?_))
  rw [← ClosedOver.toClass_pull, ← ClosedOver.toClass_mulPow]
  exact congrArg (K.middle.toClass b) ((Category.assoc _ _ _).symm.trans
    (Category.assoc _ _ _).symm)

section Piece

variable [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] {b : ℤ}
  {ε : ℕ} (hs : s + ε = 2 * b)

/-- The cohomology in one degree, as classes with values in a twist of the constant sheaf. -/
def pieceClass (n : ℕ) :
    Piece F ℓ S b ε n ≃+ (regularShift F ℓ S s ⟶ constantTwist F ℓ S (b + n)) :=
  have h : s + (2 * n + ε : ℕ) = 2 * (b + n) := by push_cast; lia
  AddEquiv.ofBijective (AddMonoidHom.mk' (fun x : Piece F ℓ S b ε n ↦ extShift x h)
    fun x y ↦ extShift_add x y h) (bijective_extShift h)

/-- The inverse image of a class. -/
theorem pieceClass_pullPiece {φ : Map S T} (hφ : φ.IsSmooth) {n : ℕ} (x : Piece F ℓ T b ε n) :
    pieceClass hs n (pullPiece F ℓ hφ b ε n x) =
      classPull hφ (twistIso (constantIso F hφ ℓ) (b + n)).hom (pieceClass hs n x) := by
  let G := inverseImage (F := F) hφ ℤ_[ℓ]
  have key {m : ℕ} {b : ℤ} (h : s + m = 2 * b) (x : Ext (C := Sheaf (etaleTopology T F)
      (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf T F ℓ) (Charts.constantSheaf F ℓ ∅ b) m) :
      extShift (extMap ℤ_[ℓ] G (regularIso F hφ ℓ) (constantIso F hφ ℓ b) m x) h =
        classPull hφ (twistIso (constantIso F hφ ℓ) b).hom (extShift x h) := by
    refine ((Iso.inv_comp_eq _).2 (map_comp_shiftIso G ?_ h)).symm
    rw [extMap_apply, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id,
      Ext.mk₀_id_comp]
  exact key (by push_cast; lia) x

/-- The product of a class with a power of a Chern class. -/
theorem pieceClass_powPiece (c : ChernClasses.{w} k F ℓ) (χ : Character S) {i n p : ℕ}
    (hp : n + i = p) (h : b + n + i = b + p) (x : Piece F ℓ S b ε n) :
    pieceClass hs p (c.powPiece χ i hp x) = pieceClass hs n x ≫ chernPow c χ i h :=
  (extShift_comp x (c.pow χ i h) (by lia) (by push_cast; lia) (by push_cast; lia)).symm

/-- The Frobenius map on a class. -/
theorem pieceClass_frobeniusPiece {n : ℕ} (x : Piece F ℓ S b ε n) :
    pieceClass hs n (frobeniusPiece x) = regularShiftEnd F ℓ S s ≫ pieceClass hs n x :=
  let f : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ)
    (regularSheaf S F ℓ) 0 := Ext.mk₀ (regularEnd F ℓ S)
  (extShift_comp f x (zero_add _) (add_zero s)
    (by push_cast; lia)).symm.trans (congrArg (· ≫ _) (extShift_mk₀ ..))

end Piece

end FurtherNotions.WebsterWilliamson
