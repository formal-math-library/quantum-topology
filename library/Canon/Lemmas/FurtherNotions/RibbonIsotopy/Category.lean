/-
The ribbon category of coloured ribbon graphs over the square up to isotopy, in which ribbons may
slide along the bases of coupons.
-/
import Canon.Lemmas.Export.Skein.DeformedStack
import Canon.Lemmas.Export.Skein.DeformedTensor
import Canon.Lemmas.FurtherNotions.RibbonIsotopy.QuotientRibbon
import Canon.Lemmas.FurtherNotions.RibbonIsotopy.Stages
import Canon.Lemmas.RibbonGraph.RibbonLaw
import Canon.Lemmas.RibbonGraph.RigidStructure
import Canon.RibbonGraph.Hom

/-!
# The category of coloured ribbon graphs up to isotopy

The morphisms of the category of ribbon diagrams `RibbonGraphB.RibbonCat` are linear combinations of
diagrams up to the isotopies of `RibbonGraphB.Diagram.Isomorphic`, which move the squares of the
coupons point by point and so keep the places where ribbons are attached. Isotopy of ribbon graphs
is coarser: ribbons may slide along the bases of the coupons, and it does not matter how the square
of a coupon is parametrised. This is `RibbonGraphB.Diagram.IsDeformableTo`, and here is the category
whose morphisms are the linear combinations of diagrams up to this isotopy. It is a quotient of the
category of ribbon diagrams, with stacks as composites, juxtapositions as tensor products, crossings
as braidings, reversed directions as duals and full turns as twists.

## Main definitions and results

* `FurtherNotions.RibbonIsotopy.IsotopyCat`: the category.
* `FurtherNotions.RibbonIsotopy.isotopyHom`: the morphism of a diagram.
* `FurtherNotions.RibbonIsotopy.isotopyHom_eq_iff`: two diagrams give the same morphism exactly when
  they are isotopic.
* `FurtherNotions.RibbonIsotopy.isotopyHom_comp`, `FurtherNotions.RibbonIsotopy.isotopyHom_of_isVertical`,
  `FurtherNotions.RibbonIsotopy.isotopyHom_tensor`: composites, identities and tensor products are
  those of the diagrams.
* `FurtherNotions.RibbonIsotopy.homEquiv`: the morphisms are the linear combinations of isotopy classes.
* `FurtherNotions.RibbonIsotopy.isRibbonFunctor_functor`: it is a ribbon category, and sending a diagram
  to its isotopy class is a ribbon functor.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB

universe w v u

noncomputable section

namespace FurtherNotions.RibbonIsotopy

/-- A bilinear operation on linear combinations that is given by an operation on the indices
descends to quotients of the indices with which this operation is compatible. -/
theorem exists_bilinear_lmapDomain (k : Type w) [CommRing k] {X Y Z X' Y' Z' : Type*} {p : X → X'}
    {q : Y → Y'} {r : Z → Z'} (hp : p.Surjective) (hq : q.Surjective) (op : X → Y → Z)
    (h : ∀ x x' y y', p x = p x' → q y = q y' → r (op x y) = r (op x' y')) :
    ∃ B : (X' →₀ k) →ₗ[k] (Y' →₀ k) →ₗ[k] (Z' →₀ k), ∀ f g,
      Finsupp.lmapDomain k k r
        (Finsupp.linearCombination k (fun x => Finsupp.lmapDomain k k (op x)) f g) =
      B (Finsupp.lmapDomain k k p f) (Finsupp.lmapDomain k k q g) := by
  refine ⟨Finsupp.linearCombination k fun x' => Finsupp.lmapDomain k k fun y' =>
    r (op (Function.surjInv hp x') (Function.surjInv hq y')), fun f g => ?_⟩
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
  | single x a =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g g' hg hg' => simp only [map_add, hg, hg']
    | single y b =>
      simp only [Finsupp.linearCombination_single, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, LinearMap.smul_apply, Finsupp.mapDomain_smul]
      rw [h x _ y _ (Function.surjInv_eq hp (p x)).symm (Function.surjInv_eq hq (q y)).symm]

/-! ### Isotopy classes -/

section Classes

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B A' B' D : Boundary C}

/-- The isotopy classes of coloured ribbon diagrams with bottom `A` and top `B`: diagrams that can
be deformed into each other through ribbon diagrams are in one class. -/
abbrev IsotopyClass (A B : Boundary C) : Type (max u v) :=
  Quot (Diagram.IsDeformableTo (A := A) (B := B))

/-- Diagrams in one isotopy class are isotopic. -/
theorem isDeformableTo_of_mk_eq {F F' : Diagram A B}
    (h : (Quot.mk _ F : IsotopyClass A B) = Quot.mk _ F') : F.IsDeformableTo F' :=
  (Equivalence.eqvGen_iff ⟨Diagram.IsDeformableTo.refl, Diagram.IsDeformableTo.symm,
    Diagram.IsDeformableTo.trans⟩).1 (Quot.eqvGen_exact h)

/-- The isotopy class of a class of diagrams up to motions of space. -/
def isotopyClass (A B : Boundary C) :
    Quot (Diagram.Isomorphic (A := A) (B := B)) → IsotopyClass A B :=
  Quot.map id fun _ _ => isDeformableTo_of_isomorphic

/-- Every isotopy class comes from a class of diagrams up to motions of space. -/
theorem isotopyClass_surjective (A B : Boundary C) : (isotopyClass A B).Surjective := by
  rintro ⟨F⟩
  exact ⟨Quot.mk _ F, rfl⟩

variable (k : Type w) [CommRing k]

/-- The linear combination of isotopy classes given by a linear combination of diagrams. -/
def classes (A B : Boundary C) : RibbonCat.Hom k A B →ₗ[k] IsotopyClass A B →₀ k :=
  Finsupp.lmapDomain k k (isotopyClass A B)

/-- The linear combination of isotopy classes that belongs to a diagram is its own class, with
coefficient one. -/
theorem classes_toHom (F : Diagram A B) :
    classes k A B (F.toHom k) = Finsupp.single (Quot.mk _ F) 1 := by
  unfold classes Diagram.toHom
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rfl

variable {k}

/-- The isotopy classes of a composite depend only on the isotopy classes of its factors. -/
theorem classes_stackHom {f f' : RibbonCat.Hom k A B} {g g' : RibbonCat.Hom k B D}
    (hf : classes k A B f = classes k A B f') (hg : classes k B D g = classes k B D g') :
    classes k A D (RibbonCat.stackHom k f g) = classes k A D (RibbonCat.stackHom k f' g') := by
  obtain ⟨L, hL⟩ := exists_bilinear_lmapDomain k (isotopyClass_surjective A B)
    (isotopyClass_surjective B D) (r := isotopyClass A D) RibbonCat.stackClass (by
      rintro ⟨F⟩ ⟨F'⟩ ⟨G⟩ ⟨G'⟩ hF hG
      obtain ⟨S, hS⟩ := F.exists_isStack G
      obtain ⟨S', hS'⟩ := F'.exists_isStack G'
      rw [RibbonCat.stackClass_mk hS, RibbonCat.stackClass_mk hS']
      exact Quot.sound (Export.isDeformableTo_of_isStack (isDeformableTo_of_mk_eq hF)
        (isDeformableTo_of_mk_eq hG) hS hS'))
  exact (hL f g).trans (Eq.trans (by rw [← classes, ← classes, hf, hg]) (hL f' g').symm)

/-- The isotopy classes of a juxtaposition depend only on the isotopy classes of its factors. -/
theorem classes_tensorHom {f f' : RibbonCat.Hom k A B} {g g' : RibbonCat.Hom k A' B'}
    (hf : classes k A B f = classes k A B f') (hg : classes k A' B' g = classes k A' B' g') :
    classes k (A.tensor A') (B.tensor B') (RibbonCat.tensorHom k f g) =
      classes k (A.tensor A') (B.tensor B') (RibbonCat.tensorHom k f' g') := by
  obtain ⟨L, hL⟩ := exists_bilinear_lmapDomain k (isotopyClass_surjective A B)
    (isotopyClass_surjective A' B') (r := isotopyClass (A.tensor A') (B.tensor B'))
    RibbonCat.tensorClass (by
      rintro ⟨F⟩ ⟨F'⟩ ⟨G⟩ ⟨G'⟩ hF hG
      obtain ⟨S, hS⟩ := F.exists_isTensor G
      obtain ⟨S', hS'⟩ := F'.exists_isTensor G'
      rw [RibbonCat.tensorClass_mk hS, RibbonCat.tensorClass_mk hS']
      exact Quot.sound (Export.isDeformableTo_of_isTensor (isDeformableTo_of_mk_eq hF)
        (isDeformableTo_of_mk_eq hG) hS hS'))
  exact (hL f g).trans (Eq.trans (by rw [← classes, ← classes, hf, hg]) (hL f' g').symm)

end Classes

/-! ### The category -/

variable (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- Two morphisms of the category of ribbon diagrams are related when they are the same linear
combination of isotopy classes. -/
def homRel : HomRel (RibbonCat k C) :=
  fun A B f g => classes k A B f = classes k A B g

attribute [local instance] RibbonCat.monoidalCategory RibbonCat.braidedCategory
  RibbonCat.rightRigidCategory Quotient.monoidalCategory Quotient.functorMonoidal
  Quotient.braidedCategory Quotient.functorBraided QuotientRibbon.rightRigid

instance congruence_homRel : Congruence (homRel k C) where
  equivalence := ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩
  comp_left _ _ _ h := classes_stackHom rfl h
  comp_right _ h := classes_stackHom h rfl

instance isStableUnderWhisker_homRel : HomRel.IsStableUnderWhisker (homRel k C) where
  whiskerLeft _ _ _ _ _ h := classes_tensorHom rfl h
  whiskerRight _ h := classes_tensorHom h rfl

/-- **The category of coloured ribbon graphs over the square up to isotopy.** Its objects are the
objects of the category of ribbon diagrams; its morphisms are the linear combinations of isotopy
classes of coloured ribbon diagrams, where ribbons may slide along the bases of coupons
(`FurtherNotions.RibbonIsotopy.homEquiv`). -/
abbrev IsotopyCat : Type u :=
  Quotient (homRel k C)

/-- Sums of related morphisms are related. -/
theorem homRel_add ⦃A B : RibbonCat k C⦄ (f₁ f₂ g₁ g₂ : A ⟶ B) (hf : homRel k C f₁ f₂)
    (hg : homRel k C g₁ g₂) : homRel k C (f₁ + g₁) (f₂ + g₂) :=
  ((classes k A B).map_add f₁ g₁).trans
    ((congrArg₂ (· + ·) hf hg).trans ((classes k A B).map_add f₂ g₂).symm)

/-- Multiples of related morphisms by the same number are related. -/
theorem homRel_smul (a : k) ⦃A B : RibbonCat k C⦄ (f₁ f₂ : A ⟶ B) (hf : homRel k C f₁ f₂) :
    homRel k C (a • f₁) (a • f₂) :=
  ((classes k A B).map_smul a f₁).trans
    ((congrArg (a • ·) hf).trans ((classes k A B).map_smul a f₂).symm)

instance preadditive : Preadditive (IsotopyCat k C) :=
  Quotient.preadditive (homRel k C) (homRel_add k C)

instance functor_additive : (Quotient.functor (homRel k C)).Additive :=
  Quotient.functor_additive (homRel k C) (homRel_add k C)

instance linear : Linear k (IsotopyCat k C) :=
  Quotient.linear k (homRel k C) (homRel_smul k C)

instance functor_linear : (Quotient.functor (homRel k C)).Linear k :=
  Quotient.linear_functor k (homRel k C) (homRel_smul k C)

/-- The twist of the category of ribbon graphs up to isotopy: ribbons make a full turn. -/
def twist : 𝟭 (IsotopyCat k C) ≅ 𝟭 (IsotopyCat k C) :=
  QuotientRibbon.twist (homRel k C) (RibbonCat.twistIso k C)

/-- **Ribbon graphs up to isotopy form a ribbon category**, and sending a diagram to its isotopy
class is a ribbon functor. -/
theorem isRibbonFunctor_functor :
    TensorCat.IsRibbonFunctor (Quotient.functor (homRel k C)) (RibbonCat.twistIso k C)
      (twist k C) :=
  QuotientRibbon.isRibbonFunctor_functor _ (RibbonCat.isRibbon_twistIso k C)

/-! ### The morphisms of diagrams -/

variable {C} {A B D A' B' : Boundary C}

/-- The object of the category of ribbon graphs up to isotopy given by a set of points. -/
abbrev isotopyObj (A : Boundary C) : IsotopyCat k C :=
  (Quotient.functor (homRel k C)).obj A

/-- The morphism of a diagram in the category of ribbon graphs up to isotopy. -/
def isotopyHom (F : Diagram A B) : isotopyObj k A ⟶ isotopyObj k B :=
  (Quotient.functor (homRel k C)).map (F.hom k)

/-- Isotopic diagrams are related. -/
theorem homRel_hom {F F' : Diagram A B} (h : F.IsDeformableTo F') :
    homRel k C (F.hom k) (F'.hom k) :=
  (classes_toHom k F).trans ((congrArg (Finsupp.single · 1) (Quot.sound h)).trans
    (classes_toHom k F').symm)

/-- **Two diagrams give the same morphism exactly when they are isotopic.** -/
theorem isotopyHom_eq_iff [Nontrivial k] {F F' : Diagram A B} :
    isotopyHom k F = isotopyHom k F' ↔ F.IsDeformableTo F' := by
  refine (Quotient.functor_map_eq_iff (homRel k C) (F.hom k) (F'.hom k)).trans
    ⟨fun h => isDeformableTo_of_mk_eq (Finsupp.single_left_injective (one_ne_zero (α := k)) ?_),
      homRel_hom k⟩
  exact (classes_toHom k F).symm.trans (Eq.trans h (classes_toHom k F'))

/-- The composite of the morphisms of two diagrams is the morphism of their stack. -/
theorem isotopyHom_comp {F : Diagram A B} {G : Diagram B D} {S : Diagram A D}
    (h : F.IsStack G S) : isotopyHom k F ≫ isotopyHom k G = isotopyHom k S :=
  congrArg (Quotient.functor (homRel k C)).map (RibbonCat.stackHom_toHom k h)

/-- The identity is the morphism of vertical ribbons. -/
theorem isotopyHom_of_isVertical {E : Diagram A A} (h : E.IsVertical) :
    isotopyHom k E = 𝟙 (isotopyObj k A) :=
  congrArg (Quotient.functor (homRel k C)).map (RibbonCat.idHom_eq k h).symm

/-- The tensor product of the morphisms of two diagrams is the morphism of their juxtaposition. -/
theorem isotopyHom_tensor {F : Diagram A B} {G : Diagram A' B'}
    {S : Diagram (A.tensor A') (B.tensor B')} (h : F.IsTensor G S) :
    isotopyHom k F ⊗ₘ isotopyHom k G = isotopyHom k S :=
  (QuotientRibbon.functor_map_tensorHom (homRel k C) (F.hom k) (G.hom k)).symm.trans
    (congrArg (Quotient.functor (homRel k C)).map (RibbonCat.tensorHom_toHom k h))

variable (A B) in
/-- The morphism given by a linear combination of isotopy classes. -/
def ofClasses : (IsotopyClass A B →₀ k) →ₗ[k] (isotopyObj k A ⟶ isotopyObj k B) :=
  Finsupp.linearCombination k (Quot.lift (fun F => isotopyHom k F) fun _ _ h =>
    (Quotient.functor_map_eq_iff (homRel k C) _ _).2 (homRel_hom k h))

/-- Read as a linear combination of isotopy classes and back, a linear combination of diagrams gives
its morphism in the category up to isotopy. -/
theorem ofClasses_classes (f : RibbonCat.Hom k A B) :
    ofClasses k A B (classes k A B f) = (Quotient.functor (homRel k C)).map f := by
  induction f using RibbonCat.hom_induction with
  | zero =>
    rw [map_zero, map_zero]
    exact ((Quotient.functor (homRel k C)).map_zero A B).symm
  | add f g hf hg =>
    rw [map_add, map_add, hf, hg]
    exact ((Quotient.functor (homRel k C)).map_add (X := A) (Y := B)).symm
  | smul x F =>
    rw [map_smul, map_smul, classes_toHom, ofClasses, Finsupp.linearCombination_single, one_smul]
    exact ((Quotient.functor (homRel k C)).map_smul x (F.hom k)).symm

variable (A B) in
/-- **The morphisms are the linear combinations of isotopy classes.** -/
def homEquiv : (IsotopyClass A B →₀ k) ≃ₗ[k] (isotopyObj k A ⟶ isotopyObj k B) :=
  LinearEquiv.ofBijective (ofClasses k A B) (by
    have hs : Function.Surjective (classes k A B) :=
      Finsupp.mapDomain_surjective (isotopyClass_surjective A B)
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      obtain ⟨f, rfl⟩ := hs x
      rw [ofClasses_classes] at hx
      have h : homRel k C (X := A) (Y := B) f (0 : RibbonCat.Hom k A B) :=
        (Quotient.functor_map_eq_iff (homRel k C) f (0 : RibbonCat.Hom k A B)).1
          (hx.trans ((Quotient.functor (homRel k C)).map_zero A B).symm)
      exact h.trans (map_zero _)
    · rintro ⟨f⟩
      exact ⟨classes k A B f, ofClasses_classes k f⟩)

end FurtherNotions.RibbonIsotopy
