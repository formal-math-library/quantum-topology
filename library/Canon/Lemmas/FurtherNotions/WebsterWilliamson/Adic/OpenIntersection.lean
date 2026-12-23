import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.WeilComplexes
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MemberStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenUnions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.OpenSupport
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.SeveralFunctions
import Canon.StatementNotions.WebsterWilliamson.Adic.Extension

/-!
# Extensions from an intersection of open substacks

A complex has extensions from an open substack: the restriction, extended by zero, and its derived
direct image. The extensions of one kind from several open substacks, one after the other, are the
extension from the intersection.

## Main definitions

* `FurtherNotions.WebsterWilliamson.adicExtension F E U`: the extensions of complexes of `ℓ`-adic
  systems.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_extensionByZero_inter_iso`: the extensions by zero of
  sheaves on the charts.
* `FurtherNotions.WebsterWilliamson.nonempty_adicExtension_iso_foldr`: the extensions of complexes of
  `ℓ`-adic systems.
-/

open CategoryTheory Functor Limits WebsterWilliamson
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] {L : A ⥤ B} {E : B ⥤ A}
  (adj : E ⊣ L) [∀ X, Mono (adj.counit.app X)]

omit [Abelian B] in
/-- An object is the extension by zero of its restriction to an open part, if it has no maps to the
objects that vanish there. -/
theorem isIso_counit_of_hom_eq_zero {X : A}
    (h : ∀ f : X ⟶ (cokernel adj.counit).obj X, f = 0) : IsIso (adj.counit.app X) :=
  have hS := shortExact_counit adj X
  have := hS.epi_g
  hS.isIso_f_iff.2 (IsZero.of_epi_eq_zero ((cokernel.π adj.counit).app X) (h _))

variable [L.Additive] [E.Additive] [PreservesFiniteColimits L]

/-- An exact functor inverts the inclusion of an extension by zero, if it kills the objects that
vanish on the open part. -/
theorem isIso_map_counit {C : Type*} [Category* C] [Abelian C] (G : A ⥤ C) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (h : ∀ X, L.kernel X → G.kernel X)
    (X : A) : IsIso (G.map (adj.counit.app X)) :=
  ((shortExact_counit adj X).map_of_exact G).isIso_f_iff.2 (h _ (kernel_cokernel_counit adj X))

variable [PreservesFiniteLimits L] {B₁ B₂ : Type*} [Category* B₁] [Category* B₂] [Abelian B₁]
  [Abelian B₂] {L₁ : A ⥤ B₁} {L₂ : A ⥤ B₂} {E₁ R₁ : B₁ ⥤ A} {E₂ : B₂ ⥤ A} [L₁.Additive]
  [L₂.Additive] [E₁.Additive] [E₂.Additive] [PreservesFiniteColimits L₁]
  [PreservesFiniteColimits L₂] (adj₁ : E₁ ⊣ L₁) (adj₁' : L₁ ⊣ R₁) (adj₂ : E₂ ⊣ L₂)
  [∀ X, Mono (adj₁.counit.app X)] [∀ X, Mono (adj₂.counit.app X)]

include adj adj₁ adj₁' adj₂ in
/-- The extensions by zero from two open parts, one after the other, are the extension by zero from
a third one, if this is their intersection. -/
theorem nonempty_counit_comp_iso (h₁ : ∀ X, L₁.kernel X → L.kernel X)
    (h₂ : ∀ X, L₂.kernel X → L.kernel X)
    (h : ∀ X, L.kernel X → L₂.kernel (R₁.obj (L₁.obj X))) :
    Nonempty ((L₂ ⋙ E₂) ⋙ L₁ ⋙ E₁ ≅ L ⋙ E) := by
  let T := (L₂ ⋙ E₂) ⋙ L₁ ⋙ E₁
  let c : T ⟶ L₂ ⋙ E₂ := whiskerLeft (L₂ ⋙ E₂) adj₁.counit
  let a : T ⋙ L ⋙ E ⟶ (L₂ ⋙ E₂) ⋙ L ⋙ E := whiskerRight c (L ⋙ E)
  let a' : (L₂ ⋙ E₂) ⋙ L ⋙ E ⟶ 𝟭 A ⋙ L ⋙ E := whiskerRight adj₂.counit (L ⋙ E)
  let b : T ⋙ L ⋙ E ⟶ T ⋙ 𝟭 A := whiskerLeft T adj.counit
  have : IsIso a := @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun X ↦
    have := isIso_map_counit adj₁ L h₁ (E₂.obj (L₂.obj X))
    inferInstanceAs (IsIso (E.map (L.map (adj₁.counit.app (E₂.obj (L₂.obj X))))))
  have : IsIso a' := @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun X ↦
    have := isIso_map_counit adj₂ L h₂ X
    inferInstanceAs (IsIso (E.map (L.map (adj₂.counit.app X))))
  have : IsIso b := @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun X ↦
    isIso_counit_of_hom_eq_zero adj fun f ↦ (adj₁.homEquiv _ _).injective
      ((adj₁'.homEquiv _ _).injective ((adj₂.homEquiv _ _).injective
        ((h _ (kernel_cokernel_counit adj _)).eq_of_tgt _ _)))
  exact ⟨(rightUnitor T).symm ≪≫ (asIso b).symm ≪≫ asIso a ≪≫ asIso a' ≪≫ leftUnitor _⟩

end

open Charts QuotientStack Opposite

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {U V W : OpenPart S}

/-- The direct image from `U` of the restriction of a sheaf vanishes on `V`, if the sheaf vanishes
on the intersection. -/
theorem isZero_restriction_directImage
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ U.1 A → x ∈ V.1 A → x ∈ W.1 A)
    {Y : Charts.WeilSheaf S F R} (hY : IsZero ((Charts.restriction F R W).obj Y)) :
    IsZero ((Charts.restriction F R V).obj
      ((directImage F R U).obj ((Charts.restriction F R U).obj Y))) := by
  refine (isZero_restriction_iff_subsingleton _).2 fun p hp ↦ ModuleCat.subsingleton_of_isZero
    ((IsZero.iff_id_eq_zero _).2 (directImage_hom_ext fun q g hq ↦ IsZero.eq_of_tgt ?_ _ _))
  let G := sheafToPresheaf (openTopology F U) (ModuleCat.{0} R) ⋙
    (evaluation _ _).obj (op (⟨q, hq⟩ : (openSubstack F U).FullSubcategory))
  exact (isZero_sections hY (h _ _ hq (openSubstack_of_hom F V g hp))).of_iso
    (G.mapIso (asIso ((Charts.restrictionAdjunction F R U).counit.app
      ((Charts.restriction F R U).obj Y))))

variable (F R) in
/-- The extensions by zero from two open substacks, one after the other, are the extension by zero
from the intersection. -/
theorem nonempty_extensionByZero_inter_iso
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ W.1 A ↔ x ∈ U.1 A ∧ x ∈ V.1 A) :
    Nonempty ((Charts.restriction F R V ⋙ extensionByZero F R V) ⋙
      Charts.restriction F R U ⋙ extensionByZero F R U ≅
        Charts.restriction F R W ⋙ extensionByZero F R W) := by
  have key {U : OpenPart S} (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ W.1 A → x ∈ U.1 A) (Y : Charts.WeilSheaf S F R)
      (hY : (Charts.restriction F R U).kernel Y) : (Charts.restriction F R W).kernel Y :=
    (isZero_restriction_iff_subsingleton _).2 fun p hp ↦
      (isZero_restriction_iff_subsingleton _).1 hY p (h _ _ hp)
  have h₁ (U : OpenPart S) : PreservesFiniteColimits (Charts.restriction F R U) :=
    have := (Charts.restrictionAdjunction F R U).leftAdjoint_preservesColimits
    inferInstance
  have h₂ : PreservesFiniteLimits (Charts.restriction F R W) :=
    have := (extensionByZeroAdjunction F R W).rightAdjoint_preservesLimits
    inferInstance
  exact nonempty_counit_comp_iso (extensionByZeroAdjunction F R W) (extensionByZeroAdjunction F R U)
    (Charts.restrictionAdjunction F R U) (extensionByZeroAdjunction F R V)
    (key fun A _ _ x hx ↦ ((h A x).1 hx).1) (key fun A _ _ x hx ↦ ((h A x).1 hx).2)
    fun Y ↦ isZero_restriction_directImage fun A _ _ x hx hx' ↦ (h A x).2 ⟨hx, hx'⟩

variable (F R) in
/-- A sheaf is the extension by zero of its restriction to everything. -/
theorem nonempty_extensionByZero_top_iso
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), x ∈ W.1 A) :
    Nonempty (Charts.restriction F R W ⋙ extensionByZero F R W ≅ 𝟭 _) := by
  have : PreservesFiniteColimits (Charts.restriction F R W) :=
    have := (Charts.restrictionAdjunction F R W).leftAdjoint_preservesColimits
    inferInstance
  have : IsIso (extensionByZeroAdjunction F R W).counit :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun X ↦
      isIso_counit_of_hom_eq_zero _ fun f ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
        (isZero_sections (kernel_cokernel_counit (extensionByZeroAdjunction F R W) X)
          (q := p.unop) (h _ _)).eq_of_tgt _ _))
  exact ⟨asIso (extensionByZeroAdjunction F R W).counit⟩

section

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] {I : A ⥤ B} {T : C ⥤ B}
  {G G' : A ⥤ A} {K K' : B ⥤ B} {H H' : C ⥤ C}

/-- The composites of functors that correspond to each other. -/
def correspondComp (i : G ⋙ I ≅ I ⋙ K) (i' : G' ⋙ I ≅ I ⋙ K') : (G ⋙ G') ⋙ I ≅ I ⋙ K ⋙ K' :=
  isoWhiskerLeft G i' ≪≫ isoWhiskerRight i K'

variable (I T) [I.Full] [I.Faithful] [T.IsEquivalence]

/-- Functors that correspond to isomorphic functors, along a fully faithful functor and an
equivalence, are isomorphic. -/
theorem nonempty_iso_of_correspond (i : G ⋙ I ≅ I ⋙ K) (i' : G' ⋙ I ≅ I ⋙ K') (j : H ⋙ T ≅ T ⋙ K)
    (j' : H' ⋙ T ≅ T ⋙ K') (e : H ≅ H') : Nonempty (G ≅ G') := by
  let e' : T ⋙ K ≅ T ⋙ K' := j.symm ≪≫ isoWhiskerRight e T ≪≫ j'
  let e'' : K ≅ K' := (T.asEquivalence.invFunIdAssoc K).symm ≪≫ isoWhiskerLeft T.inv e' ≪≫
    T.asEquivalence.invFunIdAssoc K'
  exact ⟨fullyFaithfulCancelRight I (i ≪≫ isoWhiskerLeft I e'' ≪≫ i'.symm)⟩

end

section Adic

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) {U V W : OpenPart S}

/-- The extension by zero of the restriction of an `ℓ`-adic system is that of a Weil system. -/
def restrictionExtensionIso (U : OpenPart S) :
    (Adic.restriction F E U ⋙ (Adic.restriction F E U).leftAdjoint) ⋙ adicι S F E ≅ adicι S F E ⋙
      Weil.restriction F U (IntegerRing E) ⋙ (Weil.restriction F U (IntegerRing E)).leftAdjoint :=
  isoWhiskerLeft (Adic.restriction F E U) (leftAdjointRestrictionIso F E U)

/-- For `ℓ`-adic systems, the extensions by zero from two open substacks, one after the other, are
the extension by zero from the intersection. -/
theorem nonempty_leftAdjoint_inter_iso
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ W.1 A ↔ x ∈ U.1 A ∧ x ∈ V.1 A) :
    Nonempty ((Adic.restriction F E V ⋙ (Adic.restriction F E V).leftAdjoint) ⋙
      Adic.restriction F E U ⋙ (Adic.restriction F E U).leftAdjoint ≅
        Adic.restriction F E W ⋙ (Adic.restriction F E W).leftAdjoint) := by
  obtain ⟨e⟩ := nonempty_extensionByZero_inter_iso F (IntegerRing E) h
  let j (U : OpenPart S) :=
    counitSquare (_root_.WebsterWilliamson.restrictionIso F (IntegerRing E) U)
      (extensionByZeroAdjunction F (IntegerRing E) U) (.ofIsRightAdjoint _)
  exact nonempty_iso_of_correspond (adicι S F E) (toSystem S F (IntegerRing E))
    (correspondComp (restrictionExtensionIso F E V) (restrictionExtensionIso F E U))
    (restrictionExtensionIso F E W) (correspondComp (j V) (j U)) (j W) e

/-- For `ℓ`-adic systems, the extension by zero of the restriction to everything is the identity. -/
theorem nonempty_leftAdjoint_top_iso
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), x ∈ W.1 A) :
    Nonempty (Adic.restriction F E W ⋙ (Adic.restriction F E W).leftAdjoint ≅ 𝟭 _) := by
  obtain ⟨e⟩ := nonempty_extensionByZero_top_iso F (IntegerRing E) h
  exact nonempty_iso_of_correspond (adicι S F E) (toSystem S F (IntegerRing E))
    (restrictionExtensionIso F E W) (K' := 𝟭 _) (Iso.refl _)
    (counitSquare (_root_.WebsterWilliamson.restrictionIso F (IntegerRing E) W)
      (extensionByZeroAdjunction F (IntegerRing E) W) (.ofIsRightAdjoint _)) (Iso.refl _) e

/-- The extensions of the restriction of a complex of `ℓ`-adic systems to an open substack: the
derived direct image `j_* j^*` for `true`, and the extension by zero `j_! j^*` for `false`. -/
def adicExtension (U : OpenPart S) : Bool →
    DerivedCategory.Plus (Adic.ModuleSystem S F E) ⥤ DerivedCategory.Plus (Adic.ModuleSystem S F E)
  | true => (Adic.restriction F E U).mapDerivedPlus ⋙ Adic.directImage F E U
  | false => (Adic.restriction F E U).mapDerivedPlus ⋙ Adic.extensionByZero F E U

/-- The extension by zero is left adjoint to the derived direct image. -/
def adicExtensionAdjunction (U : OpenPart S) :
    adicExtension F E U false ⊣ adicExtension F E U true :=
  (Adjunction.ofIsLeftAdjoint (Adic.restriction F E U)).derivedPlus.comp
    ((Adjunction.ofIsRightAdjoint (Adic.restriction F E U)).derivedPlus.ofNatIsoRight
      (rightDerivedExactIso _))

/-- The extensions of one kind from two open substacks, one after the other, are the extension from
the intersection. -/
theorem nonempty_adicExtension_inter_iso
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ W.1 A ↔ x ∈ U.1 A ∧ x ∈ V.1 A) (b : Bool) :
    Nonempty (adicExtension F E V b ⋙ adicExtension F E U b ≅ adicExtension F E W b) := by
  have key {U V : OpenPart S} (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ W.1 A ↔ x ∈ U.1 A ∧ x ∈ V.1 A) :
      Nonempty (adicExtension F E V false ⋙ adicExtension F E U false ≅
        adicExtension F E W false) := by
    obtain ⟨e⟩ := nonempty_leftAdjoint_inter_iso F E h
    let e' (U : OpenPart S) := (Adic.restriction F E U).mapDerivedPlusComp
      (Adic.restriction F E U).leftAdjoint
    exact ⟨isoWhiskerRight (e' V).symm _ ≪≫ isoWhiskerLeft _ (e' U).symm ≪≫
      (mapDerivedPlusComp _ _).symm ≪≫ NatIso.mapDerivedPlus e ≪≫ e' W⟩
  cases b
  · exact key h
  · obtain ⟨e⟩ := key (U := V) (V := U) fun A _ _ x ↦ (h A x).trans and_comm
    exact ⟨(((adicExtensionAdjunction F E U).comp (adicExtensionAdjunction F E V)).ofNatIsoLeft
      e).rightAdjointUniq (adicExtensionAdjunction F E W)⟩

/-- The extensions of the restriction of a complex to everything are the complex. -/
theorem nonempty_adicExtension_top_iso
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), x ∈ W.1 A) (b : Bool) :
    Nonempty (adicExtension F E W b ≅ 𝟭 _) := by
  obtain ⟨e⟩ := nonempty_leftAdjoint_top_iso F E h
  let e' : adicExtension F E W false ≅ 𝟭 _ :=
    ((Adic.restriction F E W).mapDerivedPlusComp (Adic.restriction F E W).leftAdjoint).symm ≪≫
      NatIso.mapDerivedPlus e ≪≫ mapDerivedPlusId _
  cases b
  · exact ⟨e'⟩
  · exact ⟨((adicExtensionAdjunction F E W).ofNatIsoLeft e').rightAdjointUniq .id⟩

variable {F E} {ι : Type*} (c : ι → OpenPart S)

omit [Fintype k] in
/-- The intersection of finitely many open substacks is an open substack. -/
theorem exists_inter_list (l : List ι) :
    ∃ V : OpenPart S, ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ V.1 A ↔ ∀ a ∈ l, x ∈ (c a).1 A := by
  induction l with
  | nil => exact ⟨⟨fun _ _ _ ↦ ⊤, fun _ _ _ _ ↦ ⟨⊤, fun _ _ _ _ ↦
      iff_of_true trivial (Ideal.map_top _)⟩⟩, fun _ _ _ _ ↦ iff_of_true trivial (by simp)⟩
  | cons a l ih =>
    obtain ⟨V, hV⟩ := ih
    obtain ⟨W, hW⟩ := OpenPart.exists_inter (c a) V
    exact ⟨W, fun A _ _ x ↦ by rw [hW, hV, List.forall_mem_cons]⟩

/-- The extensions of one kind from several open substacks, one after the other, are the extension
from the intersection. -/
theorem nonempty_adicExtension_iso_foldr {l : List ι}
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ W.1 A ↔ ∀ a ∈ l, x ∈ (c a).1 A) (b : Bool)
    (K : DerivedCategory.Plus (Adic.ModuleSystem S F E)) : Nonempty ((adicExtension F E W b).obj K ≅
      l.foldr (fun a ↦ (adicExtension F E (c a) b).obj) K) := by
  induction l generalizing W with
  | nil =>
    obtain ⟨e⟩ := nonempty_adicExtension_top_iso F E (fun A _ _ x ↦ (h A x).2 (by simp)) b
    exact ⟨e.app K⟩
  | cons a l ih =>
    obtain ⟨V, hV⟩ := exists_inter_list c l
    obtain ⟨e⟩ := nonempty_adicExtension_inter_iso F E (U := c a) (V := V) (W := W)
      (fun A _ _ x ↦ by rw [h, hV, List.forall_mem_cons]) b
    exact (ih hV).map fun e' ↦ e.symm.app K ≪≫ (adicExtension F E (c a) b).mapIso e'

end Adic

end FurtherNotions.WebsterWilliamson
