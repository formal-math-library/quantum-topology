import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.Classes
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.TwistMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.ClosedQuotient
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MemberStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SingleCover

/-!
# Cohomology classes on closed substacks as maps

The cohomology classes on the complement of an open part are the maps from a shift of the regular
sheaf to the restriction of a twist of the constant sheaf. This is compatible with the restriction
of classes and with inverse images for smooth maps.

## Main definitions

* `FurtherNotions.WebsterWilliamson.closedPartTwistIso F ℓ U b`: the restriction of a twist of the
  constant sheaf, as a complex.
* `FurtherNotions.WebsterWilliamson.closedClass hs U`: the classes as maps.

## Main results

* `FurtherNotions.WebsterWilliamson.closedClass_restrictPull`,
  `FurtherNotions.WebsterWilliamson.closedClass_closedPull`: inverse images.
* `FurtherNotions.WebsterWilliamson.eq_zero_of_lt`: there are no classes of negative degree.
* `FurtherNotions.WebsterWilliamson.isIso_fromSupport`: sections without a condition on the support.
-/

open CategoryTheory DerivedCategory Functor Limits Abelian WebsterWilliamson QuotientStack
open _root_.StatementNotions.EtaleCohomology _root_.StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

section Quotient

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {U : OpenPart S}

/-- The restriction of a sheaf to the complement of an open substack, as a complex with a shift. -/
theorem exists_closedPart_shift_iso {X Y : WeilSheaf S F R} {s : X ⟶ Y}
    (hs : IsOpenQuotient (openSubstack_of_hom F U) s) (n : ℤ) :
    ∃ e : (Charts.closedPart F R U false).obj (((Plus.singleFunctor _ 0).obj X)⟦n⟧) ≅
      ((Plus.singleFunctor _ 0).obj Y)⟦n⟧,
      (toClosed F R U).app _ ≫ e.hom = ((Plus.singleFunctor _ 0).map s)⟦n⟧' := by
  let adj := extensionByZeroAdjunction F R U
  let adj' := Charts.restrictionAdjunction F R U
  let K := Plus.singleFunctor (WeilSheaf S F R) 0
  let η := toClosed F R U
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R U false
  obtain ⟨_, _⟩ := exists_isTriangulated_extension F R U false
  have h := isLocalisation_extension adj adj'
  obtain ⟨e, he⟩ := (isOpenQuotient_cokernel_π U X).exists_iso hs
  have := adj'.leftAdjoint_preservesColimits
  have h₀ : IsIso ((cokernel.π adj.counit).app Y) :=
    isIso_map_cokernel_π adj (𝟭 _) ((extensionByZero F R U).map_isZero
      ((kernel_cokernel_counit adj X).of_iso ((Charts.restriction F R U).mapIso e.symm)))
  have h₀' : (cokernel adj.counit).map s = e.hom ≫ (cokernel.π adj.counit).app Y := by
    have : Epi ((cokernel.π adj.counit).app X) :=
      epi_of_isColimit_cofork (isColimitCokernelApp adj.counit X)
    rw [← cancel_epi ((cokernel.π adj.counit).app X), reassoc_of% he]
    exact ((cokernel.π adj.counit).naturality s).symm
  have h₁ : IsIso (η.app ((K.obj Y)⟦n⟧)) := by
    have h₂ : IsIso (η.app (K.obj Y)) := isIso_app_single adj adj' h₀
    obtain ⟨δ, hδ⟩ := h.1 (K.obj Y)
    obtain ⟨δ', hδ'⟩ := h.1 ((K.obj Y)⟦n⟧)
    have h₃ := (Pretriangulated.Triangle.isZero₁_iff_isIso₂ _ hδ).2 h₂
    refine (Pretriangulated.Triangle.isZero₁_iff_isIso₂ _ hδ').1 ?_
    exact ((shiftFunctor _ n).map_isZero h₃).of_iso
      (((extension F R U false).commShiftIso n).app (K.obj Y))
  have h₂ : IsIso ((Charts.closedPart F R U false).map ((K.map s)⟦n⟧')) := by
    have h₃ : IsIso ((Charts.closedPart F R U false).map (K.map s)) :=
      isIso_map_single adj adj' (h₀' ▸ inferInstance)
    exact (NatIso.isIso_map_iff ((Charts.closedPart F R U false).commShiftIso n) (K.map s)).2
      (inferInstanceAs (IsIso (((Charts.closedPart F R U false).map (K.map s))⟦n⟧')))
  refine ⟨asIso ((Charts.closedPart F R U false).map ((K.map s)⟦n⟧')) ≪≫
    (asIso (η.app ((K.obj Y)⟦n⟧))).symm, ?_⟩
  have h₃ : (K.map s)⟦n⟧' ≫ η.app ((K.obj Y)⟦n⟧) = η.app ((K.obj X)⟦n⟧) ≫
    (Charts.closedPart F R U false).map ((K.map s)⟦n⟧') := η.naturality ((K.map s)⟦n⟧')
  exact (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2 h₃.symm)

/-- The same for the members of a family of sheaves, with their shifts. -/
theorem exists_twist_iso_closedPart {O O' : ℤ → WeilSheaf S F R} {b : ℤ} {s : O b ⟶ O' b}
    (hs : IsOpenQuotient (openSubstack_of_hom F U) s) :
    ∃ e : twist O' b ≅ (Charts.closedPart F R U false).obj (twist O b),
      twistHom s ≫ e.hom = (toClosed F R U).app (twist O b) :=
  have ⟨e, he⟩ := exists_closedPart_shift_iso hs (2 * b)
  ⟨e.symm, (Iso.comp_inv_eq e).2 he.symm⟩

/-- The sections with support in the complement of an empty open part are all sections. -/
theorem isIso_fromSupport (hU : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ U.1 A → Subsingleton A) (X : Plus (WeilSheaf S F R)) :
    IsIso ((fromSupport F R U).app X) := by
  obtain ⟨δ, hδ⟩ := (isLocalisation_directImage (extensionByZeroAdjunction F R U)
    (Charts.restrictionAdjunction F R U)).1 X
  refine (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hδ).1 ((isZero_extension_true_iff _).2
    fun n ↦ (isZero_restriction_iff_subsingleton _).2 fun p hp ↦ ?_)
  have := hU _ _ hp
  exact subsingleton_section _

end Quotient

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {S T : QuotientStack k}
  {b s : ℤ} {n : ℕ}

section Iso

variable (F ℓ) (U : OpenPart S) (b : ℤ)

/-- The restriction of a twist of the constant sheaf to a closed substack is a shifted sheaf. -/
theorem exists_closedPartTwistIso :
    ∃ e : twist (closedTwist F ℓ U) b ≅ (closedPart F ℤ_[ℓ] U false).obj (constantTwist F ℓ S b),
      twistHom (toClosedTwist F ℓ U b) ≫ e.hom =
        (toClosed F ℤ_[ℓ] U).app (constantTwist F ℓ S b) :=
  exists_twist_iso_closedPart (O := constantSheaf F ℓ ∅) (O' := closedTwist F ℓ U)
    (s := toClosedTwist F ℓ U b) (isOpenQuotient_toClosedPart _ _)

/-- The restriction of a twist of the constant sheaf to a closed substack, as a complex. -/
def closedPartTwistIso :
    twist (closedTwist F ℓ U) b ≅ (closedPart F ℤ_[ℓ] U false).obj (constantTwist F ℓ S b) :=
  (exists_closedPartTwistIso F ℓ U b).choose

/-- The restriction of twists of the constant sheaf. -/
theorem twistHom_comp_closedPartTwistIso : twistHom (toClosedTwist F ℓ U b) ≫
    (closedPartTwistIso F ℓ U b).hom = (toClosed F ℤ_[ℓ] U).app (constantTwist F ℓ S b) :=
  (exists_closedPartTwistIso F ℓ U b).choose_spec

end Iso

omit [NeZero (ℓ : k)] in
/-- The inverse image of a class. -/
theorem classPull_apply {φ : Map S T} (hφ : φ.IsSmooth)
    {M : Plus (Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))}
    {M' : Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))}
    (ν : (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.obj M ⟶ M') (x : regularShift F ℓ T s ⟶ M) :
    classPull hφ ν x = (shiftIso (inverseImage hφ ℤ_[ℓ]) s (regularIso F hφ ℓ)).inv ≫
      (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map x ≫ ν :=
  rfl

/-- There are no classes of negative degree. -/
theorem eq_zero_of_lt (U : OpenPart S) (h : 2 * b < s)
    (x : regularShift F ℓ S s ⟶ (closedPart F ℤ_[ℓ] U false).obj (constantTwist F ℓ S b)) : x = 0 :=
  (cancel_mono (closedPartTwistIso F ℓ U b).inv).1 ((eq_zero_of_single_shift_lt h _).trans
    zero_comp.symm)

variable [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

/-- The classes on the complement of an open part, as maps from a shift of the regular sheaf. -/
def closedClass (hs : s + n = 2 * b) (U : OpenPart S) : ClosedClass F ℓ U b n ≃+
    (regularShift F ℓ S s ⟶ (closedPart F ℤ_[ℓ] U false).obj (constantTwist F ℓ S b)) :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (fun x : ClosedClass F ℓ U b n ↦
    toTwist hs x ≫ (closedPartTwistIso F ℓ U b).hom) fun x y ↦ by
      rw [toTwist_add, Preadditive.add_comp])
    ((closedPartTwistIso F ℓ U b).homToEquiv.bijective.comp (bijective_extShift hs))

/-- A class on the complement of an open part as a map. -/
theorem closedClass_apply (hs : s + n = 2 * b) (U : OpenPart S) (x : ClosedClass F ℓ U b n) :
    closedClass hs U x = toTwist hs x ≫ (closedPartTwistIso F ℓ U b).hom :=
  rfl

/-- The restriction of a class to the complement of an open part. -/
theorem closedClass_comp (hs : s + n = 2 * b) (U : OpenPart S)
    (y : Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ)
      (constantSheaf F ℓ ∅ b) n) :
    closedClass hs U (y.comp (Ext.mk₀ (toClosedTwist F ℓ U b)) (add_zero n)) =
      extShift y hs ≫ (toClosed F ℤ_[ℓ] U).app (constantTwist F ℓ S b) := by
  have h := extShift_comp y (Ext.mk₀ (toClosedTwist F ℓ U b)) (add_zero n) hs (add_zero (2 * b))
  rw [extShift_mk₀] at h
  exact (congrArg (· ≫ _) h.symm).trans ((Category.assoc _ _ _).trans
    (congrArg (extShift y hs ≫ ·) (twistHom_comp_closedPartTwistIso F ℓ U b)))

variable (hs : s + n = 2 * b) {φ : Map S T} (hφ : φ.IsSmooth) {U : OpenPart S} {V : OpenPart T}

/-- The restrictions of the inverse images of classes. -/
theorem closedClass_restrictPull (y : Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))
    (regularSheaf T F ℓ) (constantSheaf F ℓ ∅ b) n) :
    closedClass hs U (restrictPull F ℓ hφ U b n y) =
      classPull hφ ((twistIso (constantIso F hφ ℓ) b).hom ≫
        (toClosed F ℤ_[ℓ] U).app (constantTwist F ℓ S b)) (extShift y hs) := by
  have h₁ := toTwist_extPush_comp (A := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))
    (B := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (O := constantSheaf F ℓ ∅)
    (M := closedTwist F ℓ U) ℤ_[ℓ] (regularIso F hφ ℓ) hs y (twistPush_comp_comp
      (e := constantIso F hφ ℓ) (M' := closedTwist F ℓ U)
      (twistHom_comp_closedPartTwistIso F ℓ U b))
  exact (closedClass_apply hs U (extPush ℤ_[ℓ] (regularIso F hφ ℓ) _ n y)).trans
    (h₁.trans (classPull_apply (M := constantTwist F ℓ T b) hφ _ _).symm)

/-- The inverse images of classes on complements of open parts. -/
theorem closedClass_closedPull (h : φ.RespectsClosed U V) (x : ClosedClass F ℓ V b n) :
    closedClass hs U (closedPull F ℓ hφ h b n x) =
      classPull hφ (mapClosed hφ h (twistIso (constantIso F hφ ℓ) b).hom) (closedClass hs V x) := by
  have h₁ := map_comp_twistPush_comp (A := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))
    (B := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (e := constantIso F hφ ℓ)
    (O' := closedTwist F ℓ V) (M' := closedTwist F ℓ U) (map_toClosedTwist hφ h)
    (twistHom_comp_closedPartTwistIso F ℓ V b) (twistHom_comp_closedPartTwistIso F ℓ U b)
  have h₂ := toTwist_extPush_comp_map (A := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))
    (B := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (O := closedTwist F ℓ V)
    (M := closedTwist F ℓ U) ℤ_[ℓ] (regularIso F hφ ℓ) hs x (eq_mapClosed hφ h h₁)
  exact (closedClass_apply hs U (extPush ℤ_[ℓ] (regularIso F hφ ℓ) _ n x)).trans
    (h₂.trans ((congrArg (classPull hφ _) (closedClass_apply hs V x)).trans
      (classPull_apply hφ _ _)).symm)

omit [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] in
/-- The inverse images of sections with support in closed parts, without the support. -/
theorem ClosedOver.Hom.classPull_sectionsMap_comp {P Q : ClosedOver S} (f : P.Hom Q) {c : ℤ}
    (m : (inverseImage f.isSmooth ℤ_[ℓ]).mapDerivedPlus.obj (constantTwist F ℓ Q.source b) ⟶
      constantTwist F ℓ P.source c)
    (x : regularShift F ℓ Q.source s ⟶ (Q.sections F ℓ).obj (constantTwist F ℓ Q.source b)) :
    classPull f.isSmooth (f.sectionsMap m) x ≫ (fromSupport F ℤ_[ℓ] P.support).app
        ((closedPart F ℤ_[ℓ] P.closed false).obj (constantTwist F ℓ P.source c)) =
      classPull f.isSmooth (mapClosed f.isSmooth f.mem_closed m)
        (x ≫ (fromSupport F ℤ_[ℓ] Q.support).app
          ((closedPart F ℤ_[ℓ] Q.closed false).obj (constantTwist F ℓ Q.source b))) :=
  (classPull_naturality f.isSmooth x (mapSupport_comp f.isSmooth f.mem_support _).symm).symm

end FurtherNotions.WebsterWilliamson
