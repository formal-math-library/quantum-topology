import Canon.LanglandsStatement.CrossChain
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.AffineTransport
import Canon.Lemmas.LanglandsSpectral.HK.Segal.CompositeNodes
import Canon.Lemmas.LanglandsSpectral.HK.Segal.MorphismsFromCuts

/-!
# The bundle off all labels of a composite seen from its parts

Let an operation map to an outer part whose labels are all of its labels.  The bundle of the outer
part off all labels is one off all labels of the whole; it maps to every bundle of the outer part,
and through a part common with another one to every bundle of that one.  All of this lies over the
maps to the product of the curve with the test scheme.

## Main definitions

* `LanglandsTheory.Segal.inverseMap`
* `LanglandsTheory.Segal.topBundle`, `topOuter`, `topInner`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Segal

section Inverse

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' : Over B} {f : Y' ⟶ Y}
  {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'} (e : MapOver f Q P) [IsIso f]

/-- A map of torsors over an isomorphism of bases, backwards. -/
def inverseMap : MapOver (inv f) P Q :=
  e.lift (MapOver.idMap P rfl) (inv f) (IsIso.inv_hom_id f)

@[reassoc (attr := simp)]
theorem inverseMap_comp : (inverseMap e).hom ≫ e.hom = 𝟙 P.tot :=
  MapOver.lift_hom_fst _ _ _ _

@[reassoc (attr := simp)]
theorem comp_inverseMap : e.hom ≫ (inverseMap e).hom = 𝟙 Q.tot := by
  refine e.isPullback.hom_ext ?_ ?_
  · rw [Category.assoc, inverseMap_comp, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, (inverseMap e).isPullback.w, ← Category.assoc, e.isPullback.w,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]

end Inverse

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

omit [IsSmoothProjectiveCurve X.hom] in
/-- The map of test schemes of two maps of algebras on the product with the curve. -/
theorem whiskerLeft_testHom_comp {R R' R'' : CommAlgCat.{u} k} (φ : R ⟶ R') (ψ : R' ⟶ R'') :
    X ◁ testHom ψ ≫ X ◁ testHom φ = X ◁ testHom (φ ≫ ψ) := by
  rw [PuncturedDiscData.testHom_comp, MonoidalCategory.whiskerLeft_comp]

/-- The map of a lifted part of the curve to the product, read on the part. -/
theorem liftDomain_domainι {A B : GlobalChain.{u, w} X G} (o : A.operation ⟶ B.operation)
    (φ : A.algebra ⟶ B.algebra)
    (h : ∀ i, B.points i = testHom φ ≫ A.points (ModuleOperation.labelMap o i))
    (n : GlobalNode B.operation) :
    GlobalChain.liftDomain o φ h n ≫ domainι A.points (n.lift o) =
      domainι B.points n ≫ X ◁ testHom φ := by
  rw [GlobalChain.liftDomain, GlobalNode.domainHom_ι]

variable {ρ : ModuleOperation.{w}} {P Q E : GlobalChain.{u, w} X G}
  {x : Fin ρ.tgt.size → (testScheme P.algebra ⟶ X)} {oP : ρ ⟶ P.operation}
  (hx : ∀ i, P.points i = x (ModuleOperation.labelMap oP i))

/-- The part of the curve off all labels of the whole lies in that of the outer part. -/
def wholeHom : (wholeNode ρ).domain x ⟶ (wholeNode P.operation).domain P.points :=
  GlobalNode.domainHom P.points (wholeNode P.operation) (wholeNode ρ) (𝟙 _) fun p hp => by
    obtain ⟨i, -, rfl⟩ := (GlobalNode.mem_puncturedPoints _).1 hp
    exact (GlobalNode.mem_puncturedPoints _).2
      ⟨ModuleOperation.labelMap oP i, Set.mem_univ _, by rw [hx]; simp [testHom]⟩

/-- It lies over the product of the curve with the test scheme. -/
@[reassoc]
theorem wholeHom_domainι :
    wholeHom hx ≫ domainι P.points (wholeNode P.operation) = domainι x (wholeNode ρ) := by
  rw [wholeHom, GlobalNode.domainHom_ι, whiskerLeft_testHom_id, Category.comp_id]

/-- The bundle of the outer part off all labels, as one off all labels of the whole. -/
def topBundle : SchemeTorsor G ((wholeNode ρ).domain x) :=
  (P.torsor (wholeNode P.operation)).pullback (wholeHom hx)

/-- It maps to the bundle at every node of the outer part. -/
def topOuter (p : GlobalNode P.operation) :
    MapOver (wholeHom hx ≫ GlobalNode.restrictDomain P.points (le_wholeNode p)) (topBundle hx)
      (P.torsor p) :=
  (MapOver.ofPullback _ _).compOver (P.restrict (le_wholeNode p)) rfl

/-- This map lies over the product. -/
theorem topOuter_base (p : GlobalNode P.operation) :
    (wholeHom hx ≫ GlobalNode.restrictDomain P.points (le_wholeNode p)) ≫ domainι P.points p =
      domainι x (wholeNode ρ) := by
  rw [Category.assoc, restrictDomain_domainι, wholeHom_domainι]

/-- These maps commute with restriction. -/
@[reassoc]
theorem topOuter_restrict {p p' : GlobalNode P.operation} (h : p ≤ p') :
    (topOuter hx p').hom ≫ (P.restrict h).hom = (topOuter hx p).hom := by
  show (_ ≫ _) ≫ _ = _ ≫ _
  rw [Category.assoc, P.restrict_trans]

variable {pE : P ⟶ E} {qE : Q ⟶ E} [IsIso (GlobalChain.Hom.map pE)]

/-- The map of algebras from the outer part to the inner one through their common part. -/
abbrev innerAlgebraMap (pE : P ⟶ E) (qE : Q ⟶ E) [IsIso (GlobalChain.Hom.map qE)] :
    P.algebra ⟶ Q.algebra :=
  GlobalChain.Hom.map pE ≫ inv (GlobalChain.Hom.map qE)

/-- The part of the curve of a node of the inner part, in the product over the outer algebra. -/
abbrev innerι (pE : P ⟶ E) (qE : Q ⟶ E) [IsIso (GlobalChain.Hom.map qE)]
    (d : GlobalNode Q.operation) : d.domain Q.points ⟶ X ⊗ testScheme P.algebra :=
  domainι Q.points d ≫ X ◁ testHom (innerAlgebraMap pE qE)

variable (pE qE) in
/-- The bundles of the two parts agree over their common part. -/
def middleMap (e : GlobalNode E.operation) :
    letI := isIso_liftDomain (GlobalChain.Hom.operation pE) (GlobalChain.Hom.map pE)
      (GlobalChain.Hom.points_eq pE) e
    MapOver (inv (GlobalChain.liftDomain (GlobalChain.Hom.operation pE) (GlobalChain.Hom.map pE)
        (GlobalChain.Hom.points_eq pE) e) ≫ GlobalChain.liftDomain (GlobalChain.Hom.operation qE)
        (GlobalChain.Hom.map qE) (GlobalChain.Hom.points_eq qE) e)
      (P.torsor (e.lift (GlobalChain.Hom.operation pE)))
      (Q.torsor (e.lift (GlobalChain.Hom.operation qE))) :=
  letI := isIso_liftDomain (GlobalChain.Hom.operation pE) (GlobalChain.Hom.map pE)
    (GlobalChain.Hom.points_eq pE) e
  (inverseMap (GlobalChain.Hom.torsor pE e)).comp (GlobalChain.Hom.torsor qE e)

/-- It is the map of the common part read in both. -/
@[reassoc]
theorem torsor_middleMap (e : GlobalNode E.operation) :
    (GlobalChain.Hom.torsor pE e).hom ≫ (middleMap pE qE e).hom =
      (GlobalChain.Hom.torsor qE e).hom := by
  have := isIso_liftDomain (GlobalChain.Hom.operation pE) (GlobalChain.Hom.map pE)
    (GlobalChain.Hom.points_eq pE) e
  exact comp_inverseMap_assoc (GlobalChain.Hom.torsor pE e) _

omit [IsSmoothProjectiveCurve X.hom] in
/-- A composite of three maps over one scheme lies over it. -/
theorem comp_over {A₁ A₂ A₃ A₄ Y : Over (Spec (CommRingCat.of k))} {a : A₁ ⟶ A₂} {b : A₂ ⟶ A₃}
    {c : A₃ ⟶ A₄} {i₁ : A₂ ⟶ Y} {i₂ : A₃ ⟶ Y} {i₃ : A₄ ⟶ Y} {t : A₁ ⟶ Y} (h₁ : a ≫ i₁ = t)
    (h₂ : b ≫ i₂ = i₁) (h₃ : c ≫ i₃ = i₂) : ((a ≫ b) ≫ c) ≫ i₃ = t := by
  rw [Category.assoc, h₃, Category.assoc, h₂, h₁]

omit [IsSmoothProjectiveCurve X.hom] in
/-- Agreement of two maps out of a common scheme, read after an inverse. -/
theorem inv_comp_eq_of_eq {A B C : Over (Spec (CommRingCat.of k))} (a : A ⟶ B) [IsIso a]
    {b : A ⟶ C} {c : B ⟶ C} (h : a ≫ c = b) : inv a ≫ b = c := by
  rw [← h, IsIso.inv_hom_id_assoc]

/-- It lies over the product. -/
theorem middleMap_base [IsIso (GlobalChain.Hom.map qE)] (e : GlobalNode E.operation) :
    letI := isIso_liftDomain (GlobalChain.Hom.operation pE) (GlobalChain.Hom.map pE)
      (GlobalChain.Hom.points_eq pE) e
    (inv (GlobalChain.liftDomain (GlobalChain.Hom.operation pE) (GlobalChain.Hom.map pE)
        (GlobalChain.Hom.points_eq pE) e) ≫ GlobalChain.liftDomain (GlobalChain.Hom.operation qE)
        (GlobalChain.Hom.map qE) (GlobalChain.Hom.points_eq qE) e) ≫
      innerι pE qE (e.lift (GlobalChain.Hom.operation qE)) =
      domainι P.points (e.lift (GlobalChain.Hom.operation pE)) := by
  have := isIso_liftDomain (GlobalChain.Hom.operation pE) (GlobalChain.Hom.map pE)
    (GlobalChain.Hom.points_eq pE) e
  rw [Category.assoc]
  refine inv_comp_eq_of_eq _ ?_
  rw [liftDomain_domainι, innerι, ← Category.assoc, liftDomain_domainι, Category.assoc,
    whiskerLeft_testHom_comp, innerAlgebraMap, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

omit [IsIso (GlobalChain.Hom.map pE)] in
/-- In the other direction too. -/
theorem middleMap_base' [IsIso (GlobalChain.Hom.map qE)] (e : GlobalNode E.operation) :
    letI := isIso_liftDomain (GlobalChain.Hom.operation qE) (GlobalChain.Hom.map qE)
      (GlobalChain.Hom.points_eq qE) e
    (inv (GlobalChain.liftDomain (GlobalChain.Hom.operation qE) (GlobalChain.Hom.map qE)
        (GlobalChain.Hom.points_eq qE) e) ≫ GlobalChain.liftDomain (GlobalChain.Hom.operation pE)
        (GlobalChain.Hom.map pE) (GlobalChain.Hom.points_eq pE) e) ≫
      domainι P.points (e.lift (GlobalChain.Hom.operation pE)) =
      innerι pE qE (e.lift (GlobalChain.Hom.operation qE)) := by
  have := isIso_liftDomain (GlobalChain.Hom.operation qE) (GlobalChain.Hom.map qE)
    (GlobalChain.Hom.points_eq qE) e
  rw [Category.assoc]
  refine inv_comp_eq_of_eq _ ?_
  rw [liftDomain_domainι, innerι, ← Category.assoc, liftDomain_domainι, Category.assoc,
    whiskerLeft_testHom_comp, innerAlgebraMap, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The two directions are inverse. -/
@[reassoc]
theorem middleMap_middleMap [IsIso (GlobalChain.Hom.map qE)] (e : GlobalNode E.operation) :
    (middleMap pE qE e).hom ≫ (middleMap qE pE e).hom = 𝟙 _ := by
  have := isIso_torsor_hom pE e
  rw [← cancel_epi (GlobalChain.Hom.torsor pE e).hom, torsor_middleMap_assoc, torsor_middleMap,
    Category.comp_id]

/-- These maps commute with restriction. -/
@[reassoc]
theorem middleMap_natural {e e' : GlobalNode E.operation} (h : e ≤ e') :
    (middleMap pE qE e').hom ≫ (Q.restrict (GlobalNode.lift_monotone _ h)).hom =
      (P.restrict (GlobalNode.lift_monotone _ h)).hom ≫ (middleMap pE qE e).hom := by
  have := isIso_torsor_hom pE e'
  rw [← cancel_epi (GlobalChain.Hom.torsor pE e').hom, torsor_middleMap_assoc,
    ← GlobalChain.Hom.naturality qE h, ← reassoc_of% (GlobalChain.Hom.naturality pE h),
    torsor_middleMap]

variable (pE)
  (hq : ((wholeNode E.operation).lift (GlobalChain.Hom.operation qE)).punctured = Set.univ)

/-- The bundle off all labels maps to the bundle at every node of the inner part. -/
def topInner (d : GlobalNode Q.operation) :=
  ((topOuter hx ((wholeNode E.operation).lift (GlobalChain.Hom.operation pE))).comp
    (middleMap pE qE (wholeNode E.operation))).comp (Q.restrict (le_of_punctured_eq_univ d hq))

/-- Its map of bundles. -/
theorem topInner_hom (d : GlobalNode Q.operation) :
    (topInner hx pE hq d).hom =
      ((topOuter hx ((wholeNode E.operation).lift (GlobalChain.Hom.operation pE))).hom ≫
        (middleMap pE qE (wholeNode E.operation)).hom) ≫
          (Q.restrict (le_of_punctured_eq_univ d hq)).hom :=
  rfl

/-- It lies over the product. -/
theorem topInner_base [IsIso (GlobalChain.Hom.map qE)] (d : GlobalNode Q.operation) :
    letI := isIso_liftDomain (GlobalChain.Hom.operation pE) (GlobalChain.Hom.map pE)
      (GlobalChain.Hom.points_eq pE) (wholeNode E.operation)
    (((wholeHom hx ≫ GlobalNode.restrictDomain P.points (le_wholeNode
        ((wholeNode E.operation).lift (GlobalChain.Hom.operation pE)))) ≫
      inv (GlobalChain.liftDomain (GlobalChain.Hom.operation pE) (GlobalChain.Hom.map pE)
        (GlobalChain.Hom.points_eq pE) (wholeNode E.operation)) ≫
      GlobalChain.liftDomain (GlobalChain.Hom.operation qE) (GlobalChain.Hom.map qE)
        (GlobalChain.Hom.points_eq qE) (wholeNode E.operation)) ≫
      GlobalNode.restrictDomain Q.points (le_of_punctured_eq_univ d hq)) ≫ innerι pE qE d =
      domainι x (wholeNode ρ) :=
  comp_over (topOuter_base hx _) (middleMap_base (pE := pE) (qE := qE) (wholeNode E.operation))
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (restrictDomain_domainι Q.points _)))

/-- These maps commute with restriction. -/
@[reassoc]
theorem topInner_restrict {d d' : GlobalNode Q.operation} (h : d ≤ d') :
    (topInner hx pE hq d').hom ≫ (Q.restrict h).hom = (topInner hx pE hq d).hom := by
  rw [topInner_hom, topInner_hom, Category.assoc, Q.restrict_trans]

end LanglandsTheory.Segal

end
