import Canon.Lemmas.InfinityCat.NerveLiftComponents
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.FibreSections
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.FieldsAssembly

/-!
# Deformations of bundles with connection as components of relative fibres

Let `f` send bundles with connection to the stack of local systems, a weak equivalence on the
fibres over ordinary algebras, let `φ : R₁ ⟶ R₀` be a map of algebras and `A₀` a bundle with
connection over `R₀`.  The components of the relative fibre of the stack over `φ` at the point of
`A₀` are the deformations of `A₀` along `φ`, the bundles with connection over `R₁` with a morphism
to `A₀` over `φ`, up to isomorphisms over the identity of `R₁` commuting with these morphisms.

## Main results

* `LanglandsStatement.leftFibrations_propertyAlgebras`: bundles with connection are cofibred in
  groupoids over algebras.
* `LanglandsStatement.isWeakEquivalence_fibrePushforward_of_familyAt`: the fibrewise hypothesis.
* `LanglandsStatement.exists_deformationPoint_eq`, `LanglandsStatement.deformationPoint_eq_iff`:
  the classification.
* `LanglandsStatement.map_deformationPoint`: naturality along a strict square, such as restriction
  to an open.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry InfinityCat
open InfinityCat.mapOver ClassicalLanglands

namespace ClassicalLanglands.LocalSystemPoint

variable {k : CommRingCat.{u}} {X G : Over (Spec k)} [GrpObj G] [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]

/-- A morphism of local systems over an identity is an isomorphism. -/
theorem isIso_of_isHomLift_id {A C : LocalSystemPoint X G} {R : CommAlgCat.{u} k} (m : A ⟶ C)
    (hm : (toAlgebra X G).IsHomLift (𝟙 R) m) : IsIso m := by
  have hA := IsHomLift.domain_eq (toAlgebra X G) (𝟙 R) m
  have hC := IsHomLift.codomain_eq (toAlgebra X G) (𝟙 R) m
  have hmap : (toAlgebra X G).map m = eqToHom (hA.trans hC.symm) := by
    simpa using IsHomLift.fac' (toAlgebra X G) (𝟙 R) m
  obtain ⟨χ, ⟨hχ, hmχ⟩, -⟩ := existsUnique_factor m (𝟙 A) (eqToHom (hC.trans hA.symm))
    (by simp [hmap])
  refine ⟨χ, hmχ, (existsUnique_factor m m (𝟙 _) (Category.comp_id _)).unique
    ⟨?_, by rw [reassoc_of% hmχ]⟩ ⟨(toAlgebra X G).map_id C, Category.comp_id m⟩⟩
  simp [hχ, hmap]

end ClassicalLanglands.LocalSystemPoint

namespace LanglandsStatement

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {P : ObjectProperty (LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))}

/-- **Bundles with connection are cofibred in groupoids over algebras.** -/
theorem leftFibrations_propertyAlgebras (hP : ∀ A, P A) :
    SSet.leftFibrations (nerveMap (propertyAlgebras P)) := by
  refine leftFibrations_nerveMap_of_existsUnique _ (fun a S g => ?_) fun {a b} φ c g w h => ?_
  · let g' : a.obj.toBunPoint.algebra ⟶ S := g
    obtain ⟨C, m, hm⟩ := a.obj.exists_lift g'
    exact ⟨⟨C, hP C⟩, ObjectProperty.homMk m, IsHomLift.of_fac' _ _ _ rfl
      (IsHomLift.codomain_eq (LocalSystemPoint.toAlgebra X _) g' m)
      (IsHomLift.fac' (LocalSystemPoint.toAlgebra X _) g' m :)⟩
  · obtain ⟨χ, ⟨hχ, hc⟩, huniq⟩ := LocalSystemPoint.existsUnique_factor φ.hom g.hom w h
    exact ⟨ObjectProperty.homMk χ, ⟨hχ, ObjectProperty.hom_ext _ hc⟩, fun χ' h' =>
      ObjectProperty.hom_ext _ (huniq χ'.hom ⟨h'.1, congrArg (·.hom) h'.2⟩)⟩

variable {BG : Prestack k}
  (f : Over.mk (nerveMap (propertyAlgebras P) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj)

/-- **A map classifying the bundles over each algebra is a weak equivalence on fibres.** -/
theorem isWeakEquivalence_fibrePushforward_of_familyAt
    (hfR : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence (familyAt (propertyAlgebras P) R
      Functor.Fiber.fiberInclusion Functor.Fiber.fiberInclusion_comp_eq_const f))
    (c : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌) :
    HigherCat.IsWeakEquivalence (fibrePushforward (P := Over.mk (nerveMap (propertyAlgebras P)))
      f.left (Over.w f) (rfl : (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) c = _)) := by
  obtain ⟨R, rfl⟩ := nerveEquiv.symm.surjective c
  refine HigherCat.IsWeakEquivalence.of_comp_left
    (HigherCat.isWeakEquivalence_of_isIso (nerveFiberToPullback (propertyAlgebras P) R)) ?_
  have h₁ : nerveFiberToPullback (propertyAlgebras P) R ≫ pullback.fst _ _ =
      nerveMap Functor.Fiber.fiberInclusion := pullback.lift_fst _ _ _
  refine (congrArg HigherCat.IsWeakEquivalence
    (show _ = familyAt (propertyAlgebras P) R Functor.Fiber.fiberInclusion
      Functor.Fiber.fiberInclusion_comp_eq_const f from ?_)).mpr (hfR R)
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc]
  erw [pullback.lift_fst, ← Category.assoc, h₁, pullback.lift_fst]
  rfl

variable (hP : ∀ A, P A) {R₁ R₀ : CommAlgCat.{u} k} {φ : R₁ ⟶ R₀} {A₀ : P.FullSubcategory}
  (hA₀ : A₀.obj.toBunPoint.algebra = R₀)
  {b : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌}
  (hb : (arrowMap φ ≫ animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (SSet.stdSimplex.obj₀Equiv.symm 1) = b)
  {x : Δ[0] ⟶ pullback (localSystems X BG).obj.hom (SSet.const (X := Δ[0]) b)}
  (hx : x ≫ pullback.fst _ _ = SSet.const (nerveEquiv.symm A₀) ≫ f.left)

/-- A deformation of `A₀` along `φ`, as a point of the relative fibre of the stack of local
systems. -/
def deformationPoint {A₁ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (h : A₁ ⟶ A₀.obj) (hh : (LocalSystemPoint.toAlgebra X _).IsHomLift φ h) :
    (relFibre hb (localSystems X BG).obj x) _⦋0⦌ :=
  imagePoint (r := propertyAlgebras P) (w := animatedAlgebras.ofAlgebraFunctor k) f.left (Over.w f)
    hb hx (y₁ := ⟨A₁, hP A₁⟩) (ObjectProperty.homMk h) (IsHomLift.of_fac' _ _ _
      (IsHomLift.domain_eq (LocalSystemPoint.toAlgebra X _) φ h)
      (IsHomLift.codomain_eq (LocalSystemPoint.toAlgebra X _) φ h)
      (IsHomLift.fac' (LocalSystemPoint.toAlgebra X _) φ h :))

variable (hfR : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence (familyAt (propertyAlgebras P) R
  Functor.Fiber.fiberInclusion Functor.Fiber.fiberInclusion_comp_eq_const f))

include hA₀ hfR in
/-- **Every component is that of a deformation.** -/
theorem exists_deformationPoint_eq (z : (relFibre hb (localSystems X BG).obj x) _⦋0⦌) :
    ∃ (A₁ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (h : A₁ ⟶ A₀.obj)
      (hh : (LocalSystemPoint.toAlgebra X _).IsHomLift φ h),
      SSet.π₀.mk (deformationPoint f hP hb hx h hh) = SSet.π₀.mk z := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨y, h, hh, e⟩ := exists_imagePoint_eq (r := propertyAlgebras P) hA₀ f.left (Over.w f) hb hx
    (leftFibrations_propertyAlgebras hP) (localSystems X BG).property
    (isWeakEquivalence_fibrePushforward_of_familyAt f hfR) z
  exact ⟨y.obj, h.hom, IsHomLift.of_fac' _ _ _ (IsHomLift.domain_eq (propertyAlgebras P) φ h)
    (IsHomLift.codomain_eq (propertyAlgebras P) φ h)
    (IsHomLift.fac' (propertyAlgebras P) φ h :), e⟩

include hA₀ hfR in
/-- **Two deformations give one component exactly when they are isomorphic**, by an isomorphism
over the identity of `R₁` commuting with the morphisms to `A₀`. -/
theorem deformationPoint_eq_iff
    {A₁ A₁' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} {h : A₁ ⟶ A₀.obj}
    {h' : A₁' ⟶ A₀.obj} (hh : (LocalSystemPoint.toAlgebra X _).IsHomLift φ h)
    (hh' : (LocalSystemPoint.toAlgebra X _).IsHomLift φ h') :
    SSet.π₀.mk (deformationPoint f hP hb hx h hh) =
        SSet.π₀.mk (deformationPoint f hP hb hx h' hh') ↔
      ∃ e : A₁ ≅ A₁', (LocalSystemPoint.toAlgebra X _).IsHomLift (𝟙 R₁) e.hom ∧
        e.hom ≫ h' = h := by
  have := animatedAlgebras.quasicategory k
  refine (imagePoint_eq_iff (r := propertyAlgebras P) hA₀ f.left (Over.w f) hb hx
    (leftFibrations_propertyAlgebras hP) (localSystems X BG).property
    (isWeakEquivalence_fibrePushforward_of_familyAt f hfR) _ _).trans ⟨?_, ?_⟩
  · rintro ⟨g, hg, e⟩
    have hg' : (LocalSystemPoint.toAlgebra X _).IsHomLift (𝟙 R₁) g.hom :=
      IsHomLift.of_fac' _ _ _ (IsHomLift.domain_eq (propertyAlgebras P) (𝟙 R₁) g)
        (IsHomLift.codomain_eq (propertyAlgebras P) (𝟙 R₁) g)
        (IsHomLift.fac' (propertyAlgebras P) (𝟙 R₁) g :)
    have := LocalSystemPoint.isIso_of_isHomLift_id g.hom hg'
    exact ⟨asIso g.hom, hg', congrArg (·.hom) e⟩
  · rintro ⟨e, he, hc⟩
    exact ⟨ObjectProperty.homMk e.hom, IsHomLift.of_fac' _ _ _
      (IsHomLift.domain_eq (LocalSystemPoint.toAlgebra X _) (𝟙 R₁) e.hom)
      (IsHomLift.codomain_eq (LocalSystemPoint.toAlgebra X _) (𝟙 R₁) e.hom)
      (IsHomLift.fac' (LocalSystemPoint.toAlgebra X _) (𝟙 R₁) e.hom :),
      ObjectProperty.hom_ext _ hc⟩

/-- **Deformations go to deformations along a strict square**, such as restriction to an open. -/
theorem map_deformationPoint {U : Over (Spec (CommRingCat.of k))} [IsSeparated U.hom]
    [SmoothOfRelativeDimension 1 U.hom]
    {Q : ObjectProperty (LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k))))}
    (hQ : ∀ A, Q A)
    (g : Over.mk (nerveMap (propertyAlgebras Q) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      (localSystems U BG).obj)
    (m : (localSystems X BG).obj ⟶ (localSystems U BG).obj)
    (G : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))) ⥤
      LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k))))
    (hG : G ⋙ LocalSystemPoint.toAlgebra U _ = LocalSystemPoint.toAlgebra X _)
    (hsq : f.left ≫ m.left = nerveMap (Q.lift (P.ι ⋙ G) fun _ => hQ _) ≫ g.left)
    {A₁ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (h : A₁ ⟶ A₀.obj) (hh : (LocalSystemPoint.toAlgebra X _).IsHomLift φ h) :
    ∃ (hx' : (x ≫ SSet.overFibreMap m b) ≫ pullback.fst _ _ =
        SSet.const (nerveEquiv.symm (⟨G.obj A₀.obj, hQ _⟩ : Q.FullSubcategory)) ≫ g.left)
      (hh' : (LocalSystemPoint.toAlgebra U _).IsHomLift φ (G.map h)),
      (relFibre.map hb x m).app _ (deformationPoint f hP hb hx h hh) =
        deformationPoint g hQ hb hx' (G.map h) hh' := by
  let L := Q.lift (P.ι ⋙ G) fun A => hQ _
  have hh' : (LocalSystemPoint.toAlgebra U _).IsHomLift φ (G.map h) := by
    have : (LocalSystemPoint.toAlgebra X _).IsHomLift φ h := hh
    refine IsHomLift.of_fac' _ _ _ ((Functor.congr_obj hG A₁).trans
      (IsHomLift.domain_eq (LocalSystemPoint.toAlgebra X _) φ h))
      ((Functor.congr_obj hG A₀.obj).trans
        (IsHomLift.codomain_eq (LocalSystemPoint.toAlgebra X _) φ h)) ?_
    refine (Functor.congr_hom hG h).trans ?_
    rw [IsHomLift.fac' (LocalSystemPoint.toAlgebra X _) φ h]
    simp
  have e₀ : SSet.const (nerveEquiv.symm A₀) ≫ nerveMap L =
      (SSet.const (nerveEquiv.symm (⟨G.obj A₀.obj, hQ _⟩ : Q.FullSubcategory)) :
        (Δ[0] : SSet.{u + 1}) ⟶ nerve Q.FullSubcategory) :=
    (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
  refine ⟨?_, hh', (map_imagePoint _ _ hb hx _ _ m).trans ?_⟩
  · rw [Category.assoc, pullback.lift_fst, reassoc_of% hx, hsq]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.left) e₀)
  · simp only [deformationPoint, imagePoint]
    congr 1
    rw [hsq]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ g.left) (arrowMap_nerveMap _ L))

end LanglandsStatement
