import Canon.Lemmas.LanglandsSpectral.LS.Nilp.FamilyRigidity
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.Proofs.ConstantClasses
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.Proofs.FiniteTypeFieldPoints
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.Proofs.InducedFamilies
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionChange
import Canon.Lemmas.LanglandsSpectral.LS.Proofs.FieldPointTransport

/-!
# Points of local systems of a subgroup over a bundle

For a map of classifying stacks induced by a map of groups, the image of the point of a bundle
with connection of the smaller group is joined to the point of each bundle with a reduction to it
by an isomorphism over the field, naturally in maps of reductions, and these are all the maps
over the field from images of points to the point of a bundle.

## Main results

* `LanglandsSpectral.exists_natural_imageClasses`: the isomorphisms of reductions.
* `LanglandsSpectral.exists_reduction_of_imageClass`: exhaustion.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands DerivedGeometry DerivedGeometry.Prestack InfinityCat
open InfinityCat.mappingFibration LanglandsStatement SSet DeRhamCrystal
open InfinityCat.LeftLocalization hiding edgeClass
open SSet.ArrowRetraction RightComodule
open SSet (hoObj edgeClass)
open InfinityCat (imageClass)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] quasicategory_points

section

variable {k : Type u} [CommRing k] {Y : Prestack k} {C : Type (u + 1)} [Category.{u} C]
  {φ φ' : (nerve C : SSet.{u + 1}) ⟶ Y.points} {K : nerve C ⊗ Δ[1] ⟶ Y.points}
  (h₀ : ι₀ ≫ K = φ) (h₁ : ι₁ ≫ K = φ')

/-- The component edges of a homotopy of families of points commute with the edges of arrows. -/
theorem edgeClass_component_natural {A A' : C} (m : A ⟶ A') :
    edgeClass ((nerve.edgeMk m).map φ) ≫
        edgeClass (MapEdge.component K h₀ h₁ (ComposableArrows.mk₀ A')) =
      edgeClass (MapEdge.component K h₀ h₁ (ComposableArrows.mk₀ A)) ≫
        edgeClass ((nerve.edgeMk m).map φ') := by
  let N : QCat.{u + 1} := ⟨nerve C, inferInstance⟩
  let P : QCat.{u + 1} := ⟨Y.points, quasicategory_points Y⟩
  exact InfinityCat.HoCat.component_natural (f := (ObjectProperty.homMk φ : N ⟶ P))
    (g := (ObjectProperty.homMk φ' : N ⟶ P)) K h₀ h₁ (nerve.edgeMk m)

/-- The components of a homotopy over the base lie over identities. -/
theorem proj_component {ψ : (nerve C : SSet.{u + 1}) ⟶ animatedAlgebras k}
    (hK : K ≫ Y.proj = fst _ _ ≫ ψ) (A : C) :
    Y.proj.app _ (MapEdge.component K h₀ h₁ (ComposableArrows.mk₀ A)).edge =
      (animatedAlgebras k).σ 0 (Y.proj.app _ (φ.app (op ⦋0⦌) (ComposableArrows.mk₀ A))) := by
  have hφ : φ ≫ Y.proj = ψ :=
    (congrArg (· ≫ Y.proj) h₀.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (ι₀ ≫ ·) hK).trans (ι₀_fst_assoc _ _)))
  exact app_component_eq (F := φ) (hK.trans (congrArg (fst _ _ ≫ ·) hφ.symm))
    (ComposableArrows.mk₀ A)

/-- The identification of the rings of a family, spelt out. -/
theorem familyRingIso_hom [Algebra ℚ k] {r : C ⥤ CommAlgCat.{u} k}
    {φ φ' : (nerve C : SSet.{u + 1}) ⟶ Y.points}
    (hφ : φ ≫ Y.proj = nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k)
    (hφ' : ∀ A, Y.proj.app _ (φ'.app (op ⦋0⦌) (ComposableArrows.mk₀ A)) = constantVertex (r.obj A))
    (a : ∀ A : C, hoObj (φ'.app (op ⦋0⦌) (ComposableArrows.mk₀ A)) ≅
      hoObj (φ.app (op ⦋0⦌) (ComposableArrows.mk₀ A))) (A : C) :
    (familyRingIso hφ hφ' a A).hom = (constantIso (hφ' A)).hom ≫
      classRingMap (animatedAlgebras.piZero k) Y.proj (a A).hom ≫
        eqToHom (pointRing_discreteFamily hφ A) :=
  rfl

end

section

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {BG : Prestack k}

/-- The point of a bundle over a field in a family. -/
abbrev fieldPoint (e : (nerve (fieldBundles X H).FullSubcategory : SSet.{u + 1}) ⟶
      pullback (localSystems X BG).proj
        (nerveMap ((fieldAlgebras k).ι ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
          animatedAlgebras.ofSimplicialAlgebraFunctor k))
    (A : (fieldBundles X H).FullSubcategory) : (localSystems X BG).points _⦋0⦌ :=
  (e ≫ pullback.fst _ _).app (op ⦋0⦌) (ComposableArrows.mk₀ A)

omit [CharZero k] in
/-- A family of points over discrete fields lies over them. -/
theorem proj_family (g : Over.mk (nerveMap (propertyAlgebras (fieldBundles X H)) ≫
      animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj) :
    g.left ≫ (localSystems X BG).proj =
      nerveMap (propertyAlgebras (fieldBundles X H)) ≫ animatedAlgebras.ofAlgebraFunctor k :=
  Over.w g

variable {e : (nerve (fieldBundles X H).FullSubcategory : SSet.{u + 1}) ⟶
      pullback (localSystems X BG).proj
        (nerveMap ((fieldAlgebras k).ι ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
          animatedAlgebras.ofSimplicialAlgebraFunctor k)}
  (he : e ≫ pullback.snd _ _ = nerveMap (toField X H))
include he

omit [CharZero k] in
/-- It lies over the field. -/
theorem proj_fieldPoint (A : (fieldBundles X H).FullSubcategory) :
    (localSystems X BG).proj.app _ (fieldPoint e A) = constantVertex A.1.toBunPoint.algebra :=
  proj_familyVertex (toField X H) he A

omit [CharZero k] in
/-- The edge of a map lies over the map of fields. -/
theorem proj_fieldEdge {A A' : (fieldBundles X H).FullSubcategory} (m : A ⟶ A') :
    (localSystems X BG).proj.app _ ((nerve.edgeMk m).map (e ≫ pullback.fst _ _)).edge =
      (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((Functor.const SimplexCategoryᵒᵖ).map m.hom.toBunHom.map)) := by
  refine (congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ m))
    ((Category.assoc _ _ _).trans ((congrArg (e ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) he))))).trans
    (congrArg ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋1⦌)) ?_)
  exact (congrArg _ (CategoryTheory.nerveMap_app_mk₁ (toField X H) m)).trans
    (CategoryTheory.nerveMap_app_mk₁ _ _)

/-- **The points of bundles over fields are naturally isomorphic to those of the family over
discrete algebras**, and this identifies the fields naturally. -/
theorem exists_natural_fieldIso
    {g : Over.mk (nerveMap (propertyAlgebras (fieldBundles X H)) ≫
      animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj}
    (hnat : AreNaturallyEquivalent g.left (e ≫ pullback.fst _ _)) :
    ∃ a : ∀ A, hoObj (fieldPoint e A) ≅ hoObj (g.left.app (op ⦋0⦌) (ComposableArrows.mk₀ A)),
      (∀ ⦃A A'⦄ (m : A ⟶ A'),
        edgeClass ((nerve.edgeMk m).map (e ≫ pullback.fst _ _)) ≫ (a A').hom =
          (a A).hom ≫ edgeClass ((nerve.edgeMk m).map g.left)) ∧
      IsNaturalFieldIso fun A => familyRingIso (r := propertyAlgebras (fieldBundles X H))
        (proj_family g) (proj_fieldPoint he) a A := by
  obtain ⟨a, ha⟩ := exists_natural_iso_of_areNaturallyEquivalent hnat
  exact ⟨a, fun A A' m => ha A A' m, fun A A' m => familyRingIso_natural
    (r := propertyAlgebras (fieldBundles X H)) (proj_family g) (proj_fieldPoint he)
    (fun {A A'} m => proj_fieldEdge he m) a ha m⟩

end

section Reductions

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H] [Algebra.FiniteType k H']
  {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] [Algebra.Smooth k H] {μ : H →ₗ[k] k}
  (hμ : IsNormalizedIntegral μ) {BG Z : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {η' : classifyingPoints k H' ⟶ Z.obj} {f : Z ⟶ BG}

omit [IsAlgClosed k] [Algebra.FiniteType k H] [Algebra.FiniteType k H'] [Algebra.Smooth k H] in
/-- Natural identifications of fields agree on the two bundles of a reduction. -/
theorem fieldIso_reduction_hom_eq {u : ∀ A : (fieldBundles X H).FullSubcategory,
      A.1.toBunPoint.algebra ≅ discreteRing A.1.toBunPoint.algebra} (hu : IsNaturalFieldIso u)
    {u' : ∀ A : (fieldBundles X H').FullSubcategory,
      A.1.toBunPoint.algebra ≅ discreteRing A.1.toBunPoint.algebra} (hu' : IsNaturalFieldIso u')
    (a : (fieldReductions π X).FullSubcategory) :
    (u' ((reductionSmall π X).obj a)).hom = (u ((reductionBundle π X).obj a)).hom :=
  fieldIso_hom_eq hu hu' ((reductionBundle π X).obj a) a.1.torsor a.1.connection

include hμ in
/-- **The points of reductions map to the points of their bundles** over the fields, by
isomorphisms natural in maps of reductions. -/
theorem exists_natural_imageClasses (hη : IsClassifyingStack k H η)
    (hf : IsInducedClassifyingMap π η' η f)
    {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
    {ψ' : (ClassicalPrestack.torsors k H').animatedPoints ⟶ Z.obj}
    (hψ : AreNaturallyEquivalentOver BG.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (hψ' : AreNaturallyEquivalentOver Z.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H') ≫ ψ').left η'.left)
    {ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
    {hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
    (hρc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
      pullback.fst (schemeDeRham X).obj.hom (𝟙 _))
    {g : Over.mk (nerveMap (propertyAlgebras (fieldBundles X H)) ≫
      animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj}
    (hg : IsClassifyingFamily (propertyAlgebras (fieldBundles X H)) (ReductionPoint.forget X)
      ψ ρ hρ (classicalPointsMap X) (propertyTorsors (fieldBundles X H)) g)
    {g' : Over.mk (nerveMap (propertyAlgebras (fieldBundles X H')) ≫
      animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X Z).obj}
    (hg' : IsClassifyingFamily (propertyAlgebras (fieldBundles X H')) (ReductionPoint.forget X)
      ψ' ρ hρ (classicalPointsMap X) (propertyTorsors (fieldBundles X H')) g')
    {e : (nerve (fieldBundles X H).FullSubcategory : SSet.{u + 1}) ⟶
      pullback (localSystems X BG).proj
        (nerveMap ((fieldAlgebras k).ι ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
          animatedAlgebras.ofSimplicialAlgebraFunctor k)}
    (he : e ≫ pullback.snd _ _ = nerveMap (toField X H))
    (hnat : AreNaturallyEquivalent g.left (e ≫ pullback.fst _ _))
    {e' : (nerve (fieldBundles X H').FullSubcategory : SSet.{u + 1}) ⟶
      pullback (localSystems X Z).proj
        (nerveMap ((fieldAlgebras k).ι ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
          animatedAlgebras.ofSimplicialAlgebraFunctor k)}
    (he' : e' ≫ pullback.snd _ _ = nerveMap (toField X H'))
    (hnat' : AreNaturallyEquivalent g'.left (e' ≫ pullback.fst _ _)) :
    ∃ n : ∀ a : (fieldReductions π X).FullSubcategory,
        hoObj ((Hom.points (localSystemsMap X f)).app _
            (fieldPoint e' ((reductionSmall π X).obj a))) ≅
          hoObj (fieldPoint e ((reductionBundle π X).obj a)),
      (∀ a, PreservesConstants
        (proj_points (proj_fieldPoint he' ((reductionSmall π X).obj a)) (localSystemsMap X f))
        (proj_fieldPoint he ((reductionBundle π X).obj a)) (n a).hom) ∧
      ∀ ⦃a a' : (fieldReductions π X).FullSubcategory⦄ (m : a ⟶ a'),
        imageClass (Hom.points (localSystemsMap X f))
            (edgeClass ((nerve.edgeMk ((reductionSmall π X).map m)).map
              (e' ≫ pullback.fst _ _))) ≫ (n a').hom =
          (n a).hom ≫ edgeClass ((nerve.edgeMk ((reductionBundle π X).map m)).map
            (e ≫ pullback.fst _ _)) := by
  let F := Hom.points (localSystemsMap X f)
  obtain ⟨α, hα, hu⟩ := exists_natural_fieldIso he hnat
  obtain ⟨α', hα', hu'⟩ := exists_natural_fieldIso he' hnat'
  obtain ⟨K, h₀, h₁, hK⟩ := exists_homotopy_fieldReductions hμ hη hf hψ hψ' hρc hg hg'
  let x' := fun a : (fieldReductions π X).FullSubcategory =>
    g'.left.app (op ⦋0⦌) (ComposableArrows.mk₀ ((reductionSmall π X).obj a))
  let x := fun a : (fieldReductions π X).FullSubcategory =>
    g.left.app (op ⦋0⦌) (ComposableArrows.mk₀ ((reductionBundle π X).obj a))
  let c := fun a : (fieldReductions π X).FullSubcategory =>
    MapEdge.component K h₀ h₁ (ComposableArrows.mk₀ a)
  have hx' : ∀ a, (nerveMap (reductionSmall π X) ≫ g'.left ≫ F).app (op ⦋0⦌)
      (ComposableArrows.mk₀ a) = F.app _ (x' a) := fun a =>
    congrArg (fun v => F.app _ (g'.left.app (op ⦋0⦌) v)) (ComposableArrows.ext₀ rfl)
  have hx : ∀ a, (nerveMap (reductionBundle π X) ≫ g.left).app (op ⦋0⦌)
      (ComposableArrows.mk₀ a) = x a := fun a =>
    congrArg (g.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  let d : ∀ a, Edge (F.app _ (x' a)) (x a) := fun a => (c a).ofEq (hx' a) (hx a)
  have hd : ∀ a, (localSystems X BG).proj.app _ (d a).edge =
      (animatedAlgebras k).σ 0 ((localSystems X BG).proj.app _ (F.app _ (x' a))) := fun a =>
    (proj_component h₀ h₁ hK a).trans (congrArg _ (congrArg _ (hx' a)))
  have hxd : ∀ a, (localSystems X BG).proj.app _ (x a) =
      (localSystems X BG).proj.app _ (F.app _ (x' a)) := fun a => by
    refine (congrArg ((localSystems X BG).proj.app (op ⦋0⦌)) (d a).tgt_eq.symm).trans
      ((δ_naturality_apply (localSystems X BG).proj (0 : Fin 2) (d a).edge :).trans ?_)
    exact (congrArg ((animatedAlgebras k).δ 0) (hd a)).trans
      (δ_comp_σ_self_apply (i := (0 : Fin 1)) _)
  have hiso : ∀ a, IsIso (edgeClass (d a)) := fun a => by
    have := animatedAlgebras.quasicategory k
    have hi := imageClass_of_edge_over (hxd a).symm (d a) (hd a)
    have : IsIso (imageClass (localSystems X BG).proj (edgeClass (d a))) := by
      rw [hi]
      infer_instance
    exact isIso_of_isIso_imageClass (localSystems X BG).property _
  let n := fun a : (fieldReductions π X).FullSubcategory =>
    ((hoFunctor.map F).toFunctor.mapIso (α' ((reductionSmall π X).obj a))) ≪≫
      (@asIso _ _ _ _ _ (hiso a)) ≪≫ (α ((reductionBundle π X).obj a)).symm
  have hn : ∀ a, (n a).hom = imageClass F (α' ((reductionSmall π X).obj a)).hom ≫
      edgeClass (d a) ≫ (α ((reductionBundle π X).obj a)).inv := fun a => rfl
  refine ⟨n, fun a => ?_, fun a a' m => ?_⟩
  · rw [hn a]
    refine preservesConstants_of_ringIso (hσ := proj_fieldPoint he ((reductionBundle π X).obj a))
      (localSystemsMap X f) (proj_fieldPoint he' ((reductionSmall π X).obj a))
      (α' ((reductionSmall π X).obj a)) (d a) (hd a) (hxd a) (α ((reductionBundle π X).obj a))
      (pointRing_discreteFamily (r := propertyAlgebras (fieldBundles X H'))
        (proj_family g') ((reductionSmall π X).obj a))
      (pointRing_discreteFamily (r := propertyAlgebras (fieldBundles X H))
        (proj_family g) ((reductionBundle π X).obj a)) ?_
    have key := fieldIso_reduction_hom_eq hu hu' a
    have k' := familyRingIso_hom (r := propertyAlgebras (fieldBundles X H')) (proj_family g')
      (proj_fieldPoint he') α' ((reductionSmall π X).obj a)
    have k₀ := familyRingIso_hom (r := propertyAlgebras (fieldBundles X H)) (proj_family g)
      (proj_fieldPoint he) α ((reductionBundle π X).obj a)
    exact k'.symm.trans (key.trans k₀)
  · have hsq : imageClass F (edgeClass ((nerve.edgeMk ((reductionSmall π X).map m)).map g'.left)) ≫
        edgeClass (d a') =
        edgeClass (d a) ≫
          edgeClass ((nerve.edgeMk ((reductionBundle π X).map m)).map g.left) :=
      InfinityCat.HoCat.square_congr (edgeClass_component_natural h₀ h₁ m)
        (congrArg (fun z => F.app _ (g'.left.app (op ⦋1⦌) z))
          (CategoryTheory.nerveMap_app_mk₁ (reductionSmall π X) m))
        rfl rfl
        (congrArg (g.left.app (op ⦋1⦌)) (CategoryTheory.nerveMap_app_mk₁ (reductionBundle π X) m))
    have h' := (imageClass_comp F _ _).symm.trans ((congrArg (imageClass F)
      (hα' ((reductionSmall π X).map m))).trans (imageClass_comp F _ _))
    have h'' : (α ((reductionBundle π X).obj a)).inv ≫
        edgeClass ((nerve.edgeMk ((reductionBundle π X).map m)).map (e ≫ pullback.fst _ _)) =
        edgeClass ((nerve.edgeMk ((reductionBundle π X).map m)).map g.left) ≫
          (α ((reductionBundle π X).obj a')).inv :=
      (Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2 (hα ((reductionBundle π X).map m))).trans
        (Category.assoc _ _ _))
    rw [hn a, hn a']
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h').trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hsq).trans (Category.assoc _ _ _)))).trans ?_)
    refine (congrArg (fun z => _ ≫ _ ≫ z) h''.symm).trans ?_
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

end Reductions

section Exhaustion

variable {k H H' : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'}
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {BG Z : Prestack k} {f : Z ⟶ BG}

/-- An edge over the identity of a constant algebra preserves constants. -/
theorem preservesConstants_edgeClass {Y : Prestack k} {K : CommAlgCat.{u} k}
    {τ σ : Y.points _⦋0⦌} (hτ : Y.proj.app _ τ = constantVertex K)
    (hσ : Y.proj.app _ σ = constantVertex K) (e : Edge τ σ)
    (he : Y.proj.app _ e.edge = (animatedAlgebras k).σ 0 (constantVertex K)) :
    PreservesConstants hτ hσ (edgeClass e) :=
  (congrArg (_ ≫ ·) (classRingMap_edgeClass_of_edge_over (hσ.trans hτ.symm) e
    (he.trans (congrArg _ hτ.symm)))).trans (constantIso_hom_comp_eqToHom hτ hσ _)

omit [CharZero k] in
/-- The edge of an identity of bundles is an identity class. -/
theorem edgeClass_map_id {C : Type (u + 1)} [Category.{u} C] {Y : Prestack k}
    (φ : (nerve C : SSet.{u + 1}) ⟶ Y.points) (A : C) :
    edgeClass ((nerve.edgeMk (𝟙 A)).map φ) =
      𝟙 (hoObj (φ.app (op ⦋0⦌) (ComposableArrows.mk₀ A))) :=
  (congrArg (fun z => edgeClass (z.map φ)) (nerve.edgeMk_id A)).trans
    ((congrArg edgeClass (Edge.map_id _ φ)).trans (Truncated.HomotopyCategory.homMk_id _))

/-- **Every map over the field from the image of a point to the point of a bundle** is that of a
reduction, after an isomorphism over the field. -/
theorem exists_reduction_of_imageClass
    {e : (nerve (fieldBundles X H).FullSubcategory : SSet.{u + 1}) ⟶
      pullback (localSystems X BG).proj
        (nerveMap ((fieldAlgebras k).ι ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
          animatedAlgebras.ofSimplicialAlgebraFunctor k)}
    (he : IsEquivalenceOver (nerveMap (toField X H)) (pullback.snd _ _) e)
    {e' : (nerve (fieldBundles X H').FullSubcategory : SSet.{u + 1}) ⟶
      pullback (localSystems X Z).proj
        (nerveMap ((fieldAlgebras k).ι ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
          animatedAlgebras.ofSimplicialAlgebraFunctor k)}
    (he' : IsEquivalenceOver (nerveMap (toField X H')) (pullback.snd _ _) e')
    (n : ∀ a : (fieldReductions π X).FullSubcategory,
      hoObj ((Hom.points (localSystemsMap X f)).app _
          (fieldPoint e' ((reductionSmall π X).obj a))) ≅
        hoObj (fieldPoint e ((reductionBundle π X).obj a)))
    (hn : ∀ a, PreservesConstants
      (proj_points (proj_fieldPoint he'.1 ((reductionSmall π X).obj a)) (localSystemsMap X f))
      (proj_fieldPoint he.1 ((reductionBundle π X).obj a)) (n a).hom)
    (hnat : ∀ ⦃a a' : (fieldReductions π X).FullSubcategory⦄ (m : a ⟶ a'),
      imageClass (Hom.points (localSystemsMap X f))
          (edgeClass ((nerve.edgeMk ((reductionSmall π X).map m)).map
            (e' ≫ pullback.fst _ _))) ≫ (n a').hom =
        (n a).hom ≫ edgeClass ((nerve.edgeMk ((reductionBundle π X).map m)).map
          (e ≫ pullback.fst _ _)))
    (hex : ∀ (R : CommAlgCat.{u} k), IsField R →
      ∀ (Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ parameters R))
        (c' : Q.ConnectionAlongFst),
      ∃ (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ parameters R))
        (c : P.ConnectionAlongFst) (w : TorsorMapAlong π Q P), w.IsCompatible c' c)
    (B : (fieldBundles X H).FullSubcategory) {τ : (localSystems X Z).points _⦋0⦌}
    (hτ : (localSystems X Z).proj.app _ τ = constantVertex B.1.toBunPoint.algebra)
    (n' : hoObj ((Hom.points (localSystemsMap X f)).app _ τ) ⟶ hoObj (fieldPoint e B))
    (hn' : PreservesConstants (proj_points hτ (localSystemsMap X f))
      (proj_fieldPoint he.1 B) n') :
    ∃ (Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
        (X ⊗ parameters B.1.toBunPoint.algebra))
      (c' : Q.ConnectionAlongFst) (w : TorsorMapAlong π Q B.1.toBunPoint.torsor)
      (hw : w.IsCompatible c' B.1.connection)
      (a : hoObj τ ⟶ hoObj (fieldPoint e' (fieldBundleOver B Q c'))),
      PreservesConstants hτ (proj_fieldPoint he'.1 (fieldBundleOver B Q c')) a ∧
        imageClass (Hom.points (localSystemsMap X f)) a ≫
            (n ⟨⟨B.1, Q, c', w, hw⟩, B.2⟩).hom = n' := by
  let F := Hom.points (localSystemsMap X f)
  have := animatedAlgebras.quasicategory k
  have : leftFibrations (pullback.snd (localSystems X BG).proj
      (nerveMap ((fieldAlgebras k).ι ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
        animatedAlgebras.ofSimplicialAlgebraFunctor k)) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _)
      (localSystems X BG).property
  have := this.innerFibration
  have : SSet.Quasicategory _ := quasicategory_of_innerFibration (pullback.snd
    (localSystems X BG).proj (nerveMap ((fieldAlgebras k).ι ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
      animatedAlgebras.ofSimplicialAlgebraFunctor k))
  obtain ⟨⟨⟨R, P⟩, c⟩, hB⟩ := B
  obtain ⟨⟨⟨⟨R', Q⟩, c'⟩, hR⟩, hA, g₀, -, hg₀⟩ := exists_fieldPoint_edge he' hB hτ
  obtain rfl : R' = R := hA
  obtain ⟨P₀, c₀, w₀, hw₀⟩ := hex R' hB Q c'
  let a₁ : (fieldReductions π X).FullSubcategory := ⟨⟨⟨⟨R', P₀⟩, c₀⟩, Q, c', w₀, hw₀⟩, hB⟩
  have h₀ : PreservesConstants (proj_fieldPoint he'.1 ((reductionSmall π X).obj a₁)) hτ
      (edgeClass g₀) :=
    preservesConstants_edgeClass _ _ g₀ hg₀
  let i₀ := @asIso _ _ _ _ _ h₀.exists_edge.1
  have hi₀ : PreservesConstants hτ (proj_fieldPoint he'.1 ((reductionSmall π X).obj a₁)) i₀.inv :=
    PreservesConstants.inv (n := i₀) h₀
  have hχ : PreservesConstants (proj_fieldPoint he.1 ((reductionBundle π X).obj a₁))
      (proj_fieldPoint he.1 ⟨⟨⟨R', P⟩, c⟩, hB⟩)
      ((n a₁).inv ≫ imageClass F (edgeClass g₀) ≫ n') :=
    (hn a₁).inv.comp ((h₀.imageClass (localSystemsMap X f)).comp hn')
  let iχ := @asIso _ _ _ _ _ hχ.exists_edge.1
  obtain ⟨m, hm, hmχ⟩ := exists_hom_of_preservesConstants (toField X H) he.isEquivalence he.1
    (A := ⟨⟨⟨R', P⟩, c⟩, hB⟩) (A' := (reductionBundle π X).obj a₁) rfl
    (PreservesConstants.inv (n := iχ) hχ)
  obtain ⟨w, hw, φ, hφb, hφs⟩ := Reduction.exists_changeBundle w₀ hw₀ m.hom
    (congrArg (fun z : (toField X H).obj ⟨⟨⟨R', P⟩, c⟩, hB⟩ ⟶ _ => z.hom) hm)
  let ab : (fieldReductions π X).FullSubcategory := ⟨⟨⟨⟨R', P⟩, c⟩, Q, c', w, hw⟩, hB⟩
  have hs : (reductionSmall π X).map (ObjectProperty.homMk φ : ab ⟶ a₁) = 𝟙 _ :=
    ObjectProperty.hom_ext _ hφs
  have hb : (reductionBundle π X).map (ObjectProperty.homMk φ : ab ⟶ a₁) = m :=
    ObjectProperty.hom_ext _ hφb
  have h := hnat (ObjectProperty.homMk φ : ab ⟶ a₁)
  rw [hs, hb] at h
  have hid : imageClass F (edgeClass ((nerve.edgeMk (𝟙 ((reductionSmall π X).obj a₁))).map
      (e' ≫ pullback.fst _ _))) = 𝟙 _ :=
    (congrArg (imageClass F) (edgeClass_map_id _ _)).trans ((hoFunctor.map F).toFunctor.map_id _)
  have h' : (n ab).hom = (n a₁).hom ≫ iχ.hom :=
    (Iso.comp_inv_eq iχ).1 ((congrArg (_ ≫ ·) hmχ.symm).trans (h.symm.trans
      ((congrArg (· ≫ _) hid).trans (Category.id_comp _))))
  refine ⟨Q, c', w, hw, i₀.inv, hi₀, ?_⟩
  refine (congrArg (imageClass F i₀.inv ≫ ·) h').trans ?_
  refine (congrArg (imageClass F i₀.inv ≫ ·) ((n a₁).hom_inv_id_assoc _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ n') ((imageClass_comp F _ _).symm.trans
    ((congrArg (imageClass F) i₀.inv_hom_id).trans
      ((hoFunctor.map F).toFunctor.map_id _)))).trans (Category.id_comp _))

end Exhaustion

end LanglandsSpectral

end
