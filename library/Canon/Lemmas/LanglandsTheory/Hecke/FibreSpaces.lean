import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.LanglandsSpectral.HK.Family.OperationFibre
import Canon.Lemmas.LanglandsSpectral.HK.Family.SectionsPullback

/-!
# Dg points of the fibres over operations and transports of parts

Let a category be cofibred in groupoids over operations and algebras and let its chains give the
points over animated algebras.  The dg points of the de Rham prestack of its fibre over the
operation of a part are the space of the part, and transport of objects gives transports of parts.

## Main definitions and results

* `LanglandsTheory.Hecke.fibreSpaceIso`: the comparison of spaces.
* `LanglandsTheory.Hecke.exists_partTransport_transport`: **transports of parts from transport of
  objects**.
* `LanglandsTheory.Hecke.isEquivalence_sectionsFunctor_of_iso`,
  `LanglandsTheory.Hecke.surjective_sectionsFunctor_of_iso`: sections on isomorphic spaces.
-/

universe w u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Hecke

section Sections

variable {B E K K' : SSet.{w}} (p : E ⟶ B ⊗ NFin.{w}) {a : K ⟶ B} {a' : K' ⟶ B} (e : K' ≅ K)
  (he : e.hom ≫ a = a')

include he in
/-- The inverse lies over the base. -/
theorem iso_inv_base : e.inv ≫ a' = a := by
  rw [← he, e.inv_hom_id_assoc]

/-- Pullback to an isomorphic space and back changes nothing. -/
theorem sectionsFunctor_hom_inv :
    sectionsFunctor p e.hom he ⋙ sectionsFunctor p e.inv (iso_inv_base e he) =
      𝟭 (SectionsHo p a) := by
  rw [sectionsFunctor_comp]
  simp only [e.inv_hom_id]
  exact (congrArg (fun r => Truncated.mapHomotopyCategory ((truncation 2).map r))
    (sectionsPullback_id p)).trans (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _))

/-- Pullback from an isomorphic space and back changes nothing. -/
theorem sectionsFunctor_inv_hom :
    sectionsFunctor p e.inv (iso_inv_base e he) ⋙ sectionsFunctor p e.hom he =
      𝟭 (SectionsHo p a') := by
  rw [sectionsFunctor_comp]
  simp only [e.hom_inv_id]
  exact (congrArg (fun r => Truncated.mapHomotopyCategory ((truncation 2).map r))
    (sectionsPullback_id p)).trans (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _))

/-- Pullback to an isomorphic space is an equivalence. -/
theorem isEquivalence_sectionsFunctor_of_iso : (sectionsFunctor p e.hom he).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (sectionsFunctor p e.hom he) (sectionsFunctor p e.inv (iso_inv_base e he))
    (eqToIso (sectionsFunctor_hom_inv p e he).symm)
    (eqToIso (sectionsFunctor_inv_hom p e he))).isEquivalence_functor

/-- Pullback to an isomorphic space reaches every tuple of sections. -/
theorem surjective_sectionsFunctor_of_iso :
    Function.Surjective (sectionsFunctor p e.hom he).obj := fun s =>
  ⟨(sectionsFunctor p e.inv (iso_inv_base e he)).obj s,
    congrArg (fun F : SectionsHo p a' ⥤ SectionsHo p a' => F.obj s)
      (sectionsFunctor_inv_hom p e he)⟩

end Sections

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a))

/-- The dg points of the fibre over an operation are the space of the operation among dg points. -/
def fibreSpaceIso (ρ : Operation π) :
    (Prestack.dgPoints (operationFibre p hlift hfac ρ).deRham : SSet.{u + 1}) ≅
      operationPoints (pullback.fst a (toAnimated k) ≫ ω) ρ where
  hom := Prestack.dgPointsMap (operationFibreIso hlift hfac hc hW ρ).hom ≫
    (operationDGPointsIso hW ρ).hom
  inv := (operationDGPointsIso hW ρ).inv ≫
    Prestack.dgPointsMap (operationFibreIso hlift hfac hc hW ρ).inv
  hom_inv_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← Prestack.dgPointsMap_comp, Iso.hom_inv_id,
      Prestack.dgPointsMap_id]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (Prestack.dgPointsMap _), ← Prestack.dgPointsMap_comp,
      Iso.inv_hom_id, Prestack.dgPointsMap_id, Category.id_comp, Iso.inv_hom_id]

/-- It keeps the algebras. -/
@[reassoc]
theorem fibreSpaceIso_hom_base (ρ : Operation π) :
    (fibreSpaceIso hlift hfac hc hW ρ).hom ≫
        operationPoints.base (pullback.fst a (toAnimated k) ≫ ω)
          (pullback.snd a (toAnimated k)) ρ =
      Prestack.dgPoints.algebra (operationFibre p hlift hfac ρ).deRham :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (operationDGPointsIso_hom_base hW ρ)).trans
    (Prestack.dgPointsMap_algebra _))

/-- The image of a map of parts among the operations, as an edge. -/
theorem partEdge_toOperation {n : ℕ} {σ : ComposableArrows O n} {x y : SubOperation π σ}
    (f : x ⟶ y) :
    partEdge f ≫ nerveMap (SubOperation.toOperation σ) =
      SSet.yonedaEquiv.symm (nerve.edgeMk ((SubOperation.toOperation σ).map f)).edge := by
  refine (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm ?_)
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

include hc hW in
/-- **Transports of parts from transport of objects.** -/
theorem exists_partTransport_transport {n : ℕ} {σ : ComposableArrows O n}
    {x y : SubOperation π σ} (f : x ⟶ y) :
    ∃ T : PartTransport (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) f,
      (fibreSpaceIso hlift hfac hc hW _).hom ≫ T.target =
        Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
            (operationTransport p hlift hfac ((SubOperation.toOperation σ).map f))) ≫
          (fibreSpaceIso hlift hfac hc hW _).hom := by
  obtain ⟨L, hω, ha, h₀, h₁⟩ := exists_operationPrestackMap_transport hlift hfac hc hW
    ((SubOperation.toOperation σ).map f)
  obtain ⟨T, hT⟩ := exists_partTransport_operationPrestack hW f _ L
    (hω.trans (congrArg (snd _ _ ≫ ·) (partEdge_toOperation f).symm)) ha h₀ h₁
  refine ⟨T, ?_⟩
  dsimp only [fibreSpaceIso]
  rw [Category.assoc, hT, ← Category.assoc, ← Prestack.dgPointsMap_comp, Iso.hom_inv_id_assoc,
    Prestack.dgPointsMap_comp, Category.assoc]

end LanglandsTheory.Hecke

end
