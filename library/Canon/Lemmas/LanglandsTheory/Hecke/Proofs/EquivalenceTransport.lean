import Canon.Lemmas.LanglandsTheory.Family.Proofs.DGPointPushes
import Canon.Lemmas.LanglandsTheory.Hecke.FibreSpaces
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamEquivalence
import Canon.Lemmas.DerivedGeometry.PullbackEquivalence
import Canon.Lemmas.LanglandsSpectral.HK.Family.CylinderIso

/-!
# Transports along which objects correspond

When transport of objects along a map of parts is an equivalence over every reduced algebra,
pullback of sections along every transport of the parts is an equivalence.

## Main results

* `LanglandsTheory.Hecke.isEquivalence_pullFunctor_of_fibre`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Hecke

variable {k : Type u} [Field k] [CharZero k]

/-- Pullback of sections along the dg points of a map of prestacks that is a weak equivalence over
every animated algebra is an equivalence. -/
theorem isEquivalence_sectionsFunctor_dgPointsMap [InnerFibration (moduleFamilyProj k)]
    [SSet.Quasicategory (moduleFamily k)] {Y Z : Prestack k} (φ : Y ⟶ Z)
    (hφ : ∀ A : (animatedAlgebras k) _⦋0⦌, HigherCat.IsWeakEquivalence
      (SSet.pullbackFibreMap (Prestack.Hom.points φ) (Prestack.Hom.points_proj φ)
        (SSet.const (X := Δ[0]) A))) :
    (sectionsFunctor (moduleFamilyProj k) (Prestack.dgPointsMap φ)
      (Prestack.dgPointsMap_algebra φ)).IsEquivalence := by
  refine isEquivalence_hoFunctor_map ?_
  rw [sectionsPullback_dgPointsMap]
  exact (Prestack.isEquivalence_pullback_of_fibrewise φ hφ).1

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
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

include hlift hfac hc hW in
/-- **Pullback along transports of corresponding objects is an equivalence.** -/
theorem isEquivalence_pullFunctor_of_fibre {n : ℕ} {σ : ComposableArrows O n}
    {x y : SubOperation π σ} {f : x ⟶ y}
    (hF : ∀ R : CommAlgCat.{u} k, IsReduced R →
      (Functor.Fiber.inducedFunctor (ClassicalPrestack.fiberInclusion_comp_eq
        (operationTransport p hlift hfac ((SubOperation.toOperation σ).map f)) R)).IsEquivalence)
    (T : PartTransport (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) f) :
    (T.pullFunctor (moduleFamilyProj k)).IsEquivalence := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hp : IsCoCartesianFibration (moduleFamilyProj k) := isCoCartesianFibration_moduleFamilyProj k
  have := hp.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨T₀, hT₀⟩ := exists_partTransport_transport hlift hfac hc hW f
  obtain ⟨r, hr⟩ := PartTransport.exists_cylinder (leftFibrations_dgLift hW) T₀ T
  let q := moduleFamilyProj k
  let ix := fibreSpaceIso hlift hfac hc hW ((SubOperation.toOperation σ).obj x)
  let iy := fibreSpaceIso hlift hfac hc hW ((SubOperation.toOperation σ).obj y)
  have hx := fibreSpaceIso_hom_base hlift hfac hc hW ((SubOperation.toOperation σ).obj x)
  have hy := fibreSpaceIso_hom_base hlift hfac hc hW ((SubOperation.toOperation σ).obj y)
  let φ := ClassicalPrestack.deRhamMap
    (operationTransport p hlift hfac ((SubOperation.toOperation σ).map f))
  have hφ := isEquivalence_sectionsFunctor_dgPointsMap φ
    (ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap _ hF)
  have hy' := isEquivalence_sectionsFunctor_of_iso q iy hy
  have : (T₀.pullFunctor q ⋙ sectionsFunctor q ix.hom hx).IsEquivalence := by
    have e : T₀.pullFunctor q ⋙ sectionsFunctor q ix.hom hx =
        sectionsFunctor q iy.hom hy ⋙ sectionsFunctor q (Prestack.dgPointsMap φ)
          (Prestack.dgPointsMap_algebra φ) :=
      (sectionsFunctor_comp q _ _ _ _).trans ((sectionsFunctor_congr q hT₀ _ _).trans
        (sectionsFunctor_comp q _ _ _ _).symm)
    rw [e]
    infer_instance
  have := isEquivalence_sectionsFunctor_of_iso q ix hx
  have : (T₀.pullFunctor q).IsEquivalence :=
    Functor.isEquivalence_of_comp_right _ (sectionsFunctor q ix.hom hx)
  exact Functor.isEquivalence_of_iso (hr.pullIso hp)

end LanglandsTheory.Hecke

end
