import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.SectorSheaves
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.StartSupport
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.TrivialLocus

/-!
# Arrows out of half-twisted starts into pulled ends

From the start of a universal edge along the Hecke map, half-twisted and with a colour acyclic
away from the trivial modification, pullback along trivial modifications is bijective on the
arrows over maps into one point into what is pulled back from the end.

## Main results

* `LanglandsTheory.existsUnique_supportedArrow`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat InfinityCat.Operators ClassicalLanglands
  CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) (n : ℕ)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

variable {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀)

/-- **Pullback along trivial modifications is bijective on the arrows out of the start into the
pulled ends.** -/
theorem existsUnique_supportedArrow
    [Quasicategory (QCoh (chainPrestack χ hχ hG (actedOperation.{u} n)).deRham : SSet.{u + 1})]
    (hbij : ∀ {M N : qcohHo.obj (op (chainPrestack χ hχ hG (actedOperation.{u} n)).deRham)},
      (∀ y, ClassicalPrestack.classicalPointAt y ∈
          Kashiwara.avoiding _ (trivialLocus χ hχ n hG) → ∀ (i : ℤ) a,
        ((valueTuple _ M.as.as y).obj a).toDGModule.HomologyVanishes i) →
      ((chainPrestack χ hχ hG _).hoCentre (actedSign χ hχ n hG)).app M = 𝟙 M →
      ((chainPrestack χ hχ hG _).hoCentre (actedSign χ hχ n hG)).app N = 𝟙 N →
      Function.Bijective ((sheafPullback
        (ClassicalPrestack.deRhamMap (trivialFibreMap χ hχ n hG))).map : (M ⟶ N) → _))
    (hzero : ∀ T y, ClassicalPrestack.classicalPointAt y ∈
        Kashiwara.avoiding _ (trivialLocus χ hχ n hG) → ∀ (j : ℤ) a,
      ((tupleOf ((colourValue χ hχ n hv₀).app _ (colourImage χ hχ n hG T y))).obj a
        ).toDGModule.HomologyVanishes j)
    (v : partPoints (globalOperations χ hχ)
        (InsertionData.SingleInsertion.lastFace.{u + 1} ⋙ (unitInsertion.{u + 1} n).toBase) ⟶
          moduleFamily k)
    (hv : IsCorrespondenceSection (globalOperations χ hχ) (globalBase χ hχ) (moduleFamilyProj k)
      (InsertionData.SingleInsertion.lastFace.{u + 1} ⋙ (unitInsertion.{u + 1} n).toBase) v)
    (hc : (globalHeckeSheaves.keepColours χ hχ).app _ ((globalHeckeSheaves χ hχ).δ 1
        (⟨_, v, hv⟩ : CorrespondenceSimplex (globalOperations χ hχ) (globalBase χ hχ)
          (moduleFamilyProj k) (op ⦋1⦌))) =
      (⟨_, v₀, hv₀⟩ : CorrespondenceSimplex (_ ≫ automorphicPoints.toOperation k H X)
        (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
        (op ⦋0⦌)))
    (hx : IsHalfTwistedOnCurve χ hχ ((globalHeckeSheaves χ hχ).δ 1
        (⟨_, v, hv⟩ : CorrespondenceSimplex (globalOperations χ hχ) (globalBase χ hχ)
          (moduleFamilyProj k) (op ⦋1⦌))) ∧
      IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _ ((globalHeckeSheaves χ hχ).δ 1
        (⟨_, v, hv⟩ : CorrespondenceSimplex (globalOperations χ hχ) (globalBase χ hχ)
          (moduleFamilyProj k) (op ⦋1⦌)))))
    (T' : PartTransport (globalOperations χ hχ) (globalBase χ hχ)
        (((unitInsertion.{u + 1} n).toBaseParts InsertionStage.triangle.{u + 1}).map
          (finalPush (π := (unitInsertion.{u + 1} n).positions)
            (σ := InsertionStage.triangle.{u + 1}) (unitSingle.{u + 1} n).output)))
    ⦃b' : PartSections (globalOperations χ hχ) (globalBase χ hχ) (moduleFamilyProj k)
        (((unitInsertion.{u + 1} n).toBaseParts InsertionStage.triangle.{u + 1}).obj
          (unitSingle.{u + 1} n).triangleEnd)⦄
    (g : (sectionsFunctor (moduleFamilyProj k)
        ((unitSingle.{u + 1} n).middleMap (unitPoints χ hχ n) (unitPoints_operations χ hχ n))
        ((unitSingle.{u + 1} n).middleMap_base (unitPoints χ hχ n) (unitPoints_operations χ hχ n)
          (unitPoints_algebras χ hχ n))).obj
            (valueObj hv (startPart (unitSingle.{u + 1} n).output)) ⟶
      (sectionsFunctor (moduleFamilyProj k)
        ((unitSingle.{u + 1} n).middleMap (unitPoints χ hχ n) (unitPoints_operations χ hχ n))
        ((unitSingle.{u + 1} n).middleMap_base (unitPoints χ hχ n) (unitPoints_operations χ hχ n)
          (unitPoints_algebras χ hχ n))).obj ((T'.pullFunctor (moduleFamilyProj k)).obj b'))
    {c c' : FinPtd.{u + 1}} (ψ : c ⟶ c')
    (hψ : ∀ j, ((ψ : Fin _ → Option _) j).isSome) (hc' : c' = FinPtd.of 1)
    (hg : (sectionsIndex (moduleFamilyProj k) _).IsHomLift ψ g) :
    let b : SectionsHo (moduleFamilyProj k) (operationPoints.base (globalOperations χ hχ)
      (globalBase χ hχ) ((unitInsertion.{u + 1} n).toBaseOperation.obj
        (unitSingle.{u + 1} n).upperOperation)) := (T'.pullFunctor (moduleFamilyProj k)).obj b'
    ∃! r : valueObj hv (startPart (unitSingle.{u + 1} n).output) ⟶ b,
      (sectionsIndex (moduleFamilyProj k) _).IsHomLift ψ r ∧
        (sectionsFunctor (moduleFamilyProj k)
          ((unitSingle.{u + 1} n).middleMap (unitPoints χ hχ n) (unitPoints_operations χ hχ n))
          ((unitSingle.{u + 1} n).middleMap_base (unitPoints χ hχ n) (unitPoints_operations χ hχ n)
            (unitPoints_algebras χ hχ n))).map r = g := by
  subst hc'
  refine existsUnique_lift_middleMap χ hχ n hG (fun M N w hw hψw hN => ?_) g hg
  have hsome : ∀ i, selection (x := (toSheafColours _).obj M) w i ≠ none := fun i => by
    rw [selection_of_isHomLift (x := (toSheafColours _).obj M) w hψw]
    intro h
    revert h
    have : ∀ {a b : FinPtd.{u + 1}} (e : a = b) (φ : b ⟶ FinPtd.of 1),
        (∀ j, ((φ : Fin _ → Option _) j).isSome) → ∀ i, (eqToHom e ≫ φ) i ≠ none := by
      rintro a _ rfl φ h i
      rw [eqToHom_refl, Category.id_comp]
      exact Option.ne_none_iff_isSome.2 (h i)
    exact this _ ψ hψ i
  exact hbij (fun y hy j => homologyVanishes_startProduct χ hχ n hv₀ hv hG hc
      (O := Kashiwara.avoiding _ (trivialLocus χ hχ n hG))
      (fun φ ha d η => ha d (φ ≫ η)) hzero hw hsome (y := y) hy j)
    (hoCentre_startHom_app_eq_id_of_universal χ hχ n hG hv hx.1 hx.2 hψ w hw hψw)
    (hoCentre_startHom_app_eq_id_of_pulled χ hχ n hG T' b' hN)

end LanglandsTheory

end
