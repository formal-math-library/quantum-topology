import Canon.Lemmas.DerivedGeometry.Postnikov.BaseLocality
import Canon.Lemmas.DerivedGeometry.Postnikov.TranslatedComparison
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ClassifyingRigidification
import Canon.Lemmas.LanglandsStatement.RankOne.RigidifiedOperation

/-!
# Local systems of a commutative group from models of the rigidified ones

Over a field of characteristic zero let `R` be the local systems with values in the classifying
stack `Z` of a commutative affine group rigidified at a rational point, a map `J ⟶ R` a weak
equivalence over discrete algebras and a map `O ⟶ R` give the deformations in positive degrees.
Then the local systems are the product of `J`, `O` and `Z`, evaluation at the point being the
projection to `Z`.

## Main results

* `LanglandsStatement.exists_isEquivalenceOver_product_classifying`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial Opposite DerivedGeometry InfinityCat
open DGQuotient SquareZeroIdeals MonoidalCategory CartesianMonoidalCategory
open SSet (overFibreMap leftFibrations)

noncomputable section

namespace InfinityCat

variable {S : SSet.{u}} [SSet.Quasicategory S] {X Y W : Over S}

/-- An equivalence over the base times a left fibration is an equivalence over the base. -/
theorem IsEquivalenceOver.prodRight (hX : leftFibrations X.hom) (hY : leftFibrations Y.hom)
    (hW : leftFibrations W.hom) {f : X ⟶ Y} (hf : IsEquivalenceOver X.hom Y.hom f.left) :
    IsEquivalenceOver (baseProd X W).hom (baseProd Y W).hom
      (baseProd.lift (baseProd.fst X W ≫ f) (baseProd.snd X W)).left := by
  obtain ⟨-, g, hg, hg₁, hg₂⟩ := hf
  let G : Y ⟶ X := Over.homMk g hg
  have key : ∀ {A B : Over S}, leftFibrations A.hom → ∀ (F : A ⟶ B) (F' : B ⟶ A),
      AreNaturallyEquivalentOver A.hom (F ≫ F').left (𝟙 A.left) →
      AreNaturallyEquivalentOver (baseProd A W).hom
        (baseProd.lift (baseProd.fst A W ≫ F) (baseProd.snd A W) ≫
          baseProd.lift (baseProd.fst B W ≫ F') (baseProd.snd B W)).left
        (𝟙 (baseProd A W).left) := by
    intro A B hA F F' h
    rw [baseProd.comp_lift, ← Category.assoc, baseProd.lift_fst, baseProd.lift_snd,
      Category.assoc]
    have := hA.innerFibration
    have := hW.innerFibration
    refine areNaturallyEquivalentOver_pairs hA hW ?_ ?_
    · rw [Category.id_comp,
        show (baseProd.lift (baseProd.fst A W ≫ F ≫ F') (baseProd.snd A W)).left ≫
          pullback.fst A.hom W.hom = pullback.fst A.hom W.hom ≫ (F ≫ F').left from
          pullback.lift_fst _ _ _]
      have h' := CatTransfer.areNaturallyEquivalentOver_comp_left (pullback.fst A.hom W.hom) h
      rw [Category.comp_id] at h'
      exact h'
    · rw [Category.id_comp,
        show (baseProd.lift (baseProd.fst A W ≫ F ≫ F') (baseProd.snd A W)).left ≫
          pullback.snd A.hom W.hom = pullback.snd A.hom W.hom from pullback.lift_snd _ _ _]
      exact CatTransfer.areNaturallyEquivalentOver_rfl _
  exact ⟨Over.w _, (baseProd.lift (baseProd.fst Y W ≫ G) (baseProd.snd Y W)).left, Over.w _,
    CatTransfer.areNaturallyEquivalentOver_symm
      (SSet.leftFibrations.isCoCartesianFibration (baseProd.leftFibrations_hom hX hW))
      (key hX f G (CatTransfer.areNaturallyEquivalentOver_symm
        (SSet.leftFibrations.isCoCartesianFibration hX) hg₁)),
    key hY G f hg₂⟩

end InfinityCat

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Coalgebra.IsCocomm k H] {X : Over (Spec (CommRingCat.of k))} {Z : Prestack k}
  {η : classifyingPoints k H ⟶ Z.obj}

/-- **Local systems of a commutative group are the product of models of the rigidified ones in
degree zero and in positive degrees with the classifying stack**, the rigidification being at the
trivial torsor. -/
theorem exists_isEquivalenceOver_product_classifying (hη : IsClassifyingStack k H η)
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (hlL : IsPostnikovLocal (localSystems X Z).obj) (hlZ : IsPostnikovLocal Z.obj) :
    ∃ e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj,
      e.left.app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
          (nerveEquiv.symm (CommAlgCat.of k k))) = η.left.app (op ⦋0⦌) (trivialTorsor k H) ∧
      ∀ {J O : Over (animatedAlgebras k : SSet.{u + 1})} (_ : leftFibrations J.hom)
        (_ : leftFibrations O.hom) (_ : IsPostnikovLocal J) (_ : IsPostnikovLocal O)
        (a : J ⟶ pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e)
        (b : O ⟶ pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e),
        (∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
          HigherCat.IsWeakEquivalence (overFibreMap a (resolvedPoint B))) →
        (∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
          ∀ z : Δ[0] ⟶ algebraFibre J B,
            HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback z z))) →
        (∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
          HigherCat.IsWeakEquivalence (toUnit (algebraFibre O B))) →
        (∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
          [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (n : ℕ) x x' y,
          Transports (W := J) (resolvedClass
            (commQuotientMap (splitSquareZero k T N (n + 1 : ℕ)).isDGIdeal_ann)) x y →
          Transports (resolvedClass
            (commQuotientMap (splitSquareZero k T N (n + 1 : ℕ)).isDGIdeal_ann)) x' y →
          SSet.π₀.mk x = SSet.π₀.mk x') →
        (∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
          [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (n : ℕ),
          Function.Injective (SSet.mapπ₀
              (overFibreMap b (resolvedPoint (squareZeroShift k T N (n + 1 : ℕ))))) ∧
            ∀ r o, Transports (resolvedClass
                (commQuotientMap (splitSquareZero k T N (n + 1 : ℕ)).isDGIdeal_ann)) r
                ((overFibreMap b _).app _ o) →
              ∃ o', SSet.π₀.mk ((overFibreMap b
                (resolvedPoint (squareZeroShift k T N (n + 1 : ℕ)))).app _ o') = SSet.π₀.mk r) →
        ∃ Ψ : baseProd (baseProd J O) Z.obj ⟶ (localSystems X Z).obj,
          IsEquivalenceOver (baseProd (baseProd J O) Z.obj).hom (localSystems X Z).obj.hom
              Ψ.left ∧
            AreNaturallyEquivalentOver Z.obj.hom
              (Ψ.left ≫ (mappingFibration.evalSection (pointSection p) Z.obj).left)
              (baseProd.snd (baseProd J O) Z.obj).left := by
  have := animatedAlgebras.quasicategory k
  have hT := isEquivalence_toAnimated k
  obtain ⟨m, e, hm, he, hc, hv⟩ := ClassicalPrestack.exists_shearMap_translation_classifying
    hT (fun R => inferInstance)
    (fun R g h => @mul_comm (HopfAlgebra.Points k H R) _ g h) hη
    fun Y hY => isDerivedStack_mappingPrestack ⟨Y, hY⟩ Z hη.2.1
  refine ⟨e, hv.trans (congrArg (η.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)), ?_⟩
  intro J O hJ hO hlJ hlO a b ha hJd hOd hJπ hb
  have hS : leftFibrations (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom :=
    MorphismProperty.id_mem SSet.leftHornInclusions.{u + 1}.rlp _
  have hL : leftFibrations (localSystems X Z).obj.hom := (localSystems X Z).property
  have hR := pathFibreProduct.leftFibrations_hom
    (mappingFibration.evalSection (pointSection p) Z.obj) e hL hS Z.property
  have hlS := isPostnikovLocal_base k
  have hlR := IsPostnikovLocal.pathFibreProduct hL hS Z.property hlL hlS hlZ
    (mappingFibration.evalSection (pointSection p) Z.obj) e
  obtain ⟨Φ, hΦ, hp⟩ := exists_isEquivalenceOver_rigidified_prod Z p e m hm he
  obtain ⟨M, hev, hMc, hM⟩ := mappingFibration.exists_operation (N := _) Z.property
    (pointSection p) m hm hc
  obtain ⟨μ, hμ₁, hμ₂⟩ := exists_bijective_shear_of_split e m he M hev hMc hM Φ hΦ hp
  have hf := isEquivalenceOver_translated hT hJ hO hR hlJ hlO hlR μ a b hμ₁ hμ₂ ha hJd hOd hJπ hb
  have hJO := baseProd.leftFibrations_hom hJ hO
  refine ⟨baseProd.lift (baseProd.fst _ _ ≫ translated μ a b) (baseProd.snd _ _) ≫ Φ,
    (hf.prodRight hJO hR Z.property).trans (baseProd.leftFibrations_hom hJO Z.property) hL hΦ,
    ?_⟩
  have h := CatTransfer.areNaturallyEquivalentOver_comp_left
    (baseProd.lift (baseProd.fst (baseProd J O) Z.obj ≫ translated μ a b)
      (baseProd.snd (baseProd J O) Z.obj)).left hp
  rw [← Category.assoc] at h
  rw [Over.comp_left]
  refine (congrArg (AreNaturallyEquivalentOver Z.obj.hom _) ?_).mp h
  exact pullback.lift_snd _ _ _

end LanglandsStatement

end
