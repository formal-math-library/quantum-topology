import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ProductLocality
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.LocalClasses
import Canon.Lemmas.LanglandsStatement.RankOne.WeilPairing.Classify
import Canon.Lemmas.LanglandsStatement.RankOne.WeilPairing.LinesMap
import Canon.Lemmas.MainEquivalence.Lines.TensorLines

/-!
# Line bundles on the classifying stack take tensor products of lines to products

Let the prestack of lines have a universal map to `Z` among the maps to derived stacks: `Z` is the
classifying stack of the multiplicative group.  Tensor products of lines are an operation on `Z`,
with the trivial torsor as unit.  So every line bundle on `Z` is multiplicative for it.

## Main results

* `LanglandsStatement.exists_tensorOperation`: tensor products as an operation on `Z`.
* `LanglandsStatement.exists_trivialPoint`: trivial lines and the trivial torsor.
* `LanglandsStatement.pullbackClass_classify_tensor`: line bundles on `Z` are multiplicative.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet DerivedGeometry InfinityCat Opposite

namespace LanglandsStatement

open ClassicalPrestack DerivedGeometry.Prestack StackLine

section Pairs

variable {k : Type u} [CommRing k] {Z : Prestack k} {V : ClassicalPrestack k}
  {j : (linePrestack k).toPrestack ⟶ Z}

/-- Pairs of lines as pairs of points of `Z`. -/
def linePairs (j : (linePrestack k).toPrestack ⟶ Z) :
    ((linePrestack k).prod (linePrestack k)).toPrestack ⟶ prod Z Z :=
  prod.lift (toPrestackMap (fiberProductFst (linePrestack k).toFinal (linePrestack k).toFinal) ≫ j)
    (toPrestackMap (fiberProductSnd (linePrestack k).toFinal (linePrestack k).toFinal) ≫ j)

/-- The pair of points of a pair of lines. -/
theorem toPrestackMap_prodLift_comp_linePairs (M N : StackLine V) :
    toPrestackMap (prodLift M.toLines N.toLines) ≫ linePairs j =
      prod.lift (M.classify j) (N.classify j) :=
  prod.hom_ext
    (by
      rw [Category.assoc, linePairs, prod.lift_fst, prod.lift_fst, ← Category.assoc,
        ← toPrestackMap_comp]
      rfl)
    (by
      rw [Category.assoc, linePairs, prod.lift_snd, prod.lift_snd, ← Category.assoc,
        ← toPrestackMap_comp]
      rfl)

/-- An operation takes pairs of homotopic maps to homotopic maps. -/
theorem areNaturallyEquivalentOver_lift_comp {Y : Prestack k} {f f' g g' : Y ⟶ Z}
    (hf : AreNaturallyEquivalentOver Z.proj (Prestack.Hom.points f) (Prestack.Hom.points f'))
    (hg : AreNaturallyEquivalentOver Z.proj (Prestack.Hom.points g) (Prestack.Hom.points g'))
    (μ : prod Z Z ⟶ Z) :
    AreNaturallyEquivalentOver Z.proj (Prestack.Hom.points (prod.lift f g ≫ μ))
      (Prestack.Hom.points (prod.lift f' g' ≫ μ)) := by
  have := animatedAlgebras.quasicategory k
  have := Z.property.innerFibration
  refine CatTransfer.areNaturallyEquivalentOver_comp_right (r := Z.proj) (Prestack.Hom.points μ)
    (Prestack.Hom.points_proj μ) (areNaturallyEquivalentOver_pairs Z.property Z.property ?_ ?_)
  · exact (congrArg₂ (AreNaturallyEquivalentOver Z.proj)
      (congrArg Prestack.Hom.points (prod.lift_fst f g))
      (congrArg Prestack.Hom.points (prod.lift_fst f' g'))).mpr hf
  · exact (congrArg₂ (AreNaturallyEquivalentOver Z.proj)
      (congrArg Prestack.Hom.points (prod.lift_snd f g))
      (congrArg Prestack.Hom.points (prod.lift_snd f' g'))).mpr hg

end Pairs

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k} {V : ClassicalPrestack k}

attribute [local instance] DivisionRing.toRatAlgebra

variable {j : (linePrestack k).toPrestack ⟶ Z}

/-- Derived stacks do not distinguish pairs of lines from pairs of points of the classifying
stack. -/
theorem isLocalAlong_linePairs (hj : SSet.IsUniversalMapTo IsDerivedStack j.hom)
    {U : Over (animatedAlgebras k)} (hU : IsDerivedStack U) :
    IsLocalAlong (linePairs j).hom U := by
  have h := (isLocalAlong_prodLift hj (linePrestack k) hU).comp
    (isLocalAlong_prodMap Z (f := j) (fun V hV => hj.2.2 V hV.1 hV) hU)
  have e : prod.lift (toPrestackMap (fiberProductFst (linePrestack k).toFinal
        (linePrestack k).toFinal) ≫ j) (toPrestackMap (fiberProductSnd (linePrestack k).toFinal
          (linePrestack k).toFinal)) ≫ prod.map (𝟙 Z) j = linePairs j :=
    prod.hom_ext
      (by rw [Category.assoc, prod.map_fst, ← Category.assoc, prod.lift_fst, Category.comp_id]
          exact (prod.lift_fst _ _).symm)
      (by rw [Category.assoc, prod.map_snd, ← Category.assoc, prod.lift_snd]
          exact (prod.lift_snd _ _).symm)
  rw [← e]
  exact h

/-- **Tensor products as an operation** on the classifying stack. -/
theorem exists_tensorOperation (hj : SSet.IsUniversalMapTo IsDerivedStack j.hom) :
    ∃ μ : prod Z Z ⟶ Z, ∀ {V : ClassicalPrestack k} (M N : StackLine V),
      AreNaturallyEquivalentOver Z.proj (Prestack.Hom.points ((M.tensor N).classify j))
        (Prestack.Hom.points (prod.lift (M.classify j) (N.classify j) ≫ μ)) := by
  have := animatedAlgebras.quasicategory k
  have hZ := hj.1.isCoCartesianFibration
  obtain ⟨μ, hμ⟩ := (isLocalAlong_linePairs hj hj.2.1).exists_comp_areNaturallyEquivalentOver hj.1
    ((tautologicalTensor k).classify j).hom
  refine ⟨ObjectProperty.homMk μ, fun {V} M N => ?_⟩
  refine CatTransfer.areNaturallyEquivalentOver_trans hZ
    (areNaturallyEquivalentOver_classify j (tensorIso M N))
    (CatTransfer.areNaturallyEquivalentOver_trans hZ
      (areNaturallyEquivalentOver_classify_pullback j _ _) ?_)
  rw [← toPrestackMap_prodLift_comp_linePairs, Category.assoc]
  exact CatTransfer.areNaturallyEquivalentOver_comp_left _
    (CatTransfer.areNaturallyEquivalentOver_symm hZ hμ)

/-- The free lines exhibit `Z` as the classifying stack of the multiplicative group. -/
theorem isClassifyingStack_classifyingToLines (hj : SSet.IsUniversalMapTo IsDerivedStack j.hom) :
    IsClassifyingStack k (AddMonoidAlgebra k ℤ) (animatedPointsMap (classifyingToLines k) ≫
      (linePrestack k).toPrestackUnit ≫ j.hom) :=
  ⟨hj.1, hj.2.1, fun _ hY hY' => (isLocalAlong_animatedPointsMap
    SatakeTheory.DerivedFoundations.exists_isAugmentedCechConerve_conerveDiagram
      (classifyingToLines k) exists_hom_classifyingToLines hY').comp
        (((linePrestack k).isLocalAlong_toPrestackUnit hY).comp (hj.2.2 _ hY hY'))⟩

/-- **Trivial lines are the trivial torsor**: their maps to the classifying stack are constant, at
the point of the trivial torsor. -/
theorem exists_trivialPoint (j : (linePrestack k).toPrestack ⟶ Z) :
    ∃ e : point k ⟶ Z, IsTrivialTorsorPoint k (AddMonoidAlgebra k ℤ)
        (animatedPointsMap (classifyingToLines k) ≫ (linePrestack k).toPrestackUnit ≫ j.hom) e ∧
      ∀ V : ClassicalPrestack k, AreNaturallyEquivalentOver Z.proj
        (Prestack.Hom.points ((trivial V).classify j))
        (Prestack.Hom.points (toPoint V.toPrestack ≫ e)) := by
  have := animatedAlgebras.quasicategory k
  have hZ := Z.property
  let a : nerve (CommAlgCat.{u} k) _⦋0⦌ := nerveEquiv.symm (CommAlgCat.of k k)
  have ha : IsStronglyInitial a :=
    fun n σ hσ => nerve_boundary_extension_of_isInitial CommAlgCat.isInitialSelf n σ hσ
  have hb : IsStronglyInitial ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) a) :=
    isStronglyInitial_ofAlgebraFunctor_self (isEquivalence_toAnimated k)
  let f : (base k).toPrestack ⟶ Z := (trivial (base k)).classify j
  let s : (base k).animatedPoints ⟶ Z.obj :=
    animatedPointsMap (trivial (base k)).toLines ≫ (linePrestack k).toPrestackUnit ≫ j.hom
  -- the point with the value of the free line over the ground ring
  obtain ⟨σ, hσ, hσa⟩ := leftFibrations.exists_map_of_isStronglyInitial hZ (𝟙 _) hb
    (s.left.app _ a) (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w s) (op ⦋0⦌)) a)
  let e : point k ⟶ Z := ObjectProperty.homMk (Over.homMk σ hσ)
  have hs : AreNaturallyEquivalentOver Z.proj (Prestack.Hom.points f)
      (Prestack.Hom.points (toPoint (base k).toPrestack ≫ e)) := by
    refine ((base k).isLocalAlong_toPrestackUnit hZ).areNaturallyEquivalentOver hZ
      (f := f.hom) (f' := (toPoint (base k).toPrestack ≫ e).hom) ?_
    have hw : ((base k).toPrestackUnit ≫ (toPoint (base k).toPrestack ≫ e).hom).left =
        (base k).animatedPoints.hom ≫ σ :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ σ) (Over.w (base k).toPrestackUnit))
    have hf : (base k).toPrestackUnit ≫ f.hom = s :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ j.hom) (toPrestackUnit_naturality _)).trans
        (Category.assoc _ _ _))
    rw [hw, hf]
    obtain ⟨H, h₀, h₁, hH⟩ := leftFibrations.exists_homotopy_of_isStronglyInitial hZ ha
      s.left ((base k).animatedPoints.hom ≫ σ)
      ((Over.w s).trans ((Category.comp_id _).symm.trans
        ((congrArg (_ ≫ ·) hσ.symm).trans (Category.assoc _ _ _).symm))) hσa.symm
    exact areNaturallyEquivalentOver_of_overHomotopy (T := (base k).animatedPoints) hZ H h₀ h₁
      (hH.trans (congrArg (_ ≫ ·) (Over.w s)))
  refine ⟨e, ?_, fun V => ?_⟩
  · obtain ⟨d⟩ := hb.nonempty_edge ((toAnimated k).app _ (algebraVertex (groundSemifree k)))
    exact ⟨(d.map σ).ofEq (hσa.trans (congrArg (fun x => ((linePrestack k).toPrestackUnit ≫
      j.hom).left.app (op ⦋0⦌) x) (ComposableArrows.ext₀ rfl))) rfl⟩
  · have h := CatTransfer.areNaturallyEquivalentOver_comp_left
      (Prestack.Hom.points (toPrestackMap V.toFinal)) hs
    have h₁ : (trivial V).classify j = toPrestackMap V.toFinal ≫ f := by
      change toPrestackMap (V.toFinal.comp (trivial (base k)).toLines) ≫ j = _
      rw [toPrestackMap_comp, Category.assoc]
      rfl
    have h₂ : toPoint V.toPrestack = toPrestackMap V.toFinal ≫ toPoint (base k).toPrestack :=
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext
        (Over.w (toPrestackMap V.toFinal).hom).symm)
    rw [h₁, h₂, Category.assoc]
    exact h

/-- **Tensor products of lines**: a line bundle on the classifying stack takes them to products. -/
theorem pullbackClass_classify_tensor (hj : SSet.IsUniversalMapTo IsDerivedStack j.hom)
    (M N : StackLine V) {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hL : Prestack.IsLineBundle Z L) :
    pullbackClass ((M.tensor N).classify j) (sheafClass L) =
      pullbackClass (M.classify j) (sheafClass L) *
        pullbackClass (N.classify j) (sheafClass L) := by
  have := animatedAlgebras.quasicategory k
  have hZ := hj.1.isCoCartesianFibration
  obtain ⟨μ, hμ⟩ := exists_tensorOperation hj
  obtain ⟨e, he, heV⟩ := exists_trivialPoint j
  -- maps of `Z` to itself that are lines whose product is the tautological one
  have key (p q : Z ⟶ Z) {P Q : StackLine (linePrestack k)}
      (i : StackLine.Iso (P.tensor Q) (tautologicalLine k))
      (hp : AreNaturallyEquivalentOver Z.proj (Prestack.Hom.points (P.classify j))
        (Prestack.Hom.points (j ≫ p)))
      (hq : AreNaturallyEquivalentOver Z.proj (Prestack.Hom.points (Q.classify j))
        (Prestack.Hom.points (j ≫ q))) :
      pullbackClass (prod.lift p q ≫ μ) = pullbackClass (𝟙 Z) := by
    refine pullbackClass_eq_of_areNaturallyEquivalentOver
      ((hj.2.2 _ hj.1 hj.2.1).areNaturallyEquivalentOver hj.1 (f := (prod.lift p q ≫ μ).hom)
        (f' := (𝟙 Z : Z ⟶ Z).hom) ?_)
    have h := CatTransfer.areNaturallyEquivalentOver_trans hZ
      (CatTransfer.areNaturallyEquivalentOver_symm hZ (CatTransfer.areNaturallyEquivalentOver_trans
        hZ (hμ P Q) (areNaturallyEquivalentOver_lift_comp hp hq μ)))
          (areNaturallyEquivalentOver_classify j i)
    have h₁ : prod.lift (j ≫ p) (j ≫ q) ≫ μ = j ≫ prod.lift p q ≫ μ := by
      rw [← Category.assoc]
      refine congrArg (· ≫ μ) (prod.hom_ext ?_ ?_)
      · rw [prod.lift_fst, Category.assoc, prod.lift_fst]
      · rw [prod.lift_snd, Category.assoc, prod.lift_snd]
    have h₂ : (tautologicalLine k).classify j = j ≫ 𝟙 Z :=
      (classify_tautologicalLine j).trans (Category.comp_id j).symm
    exact (congrArg₂ (AreNaturallyEquivalentOver Z.proj) (congrArg Prestack.Hom.points h₁)
      (congrArg Prestack.Hom.points h₂)).mp h
  have hid : AreNaturallyEquivalentOver Z.proj
      (Prestack.Hom.points ((tautologicalLine k).classify j)) (Prestack.Hom.points (j ≫ 𝟙 Z)) := by
    have := Z.property.innerFibration
    rw [classify_tautologicalLine, Category.comp_id]
    exact CatTransfer.areNaturallyEquivalentOver_rfl _
  have ht : AreNaturallyEquivalentOver Z.proj
      (Prestack.Hom.points ((trivial (linePrestack k)).classify j))
      (Prestack.Hom.points (j ≫ toPoint Z ≫ e)) := by
    have h : toPoint (linePrestack k).toPrestack = j ≫ toPoint Z :=
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Over.w j.hom).symm)
    rw [← Category.assoc, ← h]
    exact heV _
  have h₁ := key (𝟙 Z) (toPoint Z ≫ e) (tensorTrivialIso _) hid ht
  have h₂ := key (toPoint Z ≫ e) (𝟙 Z) (trivialTensorIso _) ht hid
  rw [pullbackClass_eq_of_areNaturallyEquivalentOver (hμ M N), ← pullbackClass_pullbackClass,
    RankOne.pullbackClass_operation_eq_mul (isClassifyingStack_classifyingToLines hj) he h₁ h₂ hL,
    map_mul, pullbackClass_pullbackClass, pullbackClass_pullbackClass, prod.lift_fst, prod.lift_snd]

end LanglandsStatement

end
