import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.Proofs.UniversalMaps
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.SectionLoops
import Canon.Lemmas.LanglandsStatement.RankOne.RigidifiedOperation
import Canon.Lemmas.LanglandsStatement.RankOne.WeilPairing.Proofs.LinesTensor

/-!
# Operations on the derived stack of a prestack in groupoids

An operation of a prestack in groupoids `P`, with a unit and an invertible shear, gives an operation
on the derived stack of `P`, with a unit and a shear that is bijective on components.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_point_of_base`: maps from the final prestack are
  constant.
* `DerivedGeometry.ClassicalPrestack.exists_operation`
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry.Prestack
open SSet (overFibreMap IsUniversalMapTo)
open LanglandsTheory.BunPicard LanglandsStatement

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] [CharZero k] {P : ClassicalPrestack k} {S : Prestack k}

attribute [local instance] DivisionRing.toRatAlgebra

/-- **Maps from the final prestack are constant.** -/
theorem exists_point_of_base (f : (base k).toPrestack ⟶ S) :
    ∃ e : point k ⟶ S, AreNaturallyEquivalentOver S.proj (Prestack.Hom.points f)
      (Prestack.Hom.points (toPoint (base k).toPrestack ≫ e)) := by
  have := animatedAlgebras.quasicategory k
  have hS := S.property
  let a : nerve (CommAlgCat.{u} k) _⦋0⦌ := nerveEquiv.symm (CommAlgCat.of k k)
  have ha : IsStronglyInitial a :=
    fun n σ hσ => nerve_boundary_extension_of_isInitial CommAlgCat.isInitialSelf n σ hσ
  let s : (base k).animatedPoints ⟶ S.obj := (base k).toPrestackUnit ≫ f.hom
  obtain ⟨σ, hσ, hσa⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hS (𝟙 _)
    (isStronglyInitial_ofAlgebraFunctor_self (isEquivalence_toAnimated k)) (s.left.app _ a)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w s) (op ⦋0⦌)) a)
  let e : point k ⟶ S := ObjectProperty.homMk (Over.homMk σ hσ)
  refine ⟨e, ((base k).isLocalAlong_toPrestackUnit hS).areNaturallyEquivalentOver hS
    (f := f.hom) (f' := (toPoint (base k).toPrestack ≫ e).hom) ?_⟩
  rw [show ((base k).toPrestackUnit ≫ (toPoint (base k).toPrestack ≫ e).hom).left =
    (base k).animatedPoints.hom ≫ σ from
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ σ) (Over.w (base k).toPrestackUnit))]
  obtain ⟨H, h₀, h₁, hH⟩ := SSet.leftFibrations.exists_homotopy_of_isStronglyInitial hS ha
    s.left ((base k).animatedPoints.hom ≫ σ)
    ((Over.w s).trans ((Category.comp_id _).symm.trans
      ((congrArg (_ ≫ ·) hσ.symm).trans (Category.assoc _ _ _).symm))) hσa.symm
  exact SSet.areNaturallyEquivalentOver_of_overHomotopy (T := (base k).animatedPoints) hS H h₀ h₁
    (hH.trans (congrArg (_ ≫ ·) (Over.w s)))

/-- The map from pairs of points of `P` to pairs of points of its derived stack. -/
abbrev stackPairs (β : P.toPrestack ⟶ S) : (P.prod P).toPrestack ⟶ Prestack.prod S S :=
  Prestack.prod.lift (toPrestackMap (fiberProductFst P.toFinal P.toFinal) ≫ β)
    (toPrestackMap (fiberProductSnd P.toFinal P.toFinal) ≫ β)

variable {β : P.toPrestack ⟶ S} (hβ : IsUniversalMapTo IsDerivedStack β.hom)
  {m : (P.prod P).toBasedCategory ⥤ᵇ P.toBasedCategory} {μ : Prestack.prod S S ⟶ S}
  (hμ : AreNaturallyEquivalentOver S.proj (Prestack.Hom.points (stackPairs β ≫ μ))
    (Prestack.Hom.points (toPrestackMap m ≫ β)))
include hβ hμ

/-- The shear of the operation on the derived stack is bijective on components. -/
theorem bijective_shear_of_operation
    [(prodLift m (fiberProductSnd P.toFinal P.toFinal)).toFunctor.Full]
    [(prodLift m (fiberProductSnd P.toFinal P.toFinal)).toFunctor.Faithful]
    (hm : ReachesPoints (prodLift m (fiberProductSnd P.toFinal P.toFinal)))
    (v : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    Function.Bijective fun c => (SSet.mapπ₀ (overFibreMap μ.hom v) c,
      SSet.mapπ₀ (overFibreMap (baseProd.snd S.obj S.obj) v) c) := by
  have := animatedAlgebras.quasicategory k
  have hS := S.property
  have hSS := (Prestack.prod S S).property
  have : SSet.Quasicategory (Prestack.prod S S).obj.left := quasicategory_of_leftFibrations hSS
  have := hS.innerFibration
  have hβ₂ := isUniversalMapTo_prodLift hβ hβ
  let σ : Prestack.prod S S ⟶ Prestack.prod S S := Prestack.prod.lift μ (Prestack.prod.snd S S)
  obtain ⟨ε, hε, hευ⟩ := hβ₂.exists_isEquivalenceOver (isUniversalMapTo_toPrestackMap_comp _ hm hβ₂)
  have hσ : AreNaturallyEquivalentOver (Prestack.prod S S).proj σ.hom.left ε.left := by
    refine (hβ₂.2.2 _ hβ₂.1 hβ₂.2.1).areNaturallyEquivalentOver hβ₂.1 (f := σ.hom) (f' := ε) ?_
    refine CatTransfer.areNaturallyEquivalentOver_trans hSS.isCoCartesianFibration
      (areNaturallyEquivalentOver_pairs hS hS ?_ ?_)
      (CatTransfer.areNaturallyEquivalentOver_symm hSS.isCoCartesianFibration hευ)
    · refine (congrArg₂ (AreNaturallyEquivalentOver S.proj) (congrArg Prestack.Hom.points
        (?_ : (stackPairs β ≫ σ) ≫ Prestack.prod.fst S S = stackPairs β ≫ μ))
          (congrArg Prestack.Hom.points (?_ : (toPrestackMap (prodLift m (fiberProductSnd
            P.toFinal P.toFinal)) ≫ stackPairs β) ≫ Prestack.prod.fst S S =
              toPrestackMap m ≫ β))).mpr hμ
      · rw [Category.assoc, Prestack.prod.lift_fst]
      · rw [Category.assoc, Prestack.prod.lift_fst, ← Category.assoc, ← toPrestackMap_comp]
        rfl
    · refine (congrArg₂ (AreNaturallyEquivalentOver S.proj) (congrArg Prestack.Hom.points
        (?_ : (stackPairs β ≫ σ) ≫ Prestack.prod.snd S S = toPrestackMap (fiberProductSnd
            P.toFinal P.toFinal) ≫ β))
          (congrArg Prestack.Hom.points (?_ : (toPrestackMap (prodLift m (fiberProductSnd
            P.toFinal P.toFinal)) ≫ stackPairs β) ≫ Prestack.prod.snd S S =
              toPrestackMap (fiberProductSnd P.toFinal P.toFinal) ≫ β))).mpr
                (CatTransfer.areNaturallyEquivalentOver_rfl _)
      · rw [Category.assoc, Prestack.prod.lift_snd, Prestack.prod.lift_snd]
      · rw [Category.assoc, Prestack.prod.lift_snd, ← Category.assoc, ← toPrestackMap_comp]
        rfl
  have hb : Function.Bijective (SSet.mapπ₀ (overFibreMap σ.hom v)) := by
    rw [mapπ₀_overFibreMap_eq (f := σ.hom) (g := ε) hσ v]
    exact (isWeakEquivalence_fibre_of_isEquivalence
      (ObjectProperty.homMk ε : Prestack.prod S S ⟶ Prestack.prod S S) hε.isEquivalence
        v).bijective_mapπ₀
  have h := (baseProd.componentsEquiv (J := S.obj) (O := S.obj) v).bijective.comp hb
  exact (funext fun c => componentsEquiv_mapπ₀_lift μ.hom (baseProd.snd S.obj S.obj) v c) ▸ h

omit [CharZero k] in
/-- The unit of `P` is a unit for the operation on the derived stack, on components. -/
theorem mapπ₀_eq_of_unit {o : (base k).toBasedCategory ⥤ᵇ P.toBasedCategory}
    (α : (prodLift (P.toFinal.comp o) (𝟙 P.toBasedCategory)).comp m ⟶ 𝟙 P.toBasedCategory)
    {e : point k ⟶ S} (he : AreNaturallyEquivalentOver S.proj
      (Prestack.Hom.points (toPrestackMap o ≫ β))
      (Prestack.Hom.points (toPoint (base k).toPrestack ≫ e)))
    (v : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌)
    (c : SSet.π₀ (pullback (baseProd S.obj S.obj).hom (SSet.const (X := Δ[0]) v)))
    (hc : SSet.mapπ₀ (overFibreMap (baseProd.fst S.obj S.obj) v) c =
      SSet.π₀.mk (LanglandsSpectral.sectionValue e.hom v)) :
    SSet.mapπ₀ (overFibreMap μ.hom v) c =
      SSet.mapπ₀ (overFibreMap (baseProd.snd S.obj S.obj) v) c := by
  have := animatedAlgebras.quasicategory k
  have hS := S.property.isCoCartesianFibration
  have := S.property.innerFibration
  let ν : S ⟶ S := Prestack.prod.lift (toPoint S ≫ e) (𝟙 S) ≫ μ
  have hν : AreNaturallyEquivalentOver S.proj ν.hom.left (𝟙 S.obj : S.obj ⟶ S.obj).left := by
    refine (hβ.2.2 _ hβ.1 hβ.2.1).areNaturallyEquivalentOver hβ.1 (f := ν.hom) (f' := 𝟙 S.obj) ?_
    let q := prodLift (P.toFinal.comp o) (𝟙 P.toBasedCategory)
    have h₁ : AreNaturallyEquivalentOver S.proj
        (Prestack.Hom.points (toPrestackMap P.toFinal ≫ toPrestackMap o ≫ β))
        (Prestack.Hom.points (toPrestackMap P.toFinal ≫ toPoint (base k).toPrestack ≫ e)) :=
      CatTransfer.areNaturallyEquivalentOver_comp_left
        (Prestack.Hom.points (toPrestackMap P.toFinal)) he
    have h₂ := areNaturallyEquivalentOver_lift_comp
      (CatTransfer.areNaturallyEquivalentOver_symm hS h₁)
      (CatTransfer.areNaturallyEquivalentOver_rfl (q := S.proj) (Prestack.Hom.points β)) μ
    have h₃ : AreNaturallyEquivalentOver S.proj
        (Prestack.Hom.points (toPrestackMap q ≫ stackPairs β ≫ μ))
        (Prestack.Hom.points (toPrestackMap q ≫ toPrestackMap m ≫ β)) :=
      CatTransfer.areNaturallyEquivalentOver_comp_left (Prestack.Hom.points (toPrestackMap q)) hμ
    have h₄ : AreNaturallyEquivalentOver S.proj (Prestack.Hom.points (toPrestackMap (q.comp m) ≫ β))
        (Prestack.Hom.points (toPrestackMap (𝟙 P.toBasedCategory) ≫ β)) :=
      CatTransfer.areNaturallyEquivalentOver_comp_right (r := S.proj) (Prestack.Hom.points β)
        (Prestack.Hom.points_proj β) (areNaturallyEquivalentOver_toPrestackMap α)
    have e₁ : Prestack.prod.lift (toPrestackMap P.toFinal ≫ toPoint (base k).toPrestack ≫ e) β ≫ μ =
        β ≫ ν := by
      have h : toPrestackMap P.toFinal ≫ toPoint (base k).toPrestack = β ≫ toPoint S :=
        ObjectProperty.hom_ext _ (Over.OverMorphism.ext
          ((Over.w (toPrestackMap P.toFinal).hom).trans (Over.w β.hom).symm))
      rw [← Category.assoc β]
      refine congrArg (· ≫ μ) (prod.hom_ext ?_ ?_)
      · rw [Category.assoc, Prestack.prod.lift_fst, Prestack.prod.lift_fst, ← Category.assoc, h,
          Category.assoc]
      · rw [Category.assoc, Prestack.prod.lift_snd, Prestack.prod.lift_snd, Category.comp_id]
    have e₂ : Prestack.prod.lift (toPrestackMap P.toFinal ≫ toPrestackMap o ≫ β) β ≫ μ =
        toPrestackMap q ≫ stackPairs β ≫ μ := by
      rw [← Category.assoc (toPrestackMap q)]
      refine congrArg (· ≫ μ) (prod.hom_ext ?_ ?_)
      · rw [Category.assoc, Prestack.prod.lift_fst, Prestack.prod.lift_fst, ← Category.assoc,
          ← Category.assoc, ← toPrestackMap_comp, ← toPrestackMap_comp]
        rfl
      · rw [Category.assoc, Prestack.prod.lift_snd, Prestack.prod.lift_snd, ← Category.assoc,
          ← toPrestackMap_comp]
        exact (Category.id_comp β).symm.trans (congrArg (· ≫ β) toPrestackMap_id.symm)
    rw [e₁, e₂] at h₂
    rw [toPrestackMap_comp, Category.assoc, toPrestackMap_id, Category.id_comp] at h₄
    rw [Category.comp_id]
    exact CatTransfer.areNaturallyEquivalentOver_trans hS h₂
      (CatTransfer.areNaturallyEquivalentOver_trans hS h₃ h₄)
  let a := SSet.mapπ₀ (overFibreMap (baseProd.snd S.obj S.obj) v) c
  have ha : SSet.mapπ₀ (overFibreMap (toPoint S ≫ e).hom v) a =
      SSet.π₀.mk (LanglandsSpectral.sectionValue e.hom v) := by
    obtain ⟨a₀, ha₀⟩ := SSet.π₀.mk_surjective a
    rw [← ha₀]
    refine (overFibreMap_comp_apply (toPoint S).hom e.hom v (SSet.π₀.mk a₀)).trans ?_
    exact congrArg (fun p => SSet.π₀.mk ((overFibreMap e.hom v).app _ p))
      (LanglandsSpectral.eq_identityFibrePoint ((overFibreMap (toPoint S).hom v).app _ a₀))
  have hc' : SSet.mapπ₀ (overFibreMap (Prestack.prod.lift (toPoint S ≫ e) (𝟙 S)).hom v) a = c :=
    (baseProd.componentsEquiv (J := S.obj) (O := S.obj) v).injective
      ((componentsEquiv_mapπ₀_lift (toPoint S ≫ e).hom (𝟙 S.obj) v a).trans
        (Prod.ext (ha.trans hc.symm) (mapπ₀_overFibreMap_id _ v a)))
  refine (congrArg _ hc'.symm).trans ((overFibreMap_comp_apply _ μ.hom v a).symm.trans ?_)
  exact (congrFun (mapπ₀_overFibreMap_eq (f := ν.hom) (g := 𝟙 S.obj) hν v) a).trans
    (mapπ₀_overFibreMap_id _ v a)

omit hμ

/-- **Operations on the derived stack.** An operation of a prestack in groupoids with a unit and an
invertible shear gives one on its derived stack. -/
theorem exists_operation (m : (P.prod P).toBasedCategory ⥤ᵇ P.toBasedCategory)
    [(prodLift m (fiberProductSnd P.toFinal P.toFinal)).toFunctor.Full]
    [(prodLift m (fiberProductSnd P.toFinal P.toFinal)).toFunctor.Faithful]
    (hm : ReachesPoints (prodLift m (fiberProductSnd P.toFinal P.toFinal)))
    (o : (base k).toBasedCategory ⥤ᵇ P.toBasedCategory)
    (α : (prodLift (P.toFinal.comp o) (𝟙 P.toBasedCategory)).comp m ⟶ 𝟙 P.toBasedCategory) :
    ∃ (μ : Prestack.prod S S ⟶ S) (e : point k ⟶ S),
      (∀ v, Function.Bijective fun c => (SSet.mapπ₀ (overFibreMap μ.hom v) c,
        SSet.mapπ₀ (overFibreMap (baseProd.snd S.obj S.obj) v) c)) ∧
      ∀ v c, SSet.mapπ₀ (overFibreMap (baseProd.fst S.obj S.obj) v) c =
          SSet.π₀.mk (LanglandsSpectral.sectionValue e.hom v) →
        SSet.mapπ₀ (overFibreMap μ.hom v) c =
          SSet.mapπ₀ (overFibreMap (baseProd.snd S.obj S.obj) v) c := by
  obtain ⟨μ, hμ⟩ := ((isUniversalMapTo_prodLift hβ hβ).2.2 _ hβ.1
    hβ.2.1).exists_comp_areNaturallyEquivalentOver hβ.1 (toPrestackMap m ≫ β).hom
  obtain ⟨e, he⟩ := exists_point_of_base (toPrestackMap o ≫ β)
  exact ⟨ObjectProperty.homMk μ, e, bijective_shear_of_operation hβ hμ hm,
    mapπ₀_eq_of_unit hβ hμ α he⟩

end DerivedGeometry.ClassicalPrestack

end
