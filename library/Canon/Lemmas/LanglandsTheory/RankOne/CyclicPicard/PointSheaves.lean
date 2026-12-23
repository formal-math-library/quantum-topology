import Canon.DerivedGeometry.AmpleSheaf
import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeConnective
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.QCohPointValues
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.Locality
import Canon.Lemmas.InfinityCat.UnderlyingEquivalence
import Canon.Lemmas.LanglandsTheory.RankOne.CyclicPicard.PicardClass

/-!
# Sheaves on the point as complexes, with their tensor products

A sheaf on the point is the complex at the ground ring.  It is connective at all points as soon as
the complex is, base change keeping connective modules connective; tensor powers and inverses of
sheaves are those of the complexes in the homotopy category.

## Main definitions and results

* `LanglandsTheory.RankOne.CyclicPicard.value x`: the complex, in the homotopy category.
* `LanglandsTheory.RankOne.CyclicPicard.exists_sheaf`: every complex is a value.
* `LanglandsTheory.RankOne.CyclicPicard.hasUnitTensor_iff`: inverses.
* `LanglandsTheory.RankOne.CyclicPicard.exists_isPowerOf`: powers exist.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory InfinityCat InfinityCat.Operators
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory.RankOne.CyclicPicard

variable {k : Type u} [CommRing k]

/-- Tensor products of finite tuples exist. -/
theorem exists_isTensorOf {C : SymmetricMonoidalInfinityCategory.{u}} {n : ℕ}
    (a : Fin n → (underlying C.proj : SSet.{u}) _⦋0⦌) :
    ∃ w : (underlying C.proj : SSet.{u}) _⦋0⦌,
      InfinityCat.IsTensorOf C.proj (fun i => (a i).1) w.1 := by
  let hP := isOperatorCategory_homotopyIndex C
  obtain ⟨o, π, ho, hπ⟩ := hP.exists_tuple (fun i => (colourAt C (a i)).1)
    fun i => (colourAt C (a i)).2
  obtain ⟨x, hxv⟩ := Truncated.HomotopyCategory.mk_surjective o
  let φ := eqToHom ho ≫ FinPtd.fold.{u} n
  obtain ⟨w, hw⟩ := exists_fibreObj_eq C (liftColour hP o φ).1 (liftColour hP o φ).2
  obtain ⟨t, ht⟩ := TwoCells.exists_homMk_eq (eqToHom hxv ≫ liftOp hP o φ ≫ eqToHom hw.symm)
  choose r hr using fun i => TwoCells.exists_homMk_eq (eqToHom hxv ≫ π i)
  have key : ∀ {y : C.total _⦋0⦌} (e : Edge x y) (ψ : FinPtd.of.{u} n ⟶ FinPtd.of 1)
      (g : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total) x ⟶
        Truncated.HomotopyCategory.mk y),
      edgeClass C e = g → (homotopyIndex C.proj).IsHomLift ψ g →
      IsUniversalArrow (homotopyIndex C.proj) g →
      IsCoCartesianEdge C.proj e.edge ∧ C.proj.app _ e.edge = ComposableArrows.mk₁ ψ := by
    rintro y e ψ _ rfl _ hu
    exact ⟨isCoCartesianEdge_of_isUniversalArrow e hu, app_edge_eq_of_isHomLift e ψ⟩
  refine ⟨w, x, fun i => ⟨r i, key (r i) _ _ (hr i)
    ((IsHomLift.comp_eqToHom_lift_iff _ _ _ hxv).2 (hπ i).toIsHomLift)
    ((isUniversalArrow_of_isIso _).comp (hπ.isUniversalArrow i))⟩, t, key t _ _ ht ?_
    ((isUniversalArrow_of_isIso _).comp
      ((isUniversalArrow_liftOp hP o φ).comp (isUniversalArrow_of_isIso _)))⟩
  refine (IsHomLift.comp_eqToHom_lift_iff _ _ _ hxv).2
    ((IsHomLift.eqToHom_comp_lift_iff _ _ _ hw.symm).2 ?_)
  refine IsHomLift.of_fac' _ _ _ ho (liftColour hP o φ).2 ?_
  have h := selection_liftOp hP o φ
  rw [← cancel_mono (eqToHom (liftColour hP o φ).2), Category.assoc, Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact h

variable [Algebra ℚ k]

/-- Evaluation of sheaves on the point at the ground ring preserves tensor products. -/
theorem isSymMonFunctor_point :
    IsSymMonFunctor (qcohProj (point k))
      (modProj (algebraVertex (groundSemifree k))) (evaluation (point k) (groundPoint k)) :=
  have := quasicategory_dgAlgebra k
  isSymMonFunctor_evaluation (isCoCartesianFamily_moduleFamilyProj k) (point k) (groundPoint k)

/-- Evaluation of sheaves at the ground ring. -/
abbrev groundValueMap : (QCoh (point k) : SSet.{u + 1}) ⟶ moduleCategory (groundSemifree k) :=
  InfinityCat.underlyingMap (evaluation (point k) (groundPoint k)) isSymMonFunctor_point.1

/-- The complex of a sheaf on the point, in the homotopy category. -/
def value (x : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌) : HomotopyMod (groundSemifree k) :=
  (underlyingToColours (modTensorCategory (groundSemifree k))).obj
    (Truncated.HomotopyCategory.mk (groundValueMap.app _ x))

/-- Evaluation at the ground ring is an equivalence. -/
theorem isEquivalence_groundValueMap :
    (hoFunctor.map (InfinityCat.underlyingMap (evaluation (point k) (groundPoint k))
      (isSymMonFunctor_point (k := k)).1)).toFunctor.IsEquivalence := by
  have := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hev : IsSymMonFunctor (qcohProj (point k)) (modProj (algebraVertex (groundSemifree k)))
      (evaluation (point k) (groundPoint k)) := isSymMonFunctor_point
  have hS := (isSymmetricMonoidal_qcohProj hq (point k)).isCoCartesianFibration
  have hT := (isSymmetricMonoidal_modProj (groundSemifree k)).isCoCartesianFibration
  let E := InfinityCat.underlyingMap (evaluation (point k) (groundPoint k)) hev.1
  have := hS.1
  exact isEquivalence_hoFunctor_map (@IsEquivalenceOver.isEquivalence_underlyingMap _ _ _ _ hS.1
    hT.1 _ ((isVectAtGround hq.1).isEquivalenceOver hS hT hev.1))

/-- An equivalence of homotopy categories, followed by one more, reflects isomorphism. -/
theorem nonempty_iso_iff_of_isEquivalence {X Y : SSet.{u + 1}} (E : X ⟶ Y) {D : Type*}
    [Category D] (col : (hoFunctor.obj Y) ⥤ D) [col.IsEquivalence]
    (hE : (hoFunctor.map E).toFunctor.IsEquivalence) (x y : X _⦋0⦌) :
    Nonempty (hoObj x ≅ hoObj y) ↔
      Nonempty (col.obj (hoObj (E.app _ x)) ≅ col.obj (hoObj (E.app _ y))) :=
  ⟨fun ⟨i⟩ => ⟨col.mapIso ((hoFunctor.map E).toFunctor.mapIso i)⟩,
    fun ⟨i⟩ => ⟨(hoFunctor.map E).toFunctor.preimageIso (col.preimageIso i)⟩⟩

/-- An equivalence of homotopy categories reaches every object up to isomorphism. -/
theorem exists_iso_of_isEquivalence {X Y : SSet.{u + 1}} (E : X ⟶ Y) {D : Type*}
    [Category D] (col : (hoFunctor.obj Y) ⥤ D)
    (hE : (hoFunctor.map E).toFunctor.IsEquivalence) (v : Y _⦋0⦌) :
    ∃ x : X _⦋0⦌, Nonempty (col.obj (hoObj (E.app _ x)) ≅ col.obj (hoObj v)) := by
  obtain ⟨x, hx⟩ := Truncated.HomotopyCategory.mk_surjective
    ((hoFunctor.map E).toFunctor.objPreimage (hoObj v))
  exact ⟨x, ⟨col.mapIso (eqToIso (congrArg (hoFunctor.map E).toFunctor.obj hx) ≪≫
    (hoFunctor.map E).toFunctor.objObjPreimageIso (hoObj v))⟩⟩

/-- Sheaves are isomorphic exactly when their complexes are. -/
theorem nonempty_hoObj_iso_iff {x y : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌} :
    Nonempty (hoObj x ≅ hoObj y) ↔ Nonempty (value x ≅ value y) :=
  @nonempty_iso_iff_of_isEquivalence _ _ groundValueMap _ _
    (underlyingToColours (modTensorCategory (groundSemifree k)))
    (isEquivalence_underlyingToColours _) isEquivalence_groundValueMap x y

/-- The structure sheaf has the unit as its value. -/
theorem nonempty_value_structureSheaf :
    Nonempty (value (structureSheaf (point k)) ≅ 𝟙_ (HomotopyMod (groundSemifree k))) := by
  have hT := (isSymmetricMonoidal_modProj (groundSemifree k)).isCoCartesianFibration
  let z := (groundValueMap (k := k)).app _ (structureSheaf (point k))
  have hz : IsUnitVertex (modProj (algebraVertex (groundSemifree k))) z.1 :=
    (isUnitVertex_structureSheaf_point k).map isSymMonFunctor_point
  exact nonempty_iso_unit_of_isTensorOf (C := modTensorCategory (groundSemifree k))
    ((congrArg (fun v => InfinityCat.IsTensorOf (modProj (algebraVertex (groundSemifree k))) v z.1)
      (funext fun i => i.elim0)).mp (hz.isTensorOf_const hT 0))
    (underlyingColour (C := modTensorCategory (groundSemifree k)) z).2

/-- The value of a tensor product of two sheaves. -/
theorem nonempty_value_iso_tensor {x y : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌}
    {w : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌}
    (h : InfinityCat.IsTensorOf (qcohProj (point k)) ![x.1, y.1] w.1) :
    Nonempty (value w ≅ value x ⊗ value y) :=
  nonempty_iso_tensor_of_isTensorOf (C := modTensorCategory (groundSemifree k))
    ((congrArg (fun v => InfinityCat.IsTensorOf (modProj (algebraVertex (groundSemifree k))) v _)
      (funext fun i => by fin_cases i <;> rfl)).mp (h.map isSymMonFunctor_point))
    (underlyingColour (C := modTensorCategory (groundSemifree k)) (groundValueMap.app _ w)).2

/-- **Inverses of sheaves on the point are inverses of their complexes**: the tensor product of two
sheaves is a unit exactly when that of the complexes is. -/
theorem hasUnitTensor_iff {x y : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌} :
    (∃ o, InfinityCat.IsTensorOf (qcohProj (point k)) ![x.1, y.1] o ∧
        InfinityCat.IsTensorOf (qcohProj (point k)) ![] o) ↔
      Nonempty (value x ⊗ value y ≅ 𝟙_ (HomotopyMod (groundSemifree k))) := by
  constructor
  · rintro ⟨o, h, h₀⟩
    let C := modTensorCategory (groundSemifree k)
    have h₂ : InfinityCat.IsTensorOf C.proj ![((groundValueMap (k := k)).app _ x).1,
        ((groundValueMap (k := k)).app _ y).1]
        ((evaluation (point k) (groundPoint k)).app _ o) :=
      (congrArg (fun v => InfinityCat.IsTensorOf C.proj v _)
        (funext fun i => by fin_cases i <;> rfl)).mp (h.map isSymMonFunctor_point)
    have h₁ : InfinityCat.IsTensorOf C.proj ![]
        ((evaluation (point k) (groundPoint k)).app _ o) :=
      (congrArg (fun v => InfinityCat.IsTensorOf C.proj v _) (funext fun i => i.elim0)).mp
        (h₀.map isSymMonFunctor_point)
    obtain ⟨w, -, e, he, hpe⟩ := id h₁
    have := (isStronglyCocartesian_edgeClass (C := C) (FinPtd.fold.{u + 1} 0) e he hpe).toIsHomLift
    have ht := IsHomLift.codomain_eq (homotopyIndex C.proj) (FinPtd.fold.{u + 1} 0)
      (Operators.edgeClass C e)
    obtain ⟨a⟩ := nonempty_iso_tensor_of_isTensorOf h₂ ht
    obtain ⟨b⟩ := nonempty_iso_unit_of_isTensorOf h₁ ht
    exact ⟨a.symm ≪≫ b⟩
  · rintro ⟨i⟩
    have := quasicategory_dgAlgebra k
    let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
      ⟨_, qcohProj (point k),
        isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) (point k)⟩
    obtain ⟨w, hw⟩ := exists_isTensorOf (C := C) (n := 2) ![x, y]
    have hw₂ : InfinityCat.IsTensorOf (qcohProj (point k)) ![x.1, y.1] w.1 :=
      (congrArg (fun v => InfinityCat.IsTensorOf (qcohProj (point k)) v w.1)
        (funext fun i => by fin_cases i <;> rfl)).mp hw
    obtain ⟨j⟩ := nonempty_value_iso_tensor hw₂
    obtain ⟨u⟩ := nonempty_value_structureSheaf (k := k)
    obtain ⟨a⟩ := nonempty_hoObj_iso_iff.2
      (⟨u ≪≫ i.symm ≪≫ j.symm⟩ : Nonempty (value (structureSheaf (point k)) ≅ value w))
    obtain ⟨e, he, hce, h0⟩ := id (isUnitVertex_structureSheaf (point k))
    exact ⟨w.1, hw₂, isTensorOf_of_iso (C := C) (x := structureSheaf (point k))
      ⟨(QCohTensor (point k) : SSet.{u + 1}).δ 1 e, fun i => i.elim0, SSet.Edge.mk e rfl h0, hce,
        he⟩ a⟩

/-- The value of a power is the power of the value. -/
theorem nonempty_value_iso_linePower {n : ℕ} {x t : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌}
    (h : IsPowerOf (qcohProj (point k)) n x.1 t.1) :
    Nonempty (value t ≅ DerivedGeometry.PerfectStacks.linePower (value x) n) :=
  nonempty_iso_linePower_of_isTensorOf (C := modTensorCategory (groundSemifree k))
    (h.map isSymMonFunctor_point)
    (underlyingColour (C := modTensorCategory (groundSemifree k)) (groundValueMap.app _ x)).2
    (underlyingColour (C := modTensorCategory (groundSemifree k)) (groundValueMap.app _ t)).2

/-- Sheaves on the point have all powers. -/
theorem exists_isPowerOf (x : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌) (n : ℕ) :
    ∃ t : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌, IsPowerOf (qcohProj (point k)) n x.1 t.1 :=
  have := quasicategory_dgAlgebra k
  exists_isTensorOf (C := ⟨_, qcohProj (point k),
    isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) (point k)⟩)
    fun _ : Fin n => x

/-- Isomorphic objects of the homotopy category have homology in the same degrees. -/
theorem homologyVanishes_of_iso {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {P Q : SemifreeModule R.1.obj} (i : moduleColour R P ≅ moduleColour R Q) {n : ℤ}
    (hQ : Q.toDGModule.HomologyVanishes n) : P.toDGModule.HomologyVanishes n := by
  obtain ⟨f, hf⟩ := exists_chainColourHom_eq i.hom
  obtain ⟨g, hg⟩ := exists_chainColourHom_eq i.inv
  refine hQ.of_maps f g fun m z hz => ?_
  have h : chainColourHom (R := R) (f ≫ g) = chainColourHom (𝟙 P.toDGModule) := by
    rw [chainColourHom_comp, hf, hg, Iso.hom_inv_id, chainColourHom_id]
  exact sub_mem_boundaries_of_colour_eq h hz

/-- The module of a sheaf, connective if the sheaf is. -/
theorem exists_module (x : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌) :
    ∃ Q : SemifreeModule (groundSemifree k).1.obj,
      Nonempty (value x ≅ moduleColour (groundSemifree k) Q) ∧
        (IsConnectiveSheaf (point k) x → ∀ m < 0, Q.toDGModule.HomologyVanishes m) := by
  obtain ⟨Q, hQ⟩ := exists_eq_moduleObject ((groundValueMap (k := k)).app _ x)
  refine ⟨Q, ⟨eqToIso ((congrArg (fun z => underlyingColour
    (C := modTensorCategory (groundSemifree k)) z) hQ).trans (colour_moduleObject Q))⟩,
    fun hx m hm => ?_⟩
  have h := hx (groundPoint k)
  have e : ((evaluation (point k) (groundPoint k) ≫ (DerivedGeometry.Mod _).ι).app _ x.1) =
      (moduleCategoryIncl (groundSemifree k)).app _ (moduleObject (groundSemifree k) Q) :=
    congrArg ((moduleCategoryIncl (groundSemifree k)).app (op ⦋0⦌)) hQ
  rw [e] at h
  exact h (0 : Fin 1) m hm

/-- A sheaf on the point is connective as soon as its complex is. -/
theorem isConnectiveSheaf_of_value {x : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌}
    {Q : SemifreeModule (groundSemifree k).1.obj}
    (i : value x ≅ moduleColour (groundSemifree k) Q)
    (hQ : ∀ m < 0, Q.toDGModule.HomologyVanishes m) : IsConnectiveSheaf (point k) x := by
  have := quasicategory_dgAlgebra k
  intro y
  have hval : ∀ {z : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌}
      {T : {R : CommDGAlgCat.{u} k // IsSemifree R}}
      (hz : (dgPoints.algebra (point k)).app _ z = algebraVertex T),
      tupleOf ((evaluation (point k) z ≫ (DerivedGeometry.Mod _).ι).app _ x.1) =
        tupleOf ((moduleCategoryIncl T).app _ ((pointValue hz).app _ x)) := fun {z T} hz => by
    conv_rhs => rw [← NatTrans.comp_app_apply, pointValue_incl]
    refine Eq.trans ?_ (congrArg tupleOf (congrArg ((qcohFamily (point k)).app (op ⦋0⦌))
      (Prod.ext (const_app_zero z x).symm (const_app_zero x z) :
        (z, (SSet.const x : (dgPoints (point k) : SSet.{u + 1}) ⟶ _).app _ z) =
          ((SSet.const z : (QCoh (point k) : SSet.{u + 1}) ⟶ _).app _ x, x))))
    refine (tupleOf_sectionMap x z).symm.trans (congrArg tupleOf ?_)
    rw [sectionMap_eq]
    rfl
  let R := groundSemifree k
  let S := algebraOf ((dgPoints.algebra (point k)).app _ y)
  have hy : (dgPoints.algebra (point k)).app _ y = algebraVertex S :=
    CoherentNerve.eq_ofNerve_zero _
  let φ : R.1 ⟶ S.1 := fromGround S.1
  have hx₀ : (dgPoints.algebra (point k)).app _ (groundPoint k) = algebraVertex R := rfl
  obtain ⟨z, e, he⟩ := exists_dgPoints_edge (Y := point k) hx₀ φ
  obtain rfl : z = y := by
    have hz : z.1.2 = algebraVertex S := by
      have h := (e.map (dgPoints.algebra (point k))).tgt_eq
      rw [show (e.map (dgPoints.algebra (point k))).edge = (algebraEdge φ).edge from he] at h
      exact h.symm.trans (algebraEdge φ).tgt_eq
    exact Subtype.ext (Prod.ext
      (z.2.trans ((congrArg ((toAnimated k).app _) (hz.trans hy.symm)).trans y.2.symm))
      (hz.trans hy.symm))
  obtain ⟨Q₀, hQ₀⟩ := exists_eq_moduleObject ((pointValue hx₀).app _ x)
  obtain ⟨P, hP⟩ := exists_eq_moduleObject ((pointValue hy).app _ x)
  obtain ⟨Q', hQ'⟩ := exists_eq_moduleObject ((groundValueMap (k := k)).app _ x)
  let b' : value x ≅ moduleColour R Q' := eqToIso ((congrArg (fun z =>
    underlyingColour (C := modTensorCategory R) z) hQ').trans (colour_moduleObject Q'))
  have hconn : ∀ a, ∀ m : ℤ, m < 0 → ((tupleOf ((evaluation (point k) (groundPoint k) ≫
      (DerivedGeometry.Mod _).ι).app _ x.1)).obj a).toDGModule.HomologyVanishes m := by
    have e : ((evaluation (point k) (groundPoint k) ≫ (DerivedGeometry.Mod _).ι).app _ x.1) =
        (moduleCategoryIncl R).app _ (moduleObject R Q') :=
      congrArg ((moduleCategoryIncl R).app (op ⦋0⦌)) hQ'
    rw [e]
    exact fun _ m hm => homologyVanishes_of_iso (b'.symm ≪≫ i) (hQ m hm)
  rw [hval hx₀, hQ₀] at hconn
  have hQ₀c : ∀ m < 0, Q₀.toDGModule.HomologyVanishes m := hconn (0 : Fin 1)
  have := quasicategory_qcoh (point k)
  have : Quasicategory (moduleCategory S) := quasicategory_moduleCategory S
  obtain ⟨E⟩ := (areNaturallyEquivalent_pointValue φ hx₀ hy e he).nonempty_iso_hoFunctor
  let a : hoObj ((pointValue hy).app _ x) ≅
      hoObj ((moduleCategoryBaseChange φ).app _ ((pointValue hx₀).app _ x)) := E.app (hoObj x)
  let b : moduleColour S P ≅ moduleColour S (Q₀.baseChange φ.hom) :=
    eqToIso ((colour_moduleObject P).symm.trans
      (congrArg (fun z => underlyingColour (C := modTensorCategory S) z) hP.symm)) ≪≫
    (underlyingToColours (modTensorCategory S)).mapIso a ≪≫
    eqToIso ((congrArg (fun z => underlyingColour (C := modTensorCategory S) z)
      ((congrArg ((moduleCategoryBaseChange φ).app (op ⦋0⦌)) hQ₀).trans
        (moduleCategoryBaseChange_moduleObject φ Q₀))).trans (colour_moduleObject _))
  rw [hval hy, hP]
  intro _ m hm
  exact homologyVanishes_of_iso b (SemifreeModule.homologyVanishes_baseChange_of_connective φ
    (IsSemifree.deg_eq_bot R.2) (IsSemifree.deg_eq_bot S.2) hQ₀c hm)

/-- Every complex is the value of a sheaf. -/
theorem exists_sheaf (Q : SemifreeModule (groundSemifree k).1.obj) :
    ∃ x : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌,
      Nonempty (value x ≅ moduleColour (groundSemifree k) Q) := by
  obtain ⟨x, ⟨i⟩⟩ := exists_iso_of_isEquivalence groundValueMap
    (underlyingToColours (modTensorCategory (groundSemifree k))) isEquivalence_groundValueMap
    (moduleObject (groundSemifree k) Q)
  exact ⟨x, ⟨i ≪≫ eqToIso (colour_moduleObject Q)⟩⟩

end LanglandsTheory.RankOne.CyclicPicard

end
