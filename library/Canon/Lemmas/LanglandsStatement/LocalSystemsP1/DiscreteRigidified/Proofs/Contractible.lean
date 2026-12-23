import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.TorsorSlice
import Canon.Lemmas.InfinityCat.FibreClasses
import Canon.Lemmas.InfinityCat.FibreRetraction
import Canon.Lemmas.InfinityCat.NerveSectionsFibre
import Canon.Lemmas.InfinityCat.RigidifiedFibreContractible
import Canon.Lemmas.InfinityCat.VertexRestriction
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteRigidified.Proofs.FinitePointsLocality
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteRigidified.Sections
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.TorsorValues

/-!
# Rigidified local systems on the projective line over an ordinary algebra

Over an ordinary algebra the maps out of the de Rham prestack of the projective line into the
classifying stack are sections of torsors over the points of finite type and the rational point
one.  Those with trivial value at one form a contractible groupoid, so local systems with a
trivialisation at one form a point over every ordinary algebra.

## Main results

* `LanglandsStatement.ProjectiveLine.isWeakEquivalence_toUnit_fibre_rigidified`
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat
open InfinityCat.mappingFibration HomotopicalAlgebra SSet.modelCategoryQuillen
open LanglandsStatement.PointedPoints
open InfinityCat.LeftLocalization (sliceEnd)
open SSet (leftFibrations)

noncomputable section

namespace LanglandsStatement.ProjectiveLine

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k} (R : CommAlgCat.{u} k)

/-- The indices restrict at the rational point to the algebra itself. -/
theorem ratIndex_values {X : Over (Spec (CommRingCat.of k))}
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    SSet.const (X := Δ[0]) (nerveEquiv.symm (ratIndex Ψ p)) ≫ nerveMap (values Ψ p R) =
      SSet.const (nerveEquiv.symm R) :=
  (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))

variable (H) in
/-- The trivial torsor over `R` as a point over `R`. -/
abbrev trivialVertex :
    Δ[0] ⟶ pullback (torsors k H).pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) :=
  pullback.lift (SSet.const (nerveEquiv.symm (trivialPoint H R))) (𝟙 _)
    ((SSet.const_comp _ _).trans ((congrArg SSet.const (ComposableArrows.ext₀ rfl)).trans
      (Category.id_comp _).symm))

/-- **Sections with trivial value at the rational point are contractible.** -/
theorem isWeakEquivalence_toUnit_trivialValueSections [CharZero k] [Algebra ℚ R]
    (e : Ψ ≅ CommAlgCat.nilradicalReduction k) :
    HigherCat.IsWeakEquivalence (toUnit (pullback
      (mapOver.restrictVertex (nerveMap (values Ψ (chartLineOne k ≫ chartIncl k 0) R))
        (torsors k H).pointsProjection _ (ratIndex_values R _))
      (trivialVertex H R))) := by
  let p := chartLineOne k ≫ chartIncl k 0
  let D := values Ψ p R
  let q := (torsors k H).pointsProjection
  let E := mapOver.restrictVertex (nerveMap D) q _ (ratIndex_values R p)
  let ι := pullback.fst q (SSet.const (X := Δ[0]) (nerveEquiv.symm R))
  have : Mono (SSet.const (nerveEquiv.symm R) : (Δ[0] : SSet.{u + 1}) ⟶ nerve (CommAlgCat.{u} k)) :=
    SSet.stdSimplex.isTerminalObj₀.mono_from _
  have : Mono ι := pullback.fst_of_mono
  have hs := isWeakEquivalence_toUnit_sectionsFibre (LocallyTrivialTorsor.forget k H) D
    (ratIndex Ψ p) (trivialPoint H R) (exists_trivialSection R p)
    (existsUnique_sectionHom R e)
  have hE : E ≫ ι = lift (SSet.const (nerveEquiv.symm (ratIndex Ψ p))) (𝟙 _) ≫
      mapOver.ev (nerveMap D) q := mapOver.restrictVertex_fst _ _ _ _
  have hx : trivialVertex H R ≫ ι = SSet.const (nerveEquiv.symm (trivialPoint H R)) :=
    pullback.lift_fst _ _ _
  let m := pullback.map E (trivialVertex H R)
    (lift (SSet.const (nerveEquiv.symm (ratIndex Ψ p))) (𝟙 _) ≫ mapOver.ev (nerveMap D) q)
    (SSet.const (nerveEquiv.symm (trivialPoint H R))) (𝟙 _) (𝟙 _) ι
    (hE.trans (Category.id_comp _).symm) (hx.trans (Category.id_comp _).symm)
  have hm₁ : m ≫ pullback.fst _ _ = pullback.fst _ _ :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have hm₂ : m ≫ pullback.snd _ _ = pullback.snd _ _ :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have : IsIso m := ⟨pullback.lift (pullback.fst _ _) (pullback.snd _ _) ((cancel_mono ι).1
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hE).trans (pullback.condition.trans
        ((congrArg (_ ≫ ·) hx.symm).trans (Category.assoc _ _ _).symm))))),
    pullback.hom_ext
      (((Category.assoc _ _ _).trans ((congrArg (m ≫ ·) (pullback.lift_fst _ _ _)).trans hm₁)).trans
        (Category.id_comp _).symm)
      (((Category.assoc _ _ _).trans ((congrArg (m ≫ ·) (pullback.lift_snd _ _ _)).trans hm₂)).trans
        (Category.id_comp _).symm),
    pullback.hom_ext
      (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hm₁).trans (pullback.lift_fst _ _ _))).trans
        (Category.id_comp _).symm)
      (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hm₂).trans (pullback.lift_snd _ _ _))).trans
        (Category.id_comp _).symm)⟩
  exact (HigherCat.isWeakEquivalence_toUnit_iff (HigherCat.isWeakEquivalence_of_isIso m)).2 hs

variable {BG : Prestack k} (η : classifyingPoints k H ⟶ BG.obj)
  (ψ : (torsors k H).animatedPoints ⟶ BG.obj)
  (hψη : AreNaturallyEquivalentOver BG.obj.hom
    (animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
  (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
    (pullback.map (torsors k H).pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm A))
      BG.obj.hom (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
      ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
      ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))

include hψη in
/-- The trivial torsor and the origin have one class in the fibre of the classifying stack. -/
theorem π₀_mk_torsorSlice_eq :
    SSet.π₀.mk (SSet.yonedaEquiv (trivialVertex H R ≫
      pullback.map (torsors k H).pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm R))
        BG.obj.hom (SSet.const (vertex R))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm))) =
    SSet.π₀.mk (SSet.yonedaEquiv (pullback.lift
      (SSet.const (η.left.app _ (nerveEquiv.symm (Translation.torsor R : TrivialTorsors k H))))
      (𝟙 _) (by
        rw [SSet.const_comp, Category.id_comp]
        refine congrArg SSet.const ((ConcreteCategory.congr_hom
          (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans ?_)
        exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) (ComposableArrows.ext₀ rfl)) :
      Δ[0] ⟶ pullback BG.obj.hom (SSet.const (vertex R)))) := by
  let x : Δ[0] ⟶ pullback (classifyingPoints k H).hom (SSet.const (X := Δ[0]) (vertex R)) :=
    pullback.lift (SSet.const (nerveEquiv.symm (Translation.torsor R : TrivialTorsors k H))) (𝟙 _) (by
      refine (SSet.const_comp _ _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact congrArg (fun a ↦ SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ a))
        (ComposableArrows.ext₀ rfl))
  have key := congrFun (mapπ₀_overFibreMap_eq hψη (vertex R))
    (SSet.π₀.mk (SSet.yonedaEquiv x))
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp] at key
  refine Eq.trans ?_ (key.trans ?_) <;>
    refine congrArg (fun m ↦ SSet.π₀.mk (SSet.yonedaEquiv m))
      (pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  · refine (((Category.assoc _ _ _).trans (congrArg (trivialVertex H R ≫ ·)
      (pullback.lift_fst _ _ _))).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ψ.left) (pullback.lift_fst _ _ _)).trans (SSet.const_comp _ _)))).trans ?_
    refine Eq.trans ?_ (((Category.assoc _ _ _).trans (congrArg (x ≫ ·)
      (pullback.lift_fst _ _ _))).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans (SSet.const_comp _ _)))).symm
    exact congrArg SSet.const (congrArg (ψ.left.app _) (ComposableArrows.ext₀ rfl))
  · exact (((Category.assoc _ _ _).trans (congrArg (x ≫ ·)
      (pullback.lift_fst _ _ _))).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans (SSet.const_comp _ _)))).trans
      (pullback.lift_fst _ _ _).symm

variable [CharZero k]

include hψη hψ in
/-- **Local systems trivialised at one form a point over an ordinary algebra.** -/
theorem isWeakEquivalence_toUnit_fibre_rigidified (hT : InfinityCat.IsEquivalence (toAnimated k)) :
    HigherCat.IsWeakEquivalence (toUnit (pullback
      (pathFibreProduct (evalSection (pointSection (chartLineOne k ≫ chartIncl k 0)) BG.obj)
        (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
          Over.mk (sliceEnd (torsorVertex H η) ≫ BG.obj.hom) ⟶ BG.obj)).hom
      (SSet.const (X := Δ[0]) (vertex R)))) := by
  obtain ⟨Ψ, hΨ, ⟨e⟩⟩ := exists_reducedPiZero_functor k
  let _ : Algebra ℚ R := Algebra.compHom R (algebraMap ℚ k)
  have := animatedAlgebras.quasicategory k
  have := HigherCat.kanComplex_stdSimplex_zero.{u + 1}
  have hW : leftFibrations BG.obj.hom := BG.property
  have := hW.innerFibration
  have : SSet.Quasicategory BG.obj.left := SSet.quasicategory_of_innerFibration BG.obj.hom
  let p := chartLineOne k ≫ chartIncl k 0
  let π : Over.mk (sliceEnd (torsorVertex H η) ≫ BG.obj.hom) ⟶ BG.obj :=
    Over.homMk (sliceEnd (torsorVertex H η)) rfl
  have hU : leftFibrations (sliceEnd (torsorVertex H η) ≫ BG.obj.hom) :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
      (LeftLocalization.leftFibrations_sliceEnd _) hW
  have hUs := HigherCat.isWeakEquivalence_of_rlp_monomorphisms
    (MorphismProperty.pullback_snd (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
      (sliceEnd (torsorVertex H η) ≫ BG.obj.hom) (SSet.const (X := Δ[0]) (vertex R))
      (rlp_slice_torsorVertex H η hW (isStronglyInitial_ofAlgebraFunctor_ground k)))
  let o : Translation k H := ⟨R, (1 : (affineGroupFunctor k H).obj R)⟩
  let u₀ : Δ[0] ⟶ pullback (Over.mk (sliceEnd (torsorVertex H η) ≫ BG.obj.hom)).hom
      (SSet.const (X := Δ[0]) (vertex R)) :=
    pullback.lift (SSet.const (nerveEquiv.symm o) ≫ torsorSlice H η) (𝟙 _) (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ BG.obj.hom) (torsorSlice_sliceEnd H η)))).trans ?_)
      refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (nerveMap (Translation.forgetPoint k H) ≫ ·) (Over.w η)))).trans ?_
      refine (SSet.const_comp _ _).trans ?_
      refine (congrArg SSet.const ?_).trans (Category.id_comp _).symm
      exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) (ComposableArrows.ext₀ rfl))
  have := fibration_pullbackFibreMap_evalSection (vertex R) (pointSection p) hW
  refine pathFibreProduct.isWeakEquivalence_toUnit_fibre _ π
    (leftFibrations_hom hW) hU hW _
    ((congrArg HigherCat.IsWeakEquivalence (toUnit_unique _ _)).mpr
      (hUs.comp HigherCat.isWeakEquivalence_toUnit_stdSimplex_zero)) u₀ ?_
  -- the value of the point of the slice
  have hu₀ : u₀ ≫ SSet.pullbackFibreMap π.left (Over.w π) (SSet.const (X := Δ[0]) (vertex R)) =
      pullback.lift (SSet.const
        (η.left.app _ (nerveEquiv.symm (Translation.torsor R : TrivialTorsors k H)))) (𝟙 _) (by
        rw [SSet.const_comp, Category.id_comp]
        refine congrArg SSet.const ((ConcreteCategory.congr_hom
          (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans ?_)
        exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) (ComposableArrows.ext₀ rfl)) := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [u₀, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc]
    refine (congrArg (_ ≫ ·) (torsorSlice_sliceEnd H η)).trans ((SSet.const_comp _ _).trans ?_)
    exact congrArg SSet.const (congrArg (η.left.app _) (ComposableArrows.ext₀ rfl))
  refine Eq.mpr (congrArg (fun y ↦ HigherCat.IsWeakEquivalence (toUnit (pullback
    (SSet.pullbackFibreMap (evalSection (pointSection p) BG.obj).left
      (Over.w (evalSection (pointSection p) BG.obj)) (SSet.const (X := Δ[0]) (vertex R))) y))) hu₀) ?_
  -- maps out of the pushed points
  let w := animatedAlgebras.ofAlgebraFunctor k
  let D := values Ψ p R
  let q := (torsors k H).pointsProjection
  have hq : leftFibrations q := (torsors k H).leftFibrations_pointsProjection
  have hk₀ : SSet.const (X := Δ[0]) (nerveEquiv.symm (ratIndex Ψ p)) ≫ nerveMap D ≫ w =
      SSet.const (vertex R) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ w) (ratIndex_values R p)).trans (SSet.const_comp _ _))
  let E := mapOver.restrictVertex (nerveMap D ≫ w) BG.obj.hom _ hk₀
  let E' := mapOver.restrictVertex (nerveMap D) q _ (ratIndex_values R p)
  have := hW.fibration_restrictVertex _ _ hk₀
  have := hq.fibration_restrictVertex _ _ (ratIndex_values (Ψ := Ψ) R p)
  have := InfinityCat.kanComplex_fibre_of_leftFibration
    (leftFibrations_hom (N := (schemeDeRham (projectiveLine k)).obj) hW) (vertex R)
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW (vertex R)
  have := InfinityCat.kanComplex_fibre_of_leftFibration hq (nerveEquiv.symm R)
  have := hW.kanComplex_mapOver (nerveMap D ≫ w)
  have := hq.kanComplex_mapOver (nerveMap D)
  have hP := isWeakEquivalence_precomp_pairs hΨ p R hT hW
  have hcongr : ∀ {A : SSet.{u + 1}} {g : A ⟶ animatedAlgebras k} {Z : SSet.{u + 1}}
      {z : Z ⟶ animatedAlgebras k} (f f' : A ⟶ Z) (hf : f ≫ z = g) (hf' : f' ≫ z = g),
      f = f' → mapOver.precomp f hf BG.obj.hom = mapOver.precomp f' hf' BG.obj.hom := by
    rintro _ _ _ _ f _ _ _ rfl
    rfl
  have compat : SSet.pullbackFibreMap
        (evalSection (pointSection p) BG.obj).left (Over.w (evalSection (pointSection p) BG.obj))
        (SSet.const (X := Δ[0]) (vertex R)) ≫ 𝟙 _ =
      (fibrePairs (vertex R) ≫ mapOver.precomp (pairs hΨ p R) (pairs_hom hΨ p R) BG.obj.hom) ≫ E := by
    rw [Category.comp_id, ← fibrePairs_precomp_sectionPair]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (_ ≫ ·) ?_
    show _ = _ ≫ mapOver.precomp _ hk₀ BG.obj.hom ≫ _
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ _) (Eq.trans ?_ (SSet.ArrowRetraction.precomp_comp _ _ _ _ _).symm)
    exact hcongr _ _ _ _ (pairs_none hΨ p R).symm
  refine (HigherCat.isWeakEquivalence_toUnit_pullback_iff_of_map
    ((HigherCat.isWeakEquivalence_of_isIso _).comp hP) (HigherCat.isWeakEquivalence_id _) compat
    (congrArg (fun m ↦ SSet.π₀.mk (SSet.yonedaEquiv m)) (Category.comp_id _))).2 ?_
  -- maps into the torsors
  have hev : (mapOver.ev (nerveMap D) q ≫ ψ.left) ≫ BG.obj.hom = fst _ _ ≫ nerveMap D ≫ w :=
    (Category.assoc _ _ _).trans ((congrArg (mapOver.ev _ _ ≫ ·) (Over.w ψ)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ w) (mapOver.ev_comp _ _)).trans (Category.assoc _ _ _))))
  have compat' : E' ≫ pullback.map q (SSet.const (X := Δ[0]) (nerveEquiv.symm R))
        BG.obj.hom (SSet.const (vertex R)) ψ.left (𝟙 _) w (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm) =
      mapOver.curry (nerveMap D ≫ w) BG.obj.hom (mapOver.ev (nerveMap D) q ≫ ψ.left) hev ≫ E := by
    let c := mapOver.curry (nerveMap D ≫ w) BG.obj.hom (mapOver.ev (nerveMap D) q ≫ ψ.left) hev
    let κ : ∀ Z : SSet.{u + 1}, Z ⟶ nerve (Index Ψ p) := fun Z ↦
      SSet.const (nerveEquiv.symm (ratIndex Ψ p))
    have hl : c ≫ lift (κ _) (𝟙 _) = lift (κ _) (𝟙 _) ≫ (nerve (Index Ψ p) ◁ c) :=
      CartesianMonoidalCategory.hom_ext _ _ (by
        simp only [κ, Category.assoc, whiskerLeft_fst, lift_fst]
        exact SSet.comp_const c _) (by simp)
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    refine (Category.assoc _ _ _).trans ((congrArg (E' ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ψ.left)
      (mapOver.restrictVertex_fst _ _ _ _)).trans (Category.assoc _ _ _))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (c ≫ ·) (mapOver.restrictVertex_fst _ _ _ _))).symm
    exact (congrArg (lift (κ _) (𝟙 _) ≫ ·) (mapOver.whiskerLeft_curry_ev _ _ _ hev).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ mapOver.ev _ _) hl.symm).trans
        (Category.assoc _ _ _)))
  exact (HigherCat.isWeakEquivalence_toUnit_pullback_iff_of_map
    (TorsorValues.isWeakEquivalence_curry_ev_comp ψ hψ (nerveMap D) hev) (hψ R) compat'
    (π₀_mk_torsorSlice_eq R η ψ hψη)).1 (isWeakEquivalence_toUnit_trivialValueSections R e)

end LanglandsStatement.ProjectiveLine

end
