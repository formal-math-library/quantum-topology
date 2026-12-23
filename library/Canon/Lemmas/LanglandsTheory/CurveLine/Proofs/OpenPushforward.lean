import Canon.Lemmas.ClassicalLanglands.TorusTorsor.OpenGlue
import Canon.Lemmas.DerivedGeometry.BaseChange.Proofs.AffinePushforwardHomology
import Canon.Lemmas.DerivedGeometry.BaseChange.StrictPullback
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClassicalPointsPullback
import Canon.Lemmas.DerivedGeometry.IndProper.Proofs.LineOverlap
import Canon.Lemmas.DerivedGeometry.IndProper.ReducedComponents
import Canon.Lemmas.DerivedGeometry.SchemeStackCover.OpenPoints
import Canon.Lemmas.DerivedGeometry.StableSheaves.Sheaves
import Canon.Lemmas.InfinityCat.DiscreteTargetEquivalence
import Canon.Lemmas.LanglandsTheory.CurveLine.AffineDeRham
import Canon.Lemmas.LanglandsTheory.CurveLine.OpenLift
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.SchemeRestriction

/-!
# Pushforward of crystals from an affine open

For an affine open `W` of a separated scheme `X` the part of a point in `W` lifts uniquely to an
étale algebra.  So the inclusion is affine on the dg points of de Rham prestacks, and pullback of
crystals to `W` has a fully faithful right adjoint, whose values at points with field algebras
outside `W` vanish.

## Main results

* `LanglandsTheory.CrystalPoint.exists_openDeRham_pushforward`: the pushforward.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry
  DerivedGeometry DerivedGeometry.Prestack ReducedPoints CommDGAlgCat
open LanglandsSpectral (reduction elementsFibre isStronglyInitial_of_isPullback_elements
  toReduced_app_zero nerveMap_app_symm)

noncomputable section

namespace LanglandsTheory

/-- Over an algebra without reduced components every module is acyclic. -/
theorem homologyVanishes_of_subsingleton_reducedComponents {k : Type u} [CommRing k] [Algebra ℚ k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} [h : Subsingleton (reducedComponents R)]
    (M : DGModule R.1.obj) (n : ℤ) : M.HomologyVanishes n := by
  obtain ⟨N, b, hb, hd⟩ := (toReducedComponents_eq_zero_iff R 1).1 (Subsingleton.elim _ _)
  rw [one_pow] at hd
  intro x hx
  refine ⟨b • x, ?_, ?_⟩
  · rw [add_comm n 1]
    exact M.smul_mem hb hx.1
  · rw [M.d_smul x hb, show M.d x = 0 from hx.2, smul_zero, smul_zero, add_zero, hd]
    exact one_smul _ x

namespace CrystalPoint

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (W : X.left.Opens)

/-- The map of de Rham prestacks of an open. -/
abbrev openDeRham : (schemePrestack (openOver W)).deRham ⟶ (schemePrestack X).deRham :=
  (functorDeRham k).map ((Scheme.schemePoints (CommRingCat.of k)).map (openι W))

omit [CharZero k] in
/-- The points of an open are points. -/
theorem mono_schemePoints_openι :
    Mono ((Scheme.schemePoints (CommRingCat.of k)).map (openι W)) := by
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun a => (mono_iff_injective _).2 ?_
  exact fun p q h => openι_cancel h

omit [CharZero k] in
/-- The points in an open are those that factor through it. -/
theorem mem_pointsIn_iff_exists {a : CommAlgCat.{u} k}
    (x : ((Scheme.schemePoints (CommRingCat.of k)).obj X).obj a) :
    x ∈ (Scheme.pointsIn X W).obj a ↔
      ∃ y, ((Scheme.schemePoints (CommRingCat.of k)).map (openι W)).app a y = x := by
  refine ⟨fun h => (openOver_lift W x h).exists, ?_⟩
  rintro ⟨y, rfl⟩ _ ⟨q, rfl⟩
  exact ((y.left).base q).2

omit [CharZero k] in
/-- The part of a point in an affine open is an initial étale lift. -/
theorem exists_isInitial_elementsFibre_openι [IsSeparated X.hom] (hW : IsAffineOpen W)
    (a : CommAlgCat.{u} k)
    (ξ : ((Scheme.schemePoints (CommRingCat.of k)).obj X).obj
      ((CommAlgCat.nilradicalReduction k).obj a)) :
    ∃ p : (elementsFibre (Functor.whiskerLeft (reducedAlgebras k).ι
        ((Scheme.schemePoints (CommRingCat.of k)).map (openι W))) (pointElements ξ)).Elements,
      Nonempty (IsInitial p) ∧ p.1.hom.hom.toRingHom.Etale := by
  obtain ⟨B, f, hf, hfW, huniv⟩ := exists_etale_openLift hW a ξ
  obtain ⟨y, hy⟩ := (mem_pointsIn_iff_exists W _).1 hfW
  let F := elementsFibre (Functor.whiskerLeft (reducedAlgebras k).ι
    ((Scheme.schemePoints (CommRingCat.of k)).map (openι W))) (pointElements ξ)
  let p := Functor.elementsMk F (Under.mk f) ⟨y, hy⟩
  refine ⟨p, ?_, hf⟩
  have key : ∀ q : F.Elements, Nonempty (Unique (p ⟶ q)) := by
    rintro ⟨Y, w, hw⟩
    obtain ⟨h, hh, hu⟩ := huniv Y.hom ((mem_pointsIn_iff_exists W _).2 ⟨w, hw⟩)
    let m : Under.mk f ⟶ Y := Under.homMk h hh
    refine ⟨{
      default := CategoryOfElements.homMk _ _ m (Subtype.ext (openι_cancel ?_))
      uniq := fun n => CategoryOfElements.ext _ _ _
        (Under.UnderMorphism.ext (hu _ (Under.w n.1))) }⟩
    exact ((F.map m ⟨y, hy⟩).2.trans hw.symm :)
  exact ⟨@IsInitial.ofUnique _ _ _ fun q => (key q).some⟩

omit [CharZero k] in
/-- A point with a field algebra that is not in `W` has only the zero algebra over it with
reduction in `W`. -/
theorem subsingleton_of_map_mem_pointsIn {K B : CommAlgCat.{u} k} (hK : IsField K)
    (x : ((Scheme.schemePoints (CommRingCat.of k)).obj X).obj K)
    (hx : x ∉ (Scheme.pointsIn X W).obj K) (g : K ⟶ B)
    (hg : ((Scheme.schemePoints (CommRingCat.of k)).obj X).map g x ∈
      (Scheme.pointsIn X W).obj B) : Subsingleton B := by
  by_contra hB
  rw [not_subsingleton_iff_nontrivial] at hB
  obtain ⟨q⟩ := (inferInstance : Nonempty (PrimeSpectrum B))
  let := hK.toField
  refine hx ?_
  rintro _ ⟨r, rfl⟩
  have hr : r = ((algSpec (CommRingCat.of k)).map g.op).left q := by
    have : Subsingleton (PrimeSpectrum K) := inferInstance
    exact @Subsingleton.elim (PrimeSpectrum K) _ r _
  rw [hr]
  exact (Scheme.map_mem_pointsIn_iff x g).1 hg ⟨q, rfl⟩

omit [CharZero k] in
/-- The algebra of the point of a dg point is the reduced components of its algebra. -/
theorem classicalPointAt_fst {Z : CommAlgCat.{u} k ⥤ Type u}
    (c : (dgPoints (ClassicalPrestack.ofFunctor Z).deRham : SSet.{u + 1}) _⦋0⦌) :
    (ClassicalPrestack.classicalPointAt c).1 =
      reducedComponents (algebraOf ((dgPoints.algebra _).app _ c)) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (ClassicalPrestack.isPullback_classicalPoints (ClassicalPrestack.ofFunctor Z)).w (op ⦋0⦌)) c
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, ← algebraVertex_algebraOf
    ((dgPoints.algebra (ClassicalPrestack.ofFunctor Z).deRham).app _ c)] at h
  exact congrArg (fun x : ComposableArrows (CommAlgCat.{u} k) 0 => x.obj 0) h

/-- **Pushforward from an affine open**: pullback of crystals has a fully faithful right adjoint,
without values at the points with field algebras outside the open. -/
theorem exists_openDeRham_pushforward (hT : InfinityCat.IsEquivalence (toAnimated k))
    [IsSeparated X.hom] {W : X.left.Opens} (hW : IsAffineOpen W) :
    ∃ (R : qcohHo.obj (op (schemePrestack (openOver W)).deRham) ⥤
        qcohHo.obj (op (schemePrestack X).deRham))
      (_ : sheafPullback (openDeRham W) ⊣ R), R.Full ∧ R.Faithful ∧
      ∀ G (w : CrystalPoint (schemePrestack X)), IsField w.alg →
        w.pt.2 ∉ (Scheme.pointsIn X W).obj w.pt.1 → ∀ (n : ℤ) a,
          ((valueTuple (schemePrestack X).deRham (R.obj G).as.as (dgPoint w)).obj
            a).toDGModule.HomologyVanishes n := by
  let α := (Scheme.schemePoints (CommRingCat.of k)).map (openι W)
  let U := (schemePrestack (openOver W)).deRham
  let Z := (schemePrestack X).deRham
  let j : U ⟶ Z := openDeRham W
  have hj : SSet.leftFibrations (dgPointsMap j) := leftFibrations_dgPointsMap j
    ((isDiscreteLeftFibration_functorDeRham _).leftFibrations_of_comp (Hom.points_proj j)
      U.property)
  have haff : IsAffineMorphism (dgPointsMap j) :=
    isAffineMorphism_dgPointsMap_functorDeRham α hT (exists_isInitial_elementsFibre_openι W hW)
  have := mono_schemePoints_openι W
  have hmono : Mono (dgPointsMap j) :=
    MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms SSet.{u + 1})
      (isPullback_dgPointsMap j) (MorphismProperty.monomorphisms.infer_property _
        (hf := mono_points_functorDeRham α))
  obtain ⟨G, adj, hinv, -, -, hval⟩ := exists_affinePushforward j hj haff
    (StableSheaves.isStableCategory_qcoh Z).quasicategory
    (StableSheaves.isStableCategory_qcoh U).quasicategory
  obtain ⟨ff⟩ := adj.isInvertibleTransformation_counit_iff_fullyFaithful.1 (hinv hmono)
  refine ⟨(hoFunctor.map G.hom).toFunctor, adj.homotopyCategoryAdjunction, ff.full, ff.faithful,
    fun M w hw hout n => ?_⟩
  have := quasicategory_dgAlgebra k
  have := quasicategory_dgPoints Z
  have hq : IsCoCartesianFibration (moduleOneProj k) :=
    (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj
  obtain ⟨v, hv⟩ :=
    (exists_isStronglyInitial_pointFibreProduct_iff (dgPointsMap j) (dgPoint w)).1 (haff _)
  let c := (Limits.pullback.fst (dgPointsMap j) (altSlice.forget _)).app _ v
  let l := (Limits.pullback.snd (dgPointsMap j) (altSlice.forget _)).app _ v
  obtain ⟨e⟩ := (HomInitial.isStronglyInitial_identity (dgPoint w)).nonempty_edge l
  have hl : (altSlice.forget _).app _ l = (dgPointsMap j).app _ c :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := dgPointsMap j)
      (g := altSlice.forget (SSet.const (dgPoint w)))) (op ⦋0⦌)) v).symm
  let e' : Edge (dgPoint w) ((dgPointsMap j).app _ c) :=
    (e.map (altSlice.forget _)).ofEq (SSet.yonedaEquiv_const _) hl
  let g := nerve.homEquiv (e'.map (ClassicalPrestack.classicalPoints (schemePrestack X)))
  have hpt : ClassicalPrestack.classicalPointAt (dgPoint w) = w.pt := by
    have h : toDgPoints _ ≫ ClassicalPrestack.classicalPoints (schemePrestack X) =
        nerveMap (toPoint _) :=
      ((reassoc_of% (isPullback_dgPoints Z).lift_fst _ _ (toDeRham_proj (schemePrestack X)))
        _).trans ((isPullback_fibreProduct _ _).lift_fst _ _ (nerveMap_toPoint_proj _))
    exact congrArg nerveEquiv
      (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) (nerveEquiv.symm w))
  have hK : IsField (ClassicalPrestack.classicalPointAt (dgPoint w)).1 := by
    rw [hpt, show w.pt.1 = _ from w.p_pt]
    exact (CommAlgCat.algEquivOfIso ((resolvedReductionIso k).app w.alg)).toMulEquiv.isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient (nilradical w.alg)).1 (by
        let := hw.toField
        rw [nilradical_eq_zero]
        exact Ideal.bot_isMaximal))
  have : Subsingleton (reducedComponents (algebraOf ((dgPoints.algebra U).app _ c))) := by
    rw [← classicalPointAt_fst]
    refine subsingleton_of_map_mem_pointsIn W hK
      (ClassicalPrestack.classicalPointAt (dgPoint w)).2 ?_ g.1 ?_
    · rw [hpt]
      exact hout
    · exact (mem_pointsIn_iff_exists W _).2 ⟨_, g.2.symm⟩
  refine (forall_homologyVanishes_affinePushforward_iff hq (hval hq _ v hv) M.as.as n).2
    fun a => ?_
  have halg : (valueTuple U M.as.as c).alg = algebraOf ((dgPoints.algebra U).app _ c) := by
    have h := (ConcreteCategory.congr_hom (NatTrans.congr_app
      (InfinityCat.fibre_ι_comp (moduleFamilyToAlgebra k) ((dgPoints.algebra U).app _ c)) (op ⦋0⦌))
        ((evaluation U c).app (op ⦋0⦌) M.as.as.1)).trans (const_app_zero _ _)
    exact congrArg algebraOf h
  have h0 : Subsingleton (reducedComponents (valueTuple U M.as.as c).alg) := by
    rw [halg]
    infer_instance
  exact homologyVanishes_of_subsingleton_reducedComponents (h := h0) _ n

end CrystalPoint

end LanglandsTheory

end
