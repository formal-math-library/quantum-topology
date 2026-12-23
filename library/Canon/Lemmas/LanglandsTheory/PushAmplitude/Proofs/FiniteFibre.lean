import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal
import Canon.Lemmas.DerivedGeometry.IndProper.StrictSquares
import Canon.Lemmas.InfinityCat.DiscreteTargetEquivalence
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FieldEdges
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FiniteFibreDetect
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FiniteFibrePoints
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Pushing crystals supported on finitely many points of each fibre

Let a map of schemes over a field be universally left adjointable on de Rham prestacks, and let a
locally closed subset of the source meet each geometric fibre in finitely many closed points.  The
push of a crystal bounded at field points and without values at those outside the subset is bounded
in the same degree: at a field point it is read on the geometric fibre, where the subset is
finitely many rational points, that is sections, and then descends from the algebraic closure.

## Main results

* `LanglandsTheory.isKeptUniversal_schemeDeRham`: base change of pushes along cartesian squares;
* `LanglandsTheory.fieldBound_geometricPoint`: the bound at a geometric point;
* `LanglandsTheory.fieldBound_push_of_finite_fibres`: the bound.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry
  InfinityCat CommDGAlgCat ReducedPoints

noncomputable section

namespace LanglandsTheory

open DerivedGeometry.Prestack DerivedGeometry.ClosedSupport

variable {k : Type u}

/-- Maps of de Rham prestacks of functors of points are left fibrations on points. -/
theorem leftFibrations_functorDeRham_map [CommRing k] {G K : CommAlgCat.{u} k ⥤ Type u}
    (f : G ⟶ K) : SSet.leftFibrations ((functorDeRham k).map f).hom.left :=
  (isDiscreteLeftFibration_functorDeRham K).leftFibrations_of_comp
    (Over.w ((functorDeRham k).map f).hom) ((functorDeRham k).obj G).property

/-- Along a map of functors of points a dg point lifts with its element. -/
theorem exists_dgPoint_over [CommRing k] {H G : CommAlgCat.{u} k ⥤ Type u} (α : H ⟶ G)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {p : (dgPoints ((functorDeRham k).obj G) : SSet.{u + 1}) _⦋0⦌}
    (hp : (dgPoints.algebra ((functorDeRham k).obj G)).app _ p = algebraVertex R)
    {b : G.obj (reducedComponents R)} (hb : HasElementUnder (𝟙 _) p b)
    (g : H.obj (reducedComponents R)) (hg : α.app _ g = b) :
    ∃ z, (dgPoints.algebra ((functorDeRham k).obj H)).app _ z = algebraVertex R ∧
      (dgPointsMap ((functorDeRham k).map α)).app _ z = p := by
  obtain ⟨z, hz, hza⟩ := Types.exists_of_isPullback
    ((ClassicalPrestack.isPullback_classicalPoints (ClassicalPrestack.ofFunctor H)).map
      ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))
    (show (ClassicalPrestack.ofFunctor H).points _⦋0⦌ from nerveEquiv.symm (H.elementsMk _ g))
    (algebraVertex R)
    (show (ClassicalPrestack.ofFunctor H).pointsProjection.app (op ⦋0⦌)
        (nerveEquiv.symm (H.elementsMk _ g) :
          (nerve (ClassicalPrestack.ofFunctor H).obj) _⦋0⦌) =
      (ClosedSupport.dgReducedPiZero k).app (op ⦋0⦌) (algebraVertex R) from
      ComposableArrows.ext₀ rfl)
  refine ⟨z, hza, (Types.isPullback_iff _ _ _ _).1
    ((ClassicalPrestack.isPullback_classicalPoints (ClassicalPrestack.ofFunctor G)).map
      ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))) |>.2.1 _ _ ⟨?_, ?_⟩⟩
  · refine Eq.trans ?_ hb.symm
    refine (congrArg (fun v => (nerveMap (CategoryOfElements.map α)).app (op ⦋0⦌) v) hz).trans ?_
    exact ComposableArrows.ext₀ (congrArg (G.elementsMk _) hg)
  · exact ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (dgPointsMap_algebra ((functorDeRham k).map α)) (op ⦋0⦌)) z).trans hza).trans hp.symm

variable [Field k] [CharZero k]

/-- **Base change of pushes**: a universal arrow of a universally left adjointable map stays
universal along a cartesian square of schemes. -/
theorem isKeptUniversal_schemeDeRham {X Y Z B : Over (Spec (CommRingCat.of k))} {a : Z ⟶ X}
    {b : Z ⟶ B} {q : X ⟶ Y} {y : B ⟶ Y} (sq : IsPullback a b q y)
    (hq : IsUniversallyLeftAdjointable ((schemeDeRham k).map q))
    {M : qcohHo.obj (op ((schemeDeRham k).obj X))} {N : qcohHo.obj (op ((schemeDeRham k).obj Y))}
    {η : M ⟶ (sheafPullback ((schemeDeRham k).map q)).obj N}
    (hη : (sheafPullback ((schemeDeRham k).map q)).IsUniversalArrowTo η) :
    IsKeptUniversal (show (schemeDeRham k).map a ≫ (schemeDeRham k).map q =
      (schemeDeRham k).map b ≫ (schemeDeRham k).map y by
        rw [← Functor.map_comp, ← Functor.map_comp, sq.w]) η := by
  have := quasicategory_dgAlgebra k
  have hfam := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hfam.1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  exact (hq.isLeftAdjointableAt_field (𝟙 _)).isKeptUniversal_of_isPullback
    (leftFibrations_functorDeRham_map _)
    (isPullback_functorDeRham (Scheme.isPullback_schemePoints sq)) _ hη

/-- **The push at a geometric point keeps the bound.** -/
theorem fieldBound_geometricPoint {X Y : Over (Spec (CommRingCat.of k))} (q : X ⟶ Y)
    [LocallyOfFiniteType X.hom] [IsSeparated q.left] [LocallyOfFiniteType q.left]
    [QuasiCompact q.left] (hq : IsUniversallyLeftAdjointable ((schemeDeRham k).map q))
    {U : Set X.left} (hU : IsLocallyClosed U) {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
    (y : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ Y)
    (hfin : (pullback.fst q.left y.left ⁻¹' U).Finite)
    (hclosed : ∀ z ∈ pullback.fst q.left y.left ⁻¹' U, IsClosed {z})
    {m : ℤ} {C : qcohHo.obj (op ((schemeDeRham k).obj X))}
    (hC : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (p : (dgPoints (ClassicalPrestack.deRham (ClassicalPrestack.ofFunctor
        ((Scheme.schemePoints (CommRingCat.of k)).obj X))) : SSet.{u + 1}) _⦋0⦌),
      (dgPoints.algebra _).app _ p = algebraVertex R → IsFieldAlgebra R →
        pointRange (ClassicalPrestack.classicalPointAt p) ⊆ Uᶜ →
          ∀ n a, ((valueTuple _ C.as.as p).obj a).toDGModule.HomologyVanishes n)
    (hm : fieldBound ((schemeDeRham k).obj X) m C)
    {N : qcohHo.obj (op ((schemeDeRham k).obj Y))}
    {η : C ⟶ (sheafPullback ((schemeDeRham k).map q)).obj N}
    (hη : (sheafPullback ((schemeDeRham k).map q)).IsUniversalArrowTo η) :
    fieldBound ((schemeDeRham k).obj _) m
      ((sheafPullback ((schemeDeRham k).map y)).obj N) := by
  have := quasicategory_dgAlgebra k
  have hfam := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hfam.1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  let B := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))
  have : AlgebraicGeometry.IsNoetherian B.left :=
    inferInstanceAs (AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of K)))
  let Z : Over (Spec (CommRingCat.of k)) := Over.mk (pullback.snd q.left y.left ≫ B.hom)
  let a : Z ⟶ X := Over.homMk (pullback.fst q.left y.left) (by
    show pullback.fst q.left y.left ≫ X.hom = pullback.snd q.left y.left ≫ B.hom
    rw [← Over.w q, ← Over.w y, pullback.condition_assoc])
  let b : Z ⟶ B := Over.homMk (pullback.snd q.left y.left) rfl
  have sq : IsPullback a b q y := IsPullback.of_map (Over.forget _)
    (Over.OverMorphism.ext pullback.condition) (IsPullback.of_hasPullback q.left y.left)
  have : IsSeparated b.left := inferInstanceAs (IsSeparated (pullback.snd q.left y.left))
  have : LocallyOfFiniteType b.left :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd q.left y.left))
  have : QuasiCompact b.left := inferInstanceAs (QuasiCompact (pullback.snd q.left y.left))
  -- the rational points over the subset, as sections
  let : Fintype ↥(pullback.fst q.left y.left ⁻¹' U) := hfin.fintype
  let e := (Fintype.equivFin ↥(pullback.fst q.left y.left ⁻¹' U)).symm
  have hLFT : LocallyOfFiniteType
      (show Z.left ⟶ Spec (CommRingCat.of K) from b.left) := ‹LocallyOfFiniteType b.left›
  let x : Fin _ → (B ⟶ Z) := fun i =>
    Over.homMk (pointOfClosedPoint (show Z.left ⟶ Spec (CommRingCat.of K) from b.left) (e i).1
      (hclosed _ (e i).2)) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ B.hom) (pointOfClosedPoint_comp _ _ _)).trans (Category.id_comp _)))
  have hx : ∀ i, x i ≫ b = 𝟙 B := fun i => Over.OverMorphism.ext
    (pointOfClosedPoint_comp _ _ _)
  refine fieldBound_push_of_schemeSections b (fun M => ?_) x hx
    (fieldBound_sheafPullback ((schemeDeRham k).map a) hm) (fun p hp n => ?_) _
    (isKeptUniversal_schemeDeRham sq hq hη)
  · obtain ⟨N, η, hη, -⟩ := (hq.functorDeRham_of_isPullback
      (Scheme.isPullback_schemePoints sq)).exists_isKeptUniversal (isEquivalence_toAnimated k) M
    exact ⟨N, η, hη⟩
  · refine forall_homologyVanishes_pullback ((schemeDeRham k).map a) C.as.as p n
      (forall_homologyVanishes_of_outside hU C.as.as hC ?_ n)
    rintro _ ⟨w, rfl⟩ hw
    obtain ⟨i, hi⟩ := e.surjective ⟨((ClassicalPrestack.classicalPointAt p).2 : _ ⟶ Z).left w, hw⟩
    exact hp i ⟨w, rfl⟩ ⟨IsLocalRing.closedPoint K,
      (pointOfClosedPoint_apply _ _ _ _).trans (congrArg Subtype.val hi)⟩

omit [CharZero k] in
/-- A dg point over an algebra with reduced components `A` is the image of one of an object whose
points in `A` give all points in `A`. -/
theorem exists_dgPoint_over_iso {C : Type*} [Category* C] (Φ : C ⥤ CommAlgCat.{u} k ⥤ Type u)
    {B Y : C} {A : CommAlgCat.{u} k}
    (hA : ∀ v : (Φ.obj Y).obj A, ∃ (y : B ⟶ Y) (u : (Φ.obj B).obj A), (Φ.map y).app A u = v)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (ε : A ≅ reducedComponents R)
    {p : (dgPoints ((Φ ⋙ functorDeRham k).obj Y) : SSet.{u + 1}) _⦋0⦌}
    (hp : (dgPoints.algebra ((Φ ⋙ functorDeRham k).obj Y)).app _ p = algebraVertex R) :
    ∃ (y : B ⟶ Y) (z : _),
      (dgPoints.algebra ((Φ ⋙ functorDeRham k).obj B)).app _ z = algebraVertex R ∧
        (dgPointsMap ((Φ ⋙ functorDeRham k).map y)).app _ z = p := by
  obtain ⟨b, hb⟩ := Prestack.exists_hasElementUnder (G := Φ.obj Y) (𝟙 _) hp
  obtain ⟨y, v, hy⟩ := hA ((Φ.obj Y).map ε.inv b)
  refine ⟨y, exists_dgPoint_over (Φ.map y) hp hb ((Φ.obj B).map ε.hom v) ?_⟩
  rw [NatTrans.naturality_apply, hy, ← Functor.map_comp_apply, ε.inv_hom_id,
    Functor.map_id_apply]

omit [CharZero k] in
/-- A dg point over an algebra with reduced components `A` is the image of one of `Spec A`. -/
theorem exists_schemePoint_over {Y : Over (Spec (CommRingCat.of k))} {A : CommAlgCat.{u} k}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (ε : A ≅ reducedComponents R)
    {p : (dgPoints ((schemeDeRham k).obj Y) : SSet.{u + 1}) _⦋0⦌}
    (hp : (dgPoints.algebra ((schemeDeRham k).obj Y)).app _ p = algebraVertex R) :
    ∃ (y : (algSpec (CommRingCat.of k)).obj (op A) ⟶ Y) (z : _),
      (dgPoints.algebra ((schemeDeRham k).obj _)).app _ z = algebraVertex R ∧
        (dgPointsMap ((schemeDeRham k).map y)).app _ z = p :=
  exists_dgPoint_over_iso (k := k) (Scheme.schemePoints (CommRingCat.of k))
    (fun v => ⟨v, 𝟙 _, Category.id_comp v⟩) ε hp

/-- **A push keeps bounds for crystals supported on finitely many points of each fibre.**  Let the
locally closed subset `U` meet every geometric fibre of `q` in finitely many closed points.  The
push of a crystal bounded by `m` at field points and without values at those outside `U` is
bounded by `m`. -/
theorem fieldBound_push_of_finite_fibres {X Y : Over (Spec (CommRingCat.of k))} (q : X ⟶ Y)
    [LocallyOfFiniteType X.hom] [IsSeparated q.left] [LocallyOfFiniteType q.left]
    [QuasiCompact q.left] (hq : IsUniversallyLeftAdjointable ((schemeDeRham k).map q))
    {U : Set X.left} (hU : IsLocallyClosed U)
    (hfin : ∀ (K : Type u) [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ Y.left),
      (pullback.fst q.left y ⁻¹' U).Finite ∧
        ∀ z ∈ pullback.fst q.left y ⁻¹' U, IsClosed {z})
    {m : ℤ} {C : qcohHo.obj (op ((schemeDeRham k).obj X))}
    (hC : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (p : (dgPoints (ClassicalPrestack.deRham (ClassicalPrestack.ofFunctor
        ((Scheme.schemePoints (CommRingCat.of k)).obj X))) : SSet.{u + 1}) _⦋0⦌),
      (dgPoints.algebra _).app _ p = algebraVertex R → IsFieldAlgebra R →
        pointRange (ClassicalPrestack.classicalPointAt p) ⊆ Uᶜ →
          ∀ n a, ((valueTuple _ C.as.as p).obj a).toDGModule.HomologyVanishes n)
    (hm : fieldBound ((schemeDeRham k).obj X) m C)
    {N : qcohHo.obj (op ((schemeDeRham k).obj Y))}
    {η : C ⟶ (sheafPullback ((schemeDeRham k).map q)).obj N}
    (hη : (sheafPullback ((schemeDeRham k).map q)).IsUniversalArrowTo η) :
    fieldBound ((schemeDeRham k).obj Y) m N := by
  obtain ⟨F, rfl⟩ : ∃ F : (QCoh ((schemeDeRham k).obj Y) : SSet.{u + 1}) _⦋0⦌,
      (SSet.hoObj F : SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj Y) : SSet.{u + 1})) = N :=
    SSet.Truncated.HomotopyCategory.mk_surjective N
  refine (fieldBound_hoObj_iff F).2 fun R p hp hR n hn => ?_
  let G := (Scheme.schemePoints (CommRingCat.of k)).obj Y
  let W := ClassicalPrestack.ofFunctor G
  change (dgPoints.algebra W.deRham).app _ p = algebraVertex R at hp
  let _ : Field R.1.zeroHomology := hR.1.toField
  let K := AlgebraicClosure R.1.zeroHomology
  obtain ⟨f, -⟩ := exists_map_resolvedAlgebra R
    (IsScalarTower.toAlgHom k R.1.zeroHomology K)
  let F' := resolvedAlgebra (ofAlgebra k K)
  have hF' : IsFieldAlgebra F' := isFieldAlgebra_resolvedAlgebra K
  obtain ⟨e, he, hea⟩ := Prestack.exists_edge_of_algebraEdge (S := F') f hp
  let p' := (dgPoints W.deRham : SSet.{u + 1}).δ 0 e
  have hp' : (dgPoints.algebra W.deRham).app _ p' = algebraVertex F' := by
    rw [SSet.δ_naturality_apply, hea]
    exact (algebraEdge f).tgt_eq
  refine (forall_homologyVanishes_iff_of_fieldEdge F (SSet.Edge.mk e he rfl) hp hp' hR hF' n).2 ?_
  obtain ⟨ε, -⟩ := exists_resolution_reducedComponents (CommAlgCat.of k K)
  obtain ⟨y, z, hza, hzy⟩ :=
    exists_schemePoint_over (A := CommAlgCat.of k K) (R := F') ε hp'
  have hgeo := fieldBound_geometricPoint q hq hU y (hfin K y.left).1 (hfin K y.left).2 hC hm hη
  have hv := (fieldBound_hoObj_iff _).1
    (show fieldBound ((schemeDeRham k).obj _) m
      (SSet.hoObj ((underlyingPullback ((schemeDeRham k).map y)).app _ F)) from hgeo)
    F' z hza hF' n hn
  rw [valueTuple_pullback ((schemeDeRham k).map y) F z, hzy] at hv
  exact hv

end LanglandsTheory

end
