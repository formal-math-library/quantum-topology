/-
The overlap family at small vectors.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartConnection
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.SectionsComparison
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.UniversalSections

/-!
# The family of the universal connection at small vectors

Let `c` be a family of torsors on the de Rham overlap over a prestack under `[g/G]` that there is
the universal connection along the coordinate.  At the points of `[g/G]` over an algebra `A`
pushed to the values of the points of the overlap, the family is that of the torsors of the
universal connection, lifted by the coordinate.  Let `f : A → T` have a kernel of square zero.
Then it is a weak equivalence between the components reached by the points whose vector is killed
by `f`, as soon as these points are the points of the source there.

## Main definitions

* `LanglandsStatement.ProjectiveLine.connectionElements`
* `LanglandsStatement.ProjectiveLine.coordinateLift`

## Main results

* `LanglandsStatement.ProjectiveLine.areNaturallyEquivalentOver_pushedFamily`
* `LanglandsStatement.ProjectiveLine.exists_homotopy_pushedUniversal`
* `LanglandsStatement.ProjectiveLine.isWeakEquivalence_restrictFull_universalFamily`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial MonoidalCategory CartesianMonoidalCategory
open Opposite InfinityCat InfinityCat.CatTransfer InfinityCat.mappingFibration
open DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open DerivedGeometry.TorsorValues
open HigherCat (restrictFull liftFull reached)
open scoped TensorProduct

noncomputable section

namespace InfinityCat

variable {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D] (T : C ⥤ D)
  {F : D ⥤ Type u} {K : SSet.{u + 1}} (x : K ⟶ nerve C) (c : K ⟶ nerve F.Elements)

/-- The chain of elements of a chain of elements of the composite of a pair. -/
theorem nerveElementsOfPair_elementsPre
    (h : x ≫ nerveMap T = c ≫ nerveMap (CategoryOfElements.π F)) :
    nerveElementsOfPair T x c h ≫ nerveMap (elementsPre T F) = c := by
  ext n s
  exact chainOfPair_elementsPre T F (x.app n s) (c.app n s)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h n) s)

/-- The nerves of two functors, one after the other, are that of a functor equal to their
composite. -/
theorem nerveMap_comp_of_comp_eq {E : Type (u + 1)} [Category.{u} E] {S : D ⥤ E} {R : C ⥤ E}
    (h : T ⋙ S = R) : nerveMap T ≫ nerveMap S = nerveMap R :=
  congrArg nerveMap h

end InfinityCat

namespace DerivedGeometry.TorsorValues

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {K C : Type (u + 1)} [Category.{u} K] [Category.{u} C] {D : K ⥤ CommAlgCat.{u} k}
  {G : K × C ⥤ LocallyTrivialTorsor k H}
  (hG : G ⋙ LocallyTrivialTorsor.forget k H = CategoryTheory.Prod.fst K C ⋙ D)

/-- The family of sections at some of the parameters. -/
theorem nerveMap_ι_comp_curried (P : ObjectProperty C)
    (hP : ((𝟭 K).prod P.ι ⋙ G) ⋙ LocallyTrivialTorsor.forget k H =
      CategoryTheory.Prod.fst K P.FullSubcategory ⋙ D) :
    nerveMap P.ι ≫ nerveToAsSmall C ≫ nerveMap (curried hG) =
      nerveToAsSmall P.FullSubcategory ≫ nerveMap (curried hP) :=
  rfl

end DerivedGeometry.TorsorValues

namespace LanglandsStatement.ProjectiveLine

/-- A transformation over the identity of a diagram of algebras gives naturally equivalent maps
over animated algebras. -/
theorem areNaturallyEquivalentOver_of_natTrans {k : Type u} [CommRing k] {C D : Type (u + 1)}
    [Category.{u} C] [Category.{u} D] (p : D ⥤ CommAlgCat.{u} k)
    {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : SSet.leftFibrations W.hom)
    (ψ : Over.mk (nerveMap p ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ W) {F G : C ⥤ D}
    (α : F ⟶ G) {d : C ⥤ CommAlgCat.{u} k} (hF : F ⋙ p = d) (hG : G ⋙ p = d)
    (hα : Functor.whiskerRight α p = eqToHom (hF.trans hG.symm)) :
    AreNaturallyEquivalentOver W.hom (nerveMap F ≫ ψ.left) (nerveMap G ≫ ψ.left) := by
  have := animatedAlgebras.quasicategory k
  subst hF
  refine SSet.areNaturallyEquivalentOver_of_overHomotopy
    (T := Over.mk (nerveMap (F ⋙ p) ≫ animatedAlgebras.ofAlgebraFunctor k)) hW
    (nerveHomotopy α ≫ ψ.left)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ψ.left) (ι₀_nerveHomotopy α)))
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ψ.left) (ι₁_nerveHomotopy α))) ?_
  refine (Category.assoc _ _ _).trans ((congrArg (nerveHomotopy α ≫ ·) (Over.w ψ)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k) ?_).trans (Category.assoc _ _ _))
  refine (nerveHomotopy_comp_nerveMap_eq_whiskerRight α p).trans ?_
  rw [hα]
  clear hα
  generalize G ⋙ p = X at hG ⊢
  subst hG
  rw [eqToHom_refl]
  exact nerveHomotopy_id _

/-- A transformation after an isomorphism of functors, at an element moved from the first. -/
theorem app_map_of_iso {C : Type (u + 1)} [Category.{u} C] {P N : C ⥤ C} (e : P ≅ N)
    (F : C ⥤ Type u) {R : C ⥤ Type u} (θ : N ⋙ F ⟶ R) {B B' : C} (i : B ⟶ B')
    (p : F.obj (N.obj B)) :
    (Functor.whiskerRight e.hom F ≫ θ).app B' ((P ⋙ F).map i (F.map (e.inv.app B) p)) =
      R.map i (θ.app B p) := by
  refine (NatTrans.naturality_apply (Functor.whiskerRight e.hom F ≫ θ) i _).trans
    (congrArg (fun t ↦ R.map i (θ.app B t)) ?_)
  show F.map (e.hom.app B) (F.map (e.inv.app B) p) = p
  rw [← Functor.map_comp_apply, e.inv_hom_id_app, Functor.map_id_apply]

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] algebraRatOf

/-- The points of the overlap. -/
abbrev overlapPoints : CommAlgCat.{u} k ⥤ Type u :=
  pointsFunctorOf k (pullback (chartIncl k 0) (chartIncl k 1))

variable {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k} (e : Ψ ≅ CommAlgCat.nilradicalReduction k)
  (hΨ : animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.reducedPiZero k = nerveMap Ψ)
  {A : CommAlgCat.{u} k} {T : Type u} [CommRing T] [Algebra k T] (f : A →ₐ[k] T)

/-- The unit of a point of the overlap over a reduced algebra. -/
abbrev overlapUnitOf : Ψ ⋙ overlapPoints (k := k) ⟶ reducedUnitsFunctor k :=
  Functor.whiskerRight e.hom (overlapPoints (k := k)) ≫ overlapUnit k

variable (H A) in
/-- The vector and the point of the overlap of a pushed point over `A`. -/
def connectionElements : (puncturedFinitePoints (k := k)).FullSubcategory ×
    ActedFunctor.PointsOver (adjointActedFunctor k H) A ⥤
    ((ActedFunctor.QuotientPoint.forget (adjointActedFunctor k H) ⋙ Ψ) ⋙
      overlapPoints (k := k)).Elements where
  obj p := ⟨(ActedFunctor.PointsOver.push (adjointActedFunctor k H)
      (chartArrow (isReducedCoordinate_overlap k) e A)).obj p,
    ((valuedPoints (isReducedCoordinate_overlap k) e A).obj p.1).2⟩
  map g := CategoryOfElements.homMk ⟨_, _⟩ ⟨_, _⟩
    ((ActedFunctor.PointsOver.push (adjointActedFunctor k H)
      (chartArrow (isReducedCoordinate_overlap k) e A)).map g)
    ((valuedPoints (isReducedCoordinate_overlap k) e A).map g.1).2
  map_id p := Subtype.ext ((ActedFunctor.PointsOver.push (adjointActedFunctor k H)
    (chartArrow (isReducedCoordinate_overlap k) e A)).map_id p)
  map_comp g g' := Subtype.ext ((ActedFunctor.PointsOver.push (adjointActedFunctor k H)
    (chartArrow (isReducedCoordinate_overlap k) e A)).map_comp g g')

omit [CharZero k] in
/-- The unit of a pushed point over `A` is the class of the coordinate. -/
theorem unitPart_connectionElements
    (p : (puncturedFinitePoints (k := k)).FullSubcategory ×
      ActedFunctor.PointsOver (adjointActedFunctor k H) A) :
    (unitPart ((connectionPoints (overlapUnitOf e)).obj ((connectionElements H e A).obj p))).val =
      Ideal.Quotient.mk (nilradical (A ⊗[k] p.1.obj.alg)) ((1 : A) ⊗ₜ[k] p.1.obj.pt) := by
  let z := p.1
  let i : z.obj.alg ⟶ CommAlgCat.of k (A ⊗[k] z.obj.alg) :=
    CommAlgCat.ofHom Algebra.TensorProduct.includeRight
  have h := app_map_of_iso e (overlapPoints (k := k)) (overlapUnit k) i
    (reducedPoint (isReducedCoordinate_overlap k) z)
  refine (congrArg Units.val h).trans ((congrArg (reducedMap k i)
    (reducedPoint_spec (isReducedCoordinate_overlap k) z)).trans ?_)
  rfl

omit [CharZero k] in
/-- A lift of the same reduced unit differs from the chosen one by a nilpotent. -/
theorem isNilpotent_sub_liftPoint (a : ActedFunctor.QuotientPoint (connectionDomain k H))
    (t : (a.base : Type u)ˣ)
    (h : Ideal.Quotient.mk (nilradical (a.base : Type u)) (t : a.base) = (unitPart a).val) :
    IsNilpotent ((t : a.base) - Units.val (α := (a.base : Type u)) (liftPoint a).lift) :=
  mem_nilradical.1 ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1
    (h.trans (Classical.choose_spec (exists_lift_unit a.base (unitPart a))).symm))

variable (H A) in
/-- **The chosen lifts and the coordinate differ by nilpotents**, as a transformation. -/
def coordinateLift :
    connectionElements H e A ⋙ connectionPoints (overlapUnitOf e) ⋙ liftFunctor k H ⟶
      pushedLifted e where
  app p :=
    { point :=
        { base := 𝟙 _
          elem := 1
          act_map := (conjugateByConstant_one k H _ _).trans
            ((lieAlgebraFunctor k H).map_id_apply _ _) }
      lift := isNilpotent_sub_liftPoint
        ((connectionPoints (overlapUnitOf e)).obj ((connectionElements H e A).obj p))
        (coordinateUnit p.1) (unitPart_connectionElements e p).symm }
  naturality {p q} g := by
    show LiftedPoint.Hom.mk _ _ = LiftedPoint.Hom.mk _ _
    congr 1
    refine ActedFunctor.QuotientPoint.Hom.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
    let P := ActedFunctor.PointsOver.push (adjointActedFunctor k H)
      (chartArrow (isReducedCoordinate_overlap k) e A)
    let m := P.map g
    let x : (affineGroupFunctor k H).obj (P.obj q).base := m.elem
    show 1 * (affineGroupFunctor k H).map (𝟙 (P.obj q).base) x =
      x * (affineGroupFunctor k H).map m.base 1
    rw [map_one, one_mul, mul_one, (affineGroupFunctor k H).map_id]
    rfl

variable (H A) in
/-- The torsors of the universal connection at all pushed points over `A`. -/
abbrev pushedTorsors : (puncturedFinitePoints (k := k)).FullSubcategory ×
    ActedFunctor.PointsOver (adjointActedFunctor k H) A ⥤ LocallyTrivialTorsor k H :=
  pushedLifted e ⋙ universalConnection k H ⋙ torsorClassifyingFunctor k H

/-- They lie over the values. -/
theorem pushedTorsors_forget :
    pushedTorsors H e A ⋙ LocallyTrivialTorsor.forget k H =
      CategoryTheory.Prod.fst _ _ ⋙ chartValues (isReducedCoordinate_overlap k) e A :=
  rfl

/-- The family of sections at small vectors is that at all points. -/
theorem nerveMap_comp_curried_pushedTorsors :
    nerveMap (smallVectorsIncl H f) ≫
        nerveToAsSmall (ActedFunctor.PointsOver (adjointActedFunctor k H) A) ≫
          nerveMap (curried (pushedTorsors_forget (H := H) e)) =
      nerveToAsSmall (SmallVectors H f) ≫
        nerveMap (curried (universalTorsors_forget (H := H) e f)) :=
  nerveMap_ι_comp_curried _ _ _

/-- **At the pushed points the family is that of the torsors of the universal connection.** -/
theorem areNaturallyEquivalentOver_pushedFamily {BG Q : Prestack k}
    {η : classifyingPoints k H ⟶ BG.obj} {η' : (adjointQuotient k H).animatedPoints ⟶ Q.obj}
    {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
    (hψη : AreNaturallyEquivalentOver BG.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (c : Q.obj ⟶ mappingFibration
      (ClassicalPrestack.ofFunctor (overlapPoints (k := k))).deRham.obj BG.obj)
    (hc : AreNaturallyEquivalentOver BG.obj.hom (uncurry (η' ≫ c)).left
      (chartConnection (overlapUnitOf e) hΨ ≫ η).left) :
    AreNaturallyEquivalentOver BG.obj.hom
      (pushedFamily (isReducedCoordinate_overlap k) e hΨ A (adjointActedFunctor k H) η' c)
      (nerveMap (pushedTorsors H e A) ≫ ψ.left) := by
  have := animatedAlgebras.quasicategory k
  have hBG := BG.property.isCoCartesianFibration
  let hcO := isReducedCoordinate_overlap k
  let F := overlapPoints (k := k)
  let T₀ := ActedFunctor.QuotientPoint.forget (adjointActedFunctor k H) ⋙ Ψ
  let G := connectionElements H e A
  let L := pullback.lift (f := (adjointQuotient k H).animatedPoints.hom)
    (g := (ClassicalPrestack.ofFunctor F).deRham.obj.hom)
    (nerveMap (ActedFunctor.PointsOver.push (adjointActedFunctor k H) (chartArrow hcO e A)))
    (nerveMap (CategoryTheory.Prod.fst (puncturedFinitePoints (k := k)).FullSubcategory
      (ActedFunctor.PointsOver (adjointActedFunctor k H) A) ⋙ valuedPoints hcO e A) ≫
        elementPoints hΨ)
    (valuedPoints_elementPoints_hom hcO e hΨ A (adjointActedFunctor k H)).symm
  -- the pairs of vectors and elements of the pushed points
  let x := pullback.fst (adjointQuotient k H).animatedPoints.hom
    (ClassicalPrestack.ofFunctor F).deRham.obj.hom
  let c₀ := pullback.snd (adjointQuotient k H).animatedPoints.hom
    (ClassicalPrestack.ofFunctor F).deRham.obj.hom ≫ deRhamPoints (ClassicalPrestack.ofFunctor F)
  have hG : L ≫ nerveElementsOfPair T₀ x c₀ (chartConnection_condition hΨ) = nerveMap G := by
    refine (isPullback_nerveMap_elementsPre T₀ F).hom_ext ?_ ?_
    · refine ((Category.assoc _ _ _).trans
        (congrArg (L ≫ ·) (nerveElementsOfPair_elementsPre T₀ x c₀ _))).trans ?_
      refine ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ deRhamPoints (ClassicalPrestack.ofFunctor F))
          (pullback.lift_snd _ _ _)).trans ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) ((SSet.Subcomplex.lift_ι_assoc _ (range_elementPoints_le hΨ) _).trans
              (lift_fst _ _)))))).trans ?_
      exact (nerveMap_comp_of_comp_eq _ rfl).trans (nerveMap_comp_of_comp_eq G (by exact rfl)).symm
    · exact ((Category.assoc _ _ _).trans ((congrArg (L ≫ ·)
        (nerveElementsOfPair_π T₀ x c₀ _)).trans (pullback.lift_fst _ _ _))).trans
          (nerveMap_comp_of_comp_eq G (by exact rfl)).symm
  -- the family is the chosen universal connection
  let M := G ⋙ connectionPoints (overlapUnitOf e) ⋙ (connectionMap k H).toFunctor
  have h₁ : AreNaturallyEquivalentOver BG.obj.hom
      (pushedFamily hcO e hΨ A (adjointActedFunctor k H) η' c) (nerveMap M ≫ η.left) := by
    have h := areNaturallyEquivalentOver_comp_left L hc
    refine (congrArg (AreNaturallyEquivalentOver BG.obj.hom _) ?_).mp h
    refine (congrArg (L ≫ ·) (Over.comp_left _ _ _ _ _)).trans ?_
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ η.left) ?_)
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ nerveMap (connectionPoints (overlapUnitOf e) ⋙
      (connectionMap k H).toFunctor)) hG).trans (nerveMap_comp_of_comp_eq G rfl)
  -- through the torsors
  have h₂ : AreNaturallyEquivalentOver BG.obj.hom (nerveMap M ≫ η.left)
      (nerveMap (M ⋙ torsorClassifyingFunctor k H) ≫ ψ.left) := by
    refine areNaturallyEquivalentOver_symm hBG ?_
    have h := areNaturallyEquivalentOver_comp_left (nerveMap M) hψη
    rw [Over.comp_left] at h
    exact (congrArg (fun t ↦ AreNaturallyEquivalentOver BG.obj.hom t (nerveMap M ≫ η.left))
      (Category.assoc (nerveMap M) (nerveMap (torsorClassifyingFunctor k H)) ψ.left).symm).mp h
  -- with the coordinate as lift
  refine areNaturallyEquivalentOver_trans hBG h₁ (areNaturallyEquivalentOver_trans hBG h₂ ?_)
  exact areNaturallyEquivalentOver_of_natTrans (LocallyTrivialTorsor.forget k H) BG.property ψ
    (Functor.whiskerRight (coordinateLift H e A)
      (universalConnection k H ⋙ torsorClassifyingFunctor k H))
    (d := CategoryTheory.Prod.fst (puncturedFinitePoints (k := k)).FullSubcategory
      (ActedFunctor.PointsOver (adjointActedFunctor k H) A) ⋙ chartValues hcO e A) rfl rfl
    (NatTrans.ext (funext fun p ↦ by rw [eqToHom_app]; rfl))

/-- **The family at the pushed points as a map to the sections over the values.** On the small
vectors this map is the family of sections of their torsors. -/
theorem exists_homotopy_pushedUniversal {BG Q : Prestack k}
    {η : classifyingPoints k H ⟶ BG.obj} {η' : (adjointQuotient k H).animatedPoints ⟶ Q.obj}
    {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
    (hψη : AreNaturallyEquivalentOver BG.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (c : Q.obj ⟶ mappingFibration
      (ClassicalPrestack.ofFunctor (overlapPoints (k := k))).deRham.obj BG.obj)
    (hc : AreNaturallyEquivalentOver BG.obj.hom (uncurry (η' ≫ c)).left
      (chartConnection (overlapUnitOf e) hΨ ≫ η).left)
    (A : CommAlgCat.{u} k) :
    ∃ (h : nerve (ActedFunctor.PointsOver (adjointActedFunctor k H) A) ⟶
        mapOver (nerveMap (chartValues (isReducedCoordinate_overlap k) e A) ≫
          animatedAlgebras.ofAlgebraFunctor k) BG.obj.hom)
      (K : nerve ((puncturedFinitePoints (k := k)).FullSubcategory ×
        ActedFunctor.PointsOver (adjointActedFunctor k H) A) ⊗ Δ[1] ⟶ BG.obj.left),
      SSet.ι₀ ≫ K =
          pushedFamily (isReducedCoordinate_overlap k) e hΨ A (adjointActedFunctor k H) η' c ∧
        SSet.ι₁ ≫ K = (nerveProdIso (puncturedFinitePoints (k := k)).FullSubcategory
            (ActedFunctor.PointsOver (adjointActedFunctor k H) A)).hom ≫
          (nerve (puncturedFinitePoints (k := k)).FullSubcategory ◁ h) ≫
            mapOver.ev _ BG.obj.hom ∧
        K ≫ BG.obj.hom = fst _ _ ≫
          nerveMap (ActedFunctor.PointsOver.push (adjointActedFunctor k H)
              (chartArrow (isReducedCoordinate_overlap k) e A) ⋙
            ActedFunctor.QuotientPoint.forget (adjointActedFunctor k H)) ≫
              animatedAlgebras.ofAlgebraFunctor k ∧
        ∀ {T : Type u} [CommRing T] [Algebra k T] (f : A →ₐ[k] T),
          nerveMap (smallVectorsIncl H f) ≫ h =
            nerveToAsSmall (SmallVectors H f) ≫
              nerveMap (curried (universalTorsors_forget (H := H) e f)) ≫
                toMapOver (chartValues (isReducedCoordinate_overlap k) e A) ψ := by
  have := animatedAlgebras.quasicategory k
  let D := chartValues (isReducedCoordinate_overlap k) e A
  let hP := pushedTorsors_forget (H := H) (A := A) e
  obtain ⟨-, K, hK₀, hK₁, hK, -⟩ := areNaturallyEquivalentOver_pushedFamily (A := A) e hΨ hψη c hc
  refine ⟨nerveToAsSmall (ActedFunctor.PointsOver (adjointActedFunctor k H) A) ≫
    nerveMap (curried hP) ≫ toMapOver D ψ, K, hK₀,
    hK₁.trans (whiskerLeft_curried_toMapOver_ev hP ψ).symm,
    hK.trans (congrArg (fst _ _ ≫ ·) ?_), fun {T} _ _ f ↦ ?_⟩
  · refine (((Category.assoc _ _ _).trans ((congrArg (SSet.ι₁ ≫ ·) hK).trans
      (SSet.ι₁_fst_assoc _ _))).symm.trans
        ((congrArg (· ≫ BG.obj.hom) hK₁).trans ((Category.assoc _ _ _).trans
          (congrArg (nerveMap (pushedTorsors H e A) ≫ ·) (Over.w ψ))))).trans ?_
    rfl
  · exact (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ toMapOver D ψ) ((Category.assoc _ _ _).trans
        (nerveMap_comp_curried_pushedTorsors (H := H) e f))).trans (Category.assoc _ _ _)))

/-- **The family at small vectors.** When `f` has a kernel of square zero and the small vectors
are the points of the source that they reach, the family is a weak equivalence on these
components. -/
theorem isWeakEquivalence_restrictFull_universalFamily {BG Q : Prestack k}
    {η : classifyingPoints k H ⟶ BG.obj} (η' : (adjointQuotient k H).animatedPoints ⟶ Q.obj)
    {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (hψη : AreNaturallyEquivalentOver BG.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (c : Q.obj ⟶ mappingFibration
      (ClassicalPrestack.ofFunctor (overlapPoints (k := k))).deRham.obj BG.obj)
    (hc : AreNaturallyEquivalentOver BG.obj.hom (uncurry (η' ≫ c)).left
      (chartConnection (overlapUnitOf e) hΨ ≫ η).left)
    (hps : HigherCat.IsWeakEquivalence
      (pushedSections (isReducedCoordinate_overlap k) e A hΨ BG.obj))
    (hf : ∀ x y, f x = 0 → f y = 0 → x * y = 0)
    (hg : HigherCat.IsWeakEquivalence
      (liftFull (nerveMap (smallVectorsIncl H f) ≫ pointsFamily A (adjointActedFunctor k H) η')
        (HigherCat.app_mem_reached _))) :
    HigherCat.IsWeakEquivalence (restrictFull (SSet.overFibreMap c _)
      (HigherCat.app_mem_reached_comp
        (nerveMap (smallVectorsIncl H f) ≫ pointsFamily A (adjointActedFunctor k H) η')
        (SSet.overFibreMap c
          ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A))))) := by
  have := animatedAlgebras.quasicategory k
  have := full_curried_universal (H := H) e hf
  have := faithful_curried_universal (H := H) (f := f) e
  let hcO := isReducedCoordinate_overlap k
  let D := chartValues hcO e A
  let hG := universalTorsors_forget (H := H) e f
  obtain ⟨h, K, hK₀, hK₁, hK, hι⟩ := exists_homotopy_pushedUniversal e hΨ hψη c hc A
  refine isWeakEquivalence_restrictFull_overFibreMap_comp hcO e hΨ A (adjointActedFunctor k H) η' c
    Q.property BG.property (leftFibrations_hom BG.property) hps (h := h) K hK₀ hK₁ hK
    (nerveMap (smallVectorsIncl H f)) hg ?_
  have := BG.property.kanComplex_mapOver (nerveMap D ≫ animatedAlgebras.ofAlgebraFunctor k)
  let _ : Groupoid.{u + 1} (Sections H (chartValues hcO e A)) :=
    Groupoid.ofIsIso fun g ↦ isIso_sections_hom g
  have key : ∀ m, m = nerveMap (smallVectorsIncl H f) ≫ h →
      HigherCat.IsWeakEquivalence (liftFull m (HigherCat.app_mem_reached m)) →
      HigherCat.IsWeakEquivalence (liftFull (nerveMap (smallVectorsIncl H f) ≫ h)
        (HigherCat.app_mem_reached _)) := by
    rintro _ rfl h
    exact h
  exact key _ (hι f).symm
    (HigherCat.isWeakEquivalence_liftFull_isIso_comp (nerveToAsSmall (SmallVectors H f))
      (HigherCat.isWeakEquivalence_liftFull_reached_nerveMap_comp (curried hG)
        (isWeakEquivalence_toMapOver D ψ hψ)))

end LanglandsStatement.ProjectiveLine

end
