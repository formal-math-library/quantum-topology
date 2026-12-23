import Canon.Lemmas.LanglandsTheory.RepresentationObject.RationalTuples

/-!
# The line translating itself twists different points differently

The additive group of the line acts on the de Rham prestack of the line by translation.  For the
identity as local system a bundle given by a polynomial `P` is twisted to the one given by
`P + X`, so over a tuple `(a₀, …, aₙ)` the value `P (aᵢ)` at the label `i` becomes `P (aᵢ) + aᵢ`.

## Main results

* `LanglandsTheory.TwistLine.neighbourhoodRestriction_representationTwist`: restrictions twist to
  restrictions.
* `LanglandsTheory.TwistLine.rationalVertex_representationTwist`: the value at each label moves by
  the point there.
* `LanglandsTheory.TwistLine.representationTwist_separates`: equal values at distinct points of the
  line become different.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement Polynomial
open RepresentationPointsFixtures (line)
open LanglandsTheory.RepresentationObject

noncomputable section

namespace LanglandsTheory.TwistLine

variable {k : Type u} [Field k]

section Restriction

variable {X : Over (Spec (CommRingCat.of k))} {W V : Prestack k}
  (m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj) (τ : schemeDeRham X ⟶ V)

/-- The restriction of `g` twists to the restriction of `g` acted on by `τ`. -/
theorem neighbourhoodRestriction_representationTwist (g g' : schemeDeRham X ⟶ W)
    (h : pullback.lift (Prestack.Hom.points g) (Prestack.Hom.points τ)
        ((Prestack.Hom.points_proj g).trans (Prestack.Hom.points_proj τ).symm) ≫ m.left =
      Prestack.Hom.points g') :
    neighbourhoodRestriction g ≫ (representationTwist X m τ).left =
      neighbourhoodRestriction g' := by
  ext d σ
  refine congrArg (MappingSimplex.mk _) (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
  · simp only [twistAt, restrictionMap, Over.homMk_left, Over.comp_left, Category.assoc]
    repeat' first
      | erw [pullback.lift_fst]
      | simp only [Category.assoc]
    rw [← h, ← Category.assoc]
    refine Eq.trans (congrArg (· ≫ m.left) (pullback.hom_ext ?_ ?_))
      (((Category.assoc _ (pullback.lift _ _ _) _).trans (Category.assoc _ _ _)) :
          (((pullback.snd _ _ : _ ⟶ (operationIncidence X).left) ≫ operationIncidencePoint X) ≫
            pullback.lift (Prestack.Hom.points g) (Prestack.Hom.points τ)
              ((Prestack.Hom.points_proj g).trans (Prestack.Hom.points_proj τ).symm)) ≫ m.left = _)
    · simp only [Category.assoc, pullback.lift_fst]
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_fst _ _ _))).trans
        (pullback.lift_fst _ _ _)
    · simp only [Category.assoc, pullback.lift_snd]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_snd _ _ _))
  · exact (Over.w _).trans (Over.w _).symm

end Restriction

/-- The coordinate of a point of the line. -/
def coordinate {R : CommAlgCat.{u} k} (y : testScheme R ⟶ line k) : R :=
  ((algSpec.fullyFaithful (R := CommRingCat.of k)).preimage y).unop.hom (X : k[X])

/-- The point of the line with a coordinate. -/
def coordinatePoint {R : CommAlgCat.{u} k} (a : R) : testScheme R ⟶ line k :=
  (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (aeval a)).op

/-- The coordinate of the point with coordinate `a` is `a`. -/
theorem coordinate_coordinatePoint {R : CommAlgCat.{u} k} (a : R) :
    coordinate (coordinatePoint a) = a := by
  rw [coordinate, coordinatePoint, Functor.FullyFaithful.preimage_map]
  exact aeval_X a

/-- A point of the line is given by its coordinate. -/
theorem coordinatePoint_coordinate {R : CommAlgCat.{u} k} (y : testScheme R ⟶ line k) :
    coordinatePoint (coordinate y) = y := by
  refine Eq.trans ?_ ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_preimage y)
  exact congrArg (fun φ => (algSpec (CommRingCat.of k)).map φ)
    (Quiver.Hom.unop_inj (CommAlgCat.hom_ext (algHom_ext (aeval_X _))))

/-- The coordinate is natural in the algebra. -/
theorem coordinate_map {R R' : CommAlgCat.{u} k} (f : R ⟶ R') (y : testScheme R ⟶ line k) :
    coordinate ((algSpec (CommRingCat.of k)).map f.op ≫ y) = f.hom (coordinate y) := by
  have e : (algSpec.fullyFaithful (R := CommRingCat.of k)).preimage
      ((algSpec (CommRingCat.of k)).map f.op ≫ y) =
        f.op ≫ (algSpec.fullyFaithful (R := CommRingCat.of k)).preimage y :=
    (algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective
      ((Functor.FullyFaithful.map_preimage _ _).trans (Eq.trans
        (congrArg (_ ≫ ·) (Functor.FullyFaithful.map_preimage _ _).symm)
        (Functor.map_comp _ _ _).symm))
  exact congrArg (fun φ => φ.unop.hom (X : k[X])) e

/-- The sum of two points of the line. -/
def addPoints {R : CommAlgCat.{u} k} (y y' : testScheme R ⟶ line k) : testScheme R ⟶ line k :=
  coordinatePoint (coordinate y + coordinate y')

/-- Sums are natural in the algebra. -/
theorem map_addPoints {R R' : CommAlgCat.{u} k} (f : R ⟶ R') (y y' : testScheme R ⟶ line k) :
    (algSpec (CommRingCat.of k)).map f.op ≫ addPoints y y' =
      addPoints ((algSpec (CommRingCat.of k)).map f.op ≫ y)
        ((algSpec (CommRingCat.of k)).map f.op ≫ y') := by
  refine (coordinatePoint_coordinate _).symm.trans (congrArg coordinatePoint ?_)
  rw [coordinate_map, addPoints, coordinate_coordinatePoint, map_add, coordinate_map,
    coordinate_map]

/-- The elements of the points of the line. -/
abbrev LineElements (k : Type u) [Field k] :=
  ((Scheme.schemePoints (CommRingCat.of k)).obj (line k)).Elements

section Chains

variable {n : ℕ} (σ σ' : ComposableArrows (LineElements k) n)
  (h : σ ⋙ CategoryOfElements.π _ = σ' ⋙ CategoryOfElements.π _)

/-- The sum of two chains of points over one chain of algebras. -/
def addChains : ComposableArrows (LineElements k) n where
  obj i := ⟨(σ.obj i).1, addPoints (σ.obj i).2
    ((algSpec (CommRingCat.of k)).map (eqToHom (Functor.congr_obj h i).symm).op ≫ (σ'.obj i).2)⟩
  map {i j} f := ⟨(σ.map f).1, by
    refine (map_addPoints (σ.map f).1 _ _).trans (congrArg₂ addPoints (σ.map f).2 ?_)
    have e : eqToHom (Functor.congr_obj h i).symm ≫ (σ.map f).1 =
        (σ'.map f).1 ≫ eqToHom (Functor.congr_obj h j).symm := by
      refine (congrArg (_ ≫ ·) (Functor.congr_hom h f :)).trans ?_
      rw [← Category.assoc, eqToHom_trans]
      exact Category.id_comp _
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (σ'.map f).2)
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ (σ'.obj i).2) ?_
    refine ((Functor.map_comp _ _ _).symm.trans ?_).trans (Functor.map_comp _ _ _)
    exact congrArg (fun φ => (algSpec (CommRingCat.of k)).map φ)
      ((congrArg Quiver.Hom.op e :))⟩
  map_id i := CategoryOfElements.ext _ _ _ (congrArg Subtype.val (σ.map_id i) :)
  map_comp f g := CategoryOfElements.ext _ _ _ (congrArg Subtype.val (σ.map_comp f g) :)

/-- The sum lies over the chain of algebras. -/
theorem addChains_π : addChains σ σ' h ⋙ CategoryOfElements.π _ = σ ⋙ CategoryOfElements.π _ :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm

end Chains

/-- The points of the de Rham prestack of the line. -/
abbrev LinePoints (k : Type u) [Field k] : SSet.{u + 1} := (schemeDeRham (line k)).points

/-- The sum of two simplices of points over one simplex of algebras. -/
def addSimplices {d : SimplexCategoryᵒᵖ} (z z' : (LinePoints k).obj d) (hz : z.1.2 = z'.1.2) :
    (LinePoints k).obj d :=
  ⟨(addChains z.1.1 z'.1.1
    (z.2.trans ((congrArg (fun a => (animatedAlgebras.reducedPiZero k).app d a) hz).trans
      z'.2.symm)), z.1.2), z.2⟩

/-- The sum depends on the two simplices alone. -/
theorem addSimplices_congr {d : SimplexCategoryᵒᵖ} {z z' w w' : (LinePoints k).obj d}
    {hz : z.1.2 = z'.1.2} {hw : w.1.2 = w'.1.2} (e : z = w) (e' : z' = w') :
    addSimplices z z' hz = addSimplices w w' hw := by
  subst e e'
  rfl

/-- Sums are natural in the simplices. -/
theorem map_addSimplices {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (z z' : (LinePoints k).obj d)
    (hz : z.1.2 = z'.1.2) :
    (LinePoints k).map θ (addSimplices z z' hz) =
      addSimplices ((LinePoints k).map θ z) ((LinePoints k).map θ z')
        (congrArg ((animatedAlgebras k).map θ) hz) :=
  rfl

/-- The pairs of points over one algebra. -/
abbrev PointPairs (k : Type u) [Field k] : SSet.{u + 1} :=
  pullback (schemeDeRham (line k)).proj (schemeDeRham (line k)).proj

/-- The two points of a pair lie over one simplex of algebras. -/
theorem pair_algebras {d : SimplexCategoryᵒᵖ} (p : (PointPairs k).obj d) :
    (schemeDeRham (line k)).proj.app d ((pullback.fst _ _ : PointPairs k ⟶ _).app d p) =
      (schemeDeRham (line k)).proj.app d ((pullback.snd _ _ : PointPairs k ⟶ _).app d p) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := (schemeDeRham (line k)).proj) (g := (schemeDeRham (line k)).proj)) d) p :)

/-- The sums of the pairs. -/
def addPairs : PointPairs k ⟶ LinePoints k where
  app d := ↾fun p => addSimplices ((pullback.fst _ _ : PointPairs k ⟶ _).app d p)
    ((pullback.snd _ _ : PointPairs k ⟶ _).app d p) (pair_algebras p)
  naturality d d' θ := ConcreteCategory.hom_ext _ _ fun p => by
    refine Eq.trans ?_ (map_addSimplices θ _ _ (pair_algebras p)).symm
    exact addSimplices_congr (hz := pair_algebras _)
      (NatTrans.naturality_apply (pullback.fst _ _ : PointPairs k ⟶ _) θ p :)
      (NatTrans.naturality_apply (pullback.snd _ _ : PointPairs k ⟶ _) θ p :)

/-- Sums keep the algebras. -/
theorem addPairs_proj :
    addPairs (k := k) ≫ (schemeDeRham (line k)).proj =
      pullback.fst _ _ ≫ (schemeDeRham (line k)).proj :=
  rfl

variable (k) in
/-- The line translating itself, on de Rham prestacks: points over one algebra add. -/
def translationAction :
    Over.mk (pullback.fst (schemeDeRham (line k)).proj (schemeDeRham (line k)).proj ≫
      (schemeDeRham (line k)).proj) ⟶ (schemeDeRham (line k)).obj :=
  Over.homMk addPairs addPairs_proj

/-- The polynomial map in the coordinate. -/
theorem coordinate_polynomialEnd {R : CommAlgCat.{u} k} (P : k[X]) (y : testScheme R ⟶ line k) :
    coordinate (y ≫ polynomialEnd P) = aeval (coordinate y) P := by
  conv_lhs => rw [← coordinatePoint_coordinate y]
  refine Eq.trans (congrArg coordinate ?_) (coordinate_coordinatePoint _)
  refine (Functor.map_comp _ _ _).symm.trans
    (congrArg (fun φ => (algSpec (CommRingCat.of k)).map φ)
      (Quiver.Hom.unop_inj (CommAlgCat.hom_ext (algHom_ext ?_))))
  simp

/-- A point added to its image under `P` is its image under `P + X`. -/
theorem addPoints_polynomialEnd {R : CommAlgCat.{u} k} (P : k[X]) (y : testScheme R ⟶ line k) :
    addPoints (y ≫ polynomialEnd P) y = y ≫ polynomialEnd (P + X) := by
  refine (congrArg coordinatePoint ?_).trans (coordinatePoint_coordinate _)
  rw [coordinate_polynomialEnd, coordinate_polynomialEnd, map_add, aeval_X]

/-- Chains of points over one chain of algebras with the same points are equal. -/
theorem chain_ext {n : ℕ} {σ σ' : ComposableArrows (LineElements k) n}
    (hπ : σ ⋙ CategoryOfElements.π _ = σ' ⋙ CategoryOfElements.π _)
    (ho : ∀ i, σ.obj i = σ'.obj i) : σ = σ' :=
  CategoryTheory.Functor.ext ho fun i j f => (CategoryOfElements.π _).map_injective (by
    simp only [Functor.map_comp, eqToHom_map]
    exact Functor.congr_hom hπ f)

/-- A map of the line acts on points by composition. -/
theorem schemePoints_map_app (f : line k ⟶ line k) {R : CommAlgCat.{u} k}
    (y : testScheme R ⟶ line k) :
    ((Scheme.schemePoints (CommRingCat.of k)).map f).app R y = y ≫ f :=
  rfl

/-- Transport along an equality of an algebra with itself moves no point. -/
theorem eqToHom_op_comp {R : CommAlgCat.{u} k} (e : R = R) (y : testScheme R ⟶ line k) :
    (algSpec (CommRingCat.of k)).map (eqToHom e).op ≫ y = y := by
  rw [eqToHom_refl, op_id]
  refine (congrArg (· ≫ y) ((algSpec (CommRingCat.of k)).map_id _)).trans ?_
  exact Category.id_comp y

/-- The image of a chain lies over the same chain of algebras. -/
theorem comp_map_π {F : CommAlgCat.{u} k ⥤ Type u} {n : ℕ} (σ : ComposableArrows F.Elements n)
    (α : F ⟶ F) :
    (σ ⋙ CategoryOfElements.map α) ⋙ CategoryOfElements.π _ = σ ⋙ CategoryOfElements.π _ := by
  rw [Functor.assoc, CategoryOfElements.map_π]

/-- A chain added to its image under `P` is its image under `P + X`. -/
theorem addChains_polynomialEnd (P : k[X]) {n : ℕ} (σ : ComposableArrows (LineElements k) n)
    (h : (σ ⋙ CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map
      (polynomialEnd P))) ⋙ CategoryOfElements.π _ = σ ⋙ CategoryOfElements.π _) :
    addChains (σ ⋙ CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map
        (polynomialEnd P))) σ h =
      σ ⋙ CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map
        (polynomialEnd (P + X))) := by
  refine chain_ext (((addChains_π _ _ h).trans h).trans
    (comp_map_π σ _).symm) fun i => Sigma.ext rfl (heq_of_eq ?_)
  let y : testScheme (σ.obj i).1 ⟶ line k := (σ.obj i).2
  exact (congrArg₂ addPoints (schemePoints_map_app (polynomialEnd P) y)
    (eqToHom_op_comp _ y)).trans ((addPoints_polynomialEnd P y).trans
      (schemePoints_map_app (polynomialEnd (P + X)) y).symm)

/-- The map of a polynomial on a simplex of points. -/
theorem points_polynomialDeRham (P : k[X]) {d : SimplexCategoryᵒᵖ} (z : (LinePoints k).obj d) :
    ((Prestack.Hom.points (polynomialDeRham P)).app d z).1 =
      (z.1.1 ⋙ CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map
        (polynomialEnd P)), z.1.2) :=
  rfl

/-- A simplex added to one with the chain of its image under `P` has the chain of its image under
`P + X`. -/
theorem addSimplices_eq (P : k[X]) {d : SimplexCategoryᵒᵖ} {z w w' : (LinePoints k).obj d}
    (hw : w.1 = (z.1.1 ⋙ CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map
      (polynomialEnd P)), z.1.2))
    (hw' : w'.1 = (z.1.1 ⋙ CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map
      (polynomialEnd (P + X))), z.1.2))
    (hz : w.1.2 = z.1.2) : addSimplices w z hz = w' := by
  obtain ⟨w, pw⟩ := w
  obtain rfl : w = _ := hw
  refine Subtype.ext (Eq.trans ?_ hw'.symm)
  exact Prod.ext (addChains_polynomialEnd P z.1.1 (comp_map_π _ _)) rfl

/-- Translation by the identity carries the map of a polynomial `P` to that of `P + X`. -/
theorem translationAction_polynomialDeRham (P : k[X]) :
    pullback.lift (Prestack.Hom.points (polynomialDeRham P))
        (Prestack.Hom.points (𝟙 (schemeDeRham (line k))))
        ((Prestack.Hom.points_proj _).trans (Prestack.Hom.points_proj _).symm) ≫
      (translationAction k).left = Prestack.Hom.points (polynomialDeRham (P + X)) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst
    (Prestack.Hom.points (polynomialDeRham P))
    (Prestack.Hom.points (𝟙 (schemeDeRham (line k))))
    ((Prestack.Hom.points_proj _).trans (Prestack.Hom.points_proj _).symm)) d) z
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd
    (Prestack.Hom.points (polynomialDeRham P))
    (Prestack.Hom.points (𝟙 (schemeDeRham (line k))))
    ((Prestack.Hom.points_proj _).trans (Prestack.Hom.points_proj _).symm)) d) z
  have hz : ((Prestack.Hom.points (polynomialDeRham P)).app d z).1.2 = z.1.2 :=
    (congrArg Prod.snd (points_polynomialDeRham P z) :)
  exact (addSimplices_congr (hz := pair_algebras _) (w' := z) (hw := hz) h₁ h₂).trans
    (addSimplices_eq P (points_polynomialDeRham P z) (points_polynomialDeRham (P + X) z) hz)

/-- The bundle of a polynomial twisted by the identity for translation is that of `P + X`: at the
label `i` of a tuple the value `P (aᵢ)` becomes `P (aᵢ) + aᵢ`. -/
theorem rationalVertex_representationTwist (P : k[X]) {n : ℕ} (a : Fin (n + 1) → k) :
    rationalVertex (polynomialDeRham P) a ≫ wholePartPoints.point (line k) _ n ≫
        (representationTwist (line k) (translationAction k) (𝟙 _)).left =
      rationalVertex (polynomialDeRham (P + X)) a ≫ wholePartPoints.point (line k) _ n ∧
    ∀ i, (markedValue (line k) _ n i).app _
        (SSet.yonedaEquiv (rationalVertex (polynomialDeRham (P + X)) a)) =
      deRhamPoint (P.eval (a i) + a i) := by
  refine ⟨?_, fun i => ?_⟩
  · rw [← Category.assoc, rationalVertex_point, rationalVertex_point, Category.assoc]
    exact congrArg (_ ≫ ·) (neighbourhoodRestriction_representationTwist _ _ _ _
      (translationAction_polynomialDeRham P))
  · rw [markedValue_rationalVertex, polynomialDeRham_deRhamPoint, eval_add, eval_X]

/-- **Two points of the line receive different values**: a bundle with the value `c` at both of
two points is twisted to one with the values `c + a` and `c + b`, which differ. -/
theorem representationTwist_separates [CharZero k] (c a b : k) (hab : a ≠ b) :
    ∃ p q : SSet.stdSimplex.obj ⦋0⦌ ⟶ wholePartPoints (line k) (schemeDeRham (line k)) 1,
      p ≫ wholePartPoints.point (line k) _ 1 ≫
          (representationTwist (line k) (translationAction k) (𝟙 _)).left =
        q ≫ wholePartPoints.point (line k) _ 1 ∧
      (∀ i, (markedValue (line k) _ 1 i).app _ (SSet.yonedaEquiv p) = deRhamPoint c) ∧
      (markedValue (line k) _ 1 0).app _ (SSet.yonedaEquiv q) = deRhamPoint (c + a) ∧
      (markedValue (line k) _ 1 1).app _ (SSet.yonedaEquiv q) = deRhamPoint (c + b) ∧
      deRhamPoint (c + a) ≠ deRhamPoint (c + b) := by
  obtain ⟨h₁, h₂⟩ := rationalVertex_representationTwist (C c) ![a, b]
  refine ⟨_, _, h₁, fun i => ?_, (h₂ 0).trans (by simp), (h₂ 1).trans (by simp),
    fun e => hab (add_left_cancel (deRhamPoint_injective e))⟩
  rw [markedValue_rationalVertex, polynomialDeRham_deRhamPoint, eval_C]

end LanglandsTheory.TwistLine

end
