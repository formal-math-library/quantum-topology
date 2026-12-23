import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.QuotientFibre
import Canon.Lemmas.DerivedGeometry.SpecRestrictedPoints
import Canon.Lemmas.Export.Higher.PullbackMapInvariance
import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.HigherCat.FullSubcomplexComparison
import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.InfinityCat.Filtered.ColimitComparison
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.InfinityCat.LeftAnodyneFactorisation
import Canon.Lemmas.InfinityCat.NerveFiberPullback
import Canon.Lemmas.InfinityCat.PrLTensor.ConjunctionAlgebra
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.SectionsComparison

/-!
# The points of a quotient stack over an ordinary algebra

Let a quotient stack lie by a left fibration over the classifying stack, compatibly with the
trivial torsors.  When its fibre over the trivial torsor has the points of the functor at an
algebra `R`, and the trivial torsor over `R` with its automorphisms is a union of components of
the classifying stack, the action groupoid over `R` is the union of components over the latter.

## Main results

* `DerivedGeometry.isWeakEquivalence_liftFull_quotientPoints`
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet InfinityCat InfinityCat.LeftLocalization DerivedGeometry.DeRhamLine.LinePoint
open HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat (liftFull reached)

noncomputable section

namespace DerivedGeometry

/-- A map over an identity is an identity. -/
theorem eqToHom_id_eqToHom {C : Type*} [Category C] {a b c : C} (h : a = b) (h' : b = c) :
    eqToHom h ≫ 𝟙 b ≫ eqToHom h' = eqToHom (h.trans h') := by
  subst h
  simp

namespace ActedFunctor.PointsOver

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (A : ActedFunctor G)
  (R : CommAlgCat.{u} k)

/-- The point of a point over an algebra. -/
def toPointOver : PointsOver A R ⥤ PointsOver (ActedFunctor.point G) R where
  obj _ := ⟨PUnit.unit⟩
  map g := ⟨g.elem, rfl⟩

/-- The points over an algebra with the action of the group, as a functor of the point. -/
def pointsAction : PointsOver (ActedFunctor.point G) R ⥤ Type u where
  obj _ := A.space.obj R
  map g := TypeCat.ofHom (A.act R g.elem)
  map_id _ := by
    ext x
    exact congrFun (map_one (A.act R)) x
  map_comp f g := by
    ext x
    exact congrFun (map_mul (A.act R) g.elem f.elem) x

/-- The points over an algebra are the elements of the action. -/
def ofElements : (pointsAction A R).Elements ⥤ PointsOver A R where
  obj x := ⟨x.2⟩
  map f := ⟨f.1.elem, f.2⟩

/-- The elements of the action are the points over an algebra. -/
def toElements : PointsOver A R ⥤ (pointsAction A R).Elements where
  obj a := (pointsAction A R).elementsMk ⟨PUnit.unit⟩ a.point
  map g := CategoryOfElements.homMk _ _ ⟨g.elem, rfl⟩ g.act_point

instance isIso_nerveMap_ofElements : IsIso (nerveMap (ofElements A R)) :=
  ⟨nerveMap (toElements A R), rfl, rfl⟩

/-- An identity of points has the unit as element. -/
theorem eqToHom_elem {B : ActedFunctor G} {a b : PointsOver B R} (h : a = b) :
    (eqToHom h).elem = 1 := by
  subst h
  rfl

/-- The elements of the map of a map in the fibre are trivial. -/
theorem elem_fiber_hom {z z' : (CategoryOfElements.π (pointsAction A R)).Fiber ⟨PUnit.unit⟩}
    (f : z ⟶ z') : f.1.1.elem = 1 := by
  have := f.2
  exact congrArg Hom.elem
    ((IsHomLift.fac' (CategoryOfElements.π (pointsAction A R))
      (𝟙 (⟨PUnit.unit⟩ : PointsOver (ActedFunctor.point G) R)) f.1).trans
        (eqToHom_id_eqToHom _ _)) |>.trans (eqToHom_elem R _)

/-- The points of the functor over `R`, among the elements of the action at the point. -/
def toElementsFiber :
    (CategoryOfElements.π (pointsAction A R)).Fiber ⟨PUnit.unit⟩ ⥤
      (CategoryOfElements.π A.space).Fiber R where
  obj z := ⟨A.space.elementsMk R z.1.2, rfl⟩
  map {z z'} f :=
    let m : A.space.elementsMk R z.1.2 ⟶ A.space.elementsMk R z'.1.2 :=
      CategoryOfElements.homMk _ _ (𝟙 R) (by
        refine (Functor.map_id_apply A.space _ _).trans (Eq.trans ?_ f.1.2)
        change _ = A.act R f.1.1.elem z.1.2
        rw [elem_fiber_hom A R f, map_one]
        rfl)
    have : (CategoryOfElements.π A.space).IsHomLift (𝟙 R) m :=
      IsHomLift.map (CategoryOfElements.π A.space) m
    Functor.Fiber.homMk (CategoryOfElements.π A.space) R m
  map_id _ := Functor.Fiber.hom_ext (CategoryOfElements.ext _ _ _ rfl)
  map_comp _ _ := Functor.Fiber.hom_ext (CategoryOfElements.ext _ _ _ (Category.comp_id _).symm)

instance isEquivalence_toElementsFiber : (toElementsFiber A R).IsEquivalence where
  faithful := ⟨fun {z z'} f g _ => Functor.Fiber.hom_ext (CategoryOfElements.ext _ _ _
    (hom_ext ((elem_fiber_hom A R f).trans (elem_fiber_hom A R g).symm)))⟩
  full := ⟨fun {z z'} f => by
    have := f.2
    have hb : f.1.1 = 𝟙 R :=
      (IsHomLift.fac' (CategoryOfElements.π A.space) (𝟙 R) f.1).trans (eqToHom_id_eqToHom _ _)
    have h : (z.1.2 : A.space.obj R) = z'.1.2 := by
      refine Eq.trans ?_ f.1.2
      rw [hb]
      exact (Functor.map_id_apply A.space _ _).symm
    let g : z.1 ⟶ z'.1 := CategoryOfElements.homMk _ _
      (⟨1, rfl⟩ : z.1.1 ⟶ z'.1.1) (by
        change A.act R 1 z.1.2 = z'.1.2
        rw [map_one]
        exact h)
    have : (CategoryOfElements.π (pointsAction A R)).IsHomLift
        (𝟙 (⟨PUnit.unit⟩ : PointsOver (ActedFunctor.point G) R)) g :=
      IsHomLift.of_fac' _ _ _ rfl rfl (hom_ext (congrArg Hom.elem (eqToHom_id_eqToHom
        (rfl : z.1.1 = z.1.1) rfl)).symm)
    exact ⟨Functor.Fiber.homMk _ _ g,
      Functor.Fiber.hom_ext (CategoryOfElements.ext _ _ _ (hb.symm :))⟩⟩
  essSurj := ⟨fun ⟨⟨S, x⟩, h⟩ => by
    subst h
    exact ⟨⟨(pointsAction A S).elementsMk ⟨PUnit.unit⟩ x, rfl⟩, ⟨Iso.refl _⟩⟩⟩

/-- The points of the elements are those of the quotient. -/
theorem toElementsFiber_atlasFunctor {H : Type u} [CommRing H] [HopfAlgebra k H]
    (A : ActedFunctor (affineGroupFunctor k H)) :
    toElementsFiber A R ⋙ Functor.Fiber.fiberInclusion ⋙ A.atlasFunctor =
      Functor.Fiber.fiberInclusion ⋙ ofElements A R ⋙ incl A R :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq
    (QuotientPoint.Hom.ext rfl (elem_fiber_hom A R f).symm)

end ActedFunctor.PointsOver

/-- A fibre of a base change, as a base change of the fibres. -/
theorem exists_fibrePullbackIso {C : Type*} [Category C] [HasPullbacks C] {W X S B T : C}
    (f : W ⟶ S) (σ : X ⟶ S) (s : S ⟶ B) (w : W ⟶ B) (hw : f ≫ s = w) (b : T ⟶ B) :
    ∃ j : pullback
        (pullback.map w b s b f (𝟙 _) (𝟙 _) ((Category.comp_id _).trans hw.symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm))
        (pullback.map (σ ≫ s) b s b σ (𝟙 _) (𝟙 _) (Category.comp_id _)
          ((Category.comp_id _).trans (Category.id_comp _).symm)) ≅
      pullback (pullback.snd f σ ≫ σ ≫ s) b,
      j.hom ≫ pullback.fst _ _ ≫ pullback.fst f σ = pullback.fst _ _ ≫ pullback.fst w b ∧
        j.hom ≫ pullback.fst _ _ ≫ pullback.snd f σ = pullback.snd _ _ ≫ pullback.fst _ b := by
  subst hw
  let P₁ := pullback.map (f ≫ s) b s b f (𝟙 _) (𝟙 _) (Category.comp_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  let P₂ := pullback.map (σ ≫ s) b s b σ (𝟙 _) (𝟙 _) (Category.comp_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  have h₁ : pullback.fst P₁ P₂ ≫ pullback.fst _ b ≫ f =
      pullback.snd P₁ P₂ ≫ pullback.fst _ b ≫ σ := by
    simpa [P₁, P₂, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd,
      pullback.lift_snd_assoc] using
      (pullback.condition (f := P₁) (g := P₂)) =≫ pullback.fst s b
  have h₂ : pullback.fst P₁ P₂ ≫ pullback.snd _ b = pullback.snd P₁ P₂ ≫ pullback.snd _ b := by
    simpa [P₁, P₂, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd,
      pullback.lift_snd_assoc] using
      (pullback.condition (f := P₁) (g := P₂)) =≫ pullback.snd s b
  let jh : pullback P₁ P₂ ⟶ pullback (pullback.snd f σ ≫ σ ≫ s) b :=
    pullback.lift (pullback.lift (pullback.fst P₁ P₂ ≫ pullback.fst _ b)
      (pullback.snd P₁ P₂ ≫ pullback.fst _ b) (by simpa using h₁))
      (pullback.snd P₁ P₂ ≫ pullback.snd _ b) (by
      rw [pullback.lift_snd_assoc, Category.assoc, pullback.condition, ← Category.assoc])
  let ji : pullback (pullback.snd f σ ≫ σ ≫ s) b ⟶ pullback P₁ P₂ :=
    pullback.lift
      (pullback.lift (pullback.fst _ _ ≫ pullback.fst f σ) (pullback.snd _ _)
        (by simp [pullback.condition_assoc, pullback.condition]))
      (pullback.lift (pullback.fst _ _ ≫ pullback.snd f σ) (pullback.snd _ _)
        (by simp [pullback.condition]))
      (by
        refine pullback.hom_ext ?_ ?_ <;>
          simp [P₁, P₂, pullback.condition, pullback.lift_fst, pullback.lift_fst_assoc,
            pullback.lift_snd])
  refine ⟨⟨jh, ji, ?_, ?_⟩, by simp [jh, P₁, P₂, pullback.lift_fst, pullback.lift_fst_assoc],
    by simp [jh, P₁, P₂, pullback.lift_fst_assoc, pullback.lift_snd]⟩
  · refine pullback.hom_ext (pullback.hom_ext ?_ ?_) (pullback.hom_ext ?_ ?_) <;>
      simp [jh, ji, h₂, P₁, P₂, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd]
  · refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_ <;>
      simp [jh, ji, P₁, P₂, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd,
        pullback.lift_snd_assoc]

open ActedFunctor.PointsOver (toPointOver pointsAction ofElements toElementsFiber)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {S W : Over (animatedAlgebras k : SSet.{u + 1})} {A : ActedFunctor (affineGroupFunctor k H)}
  (η : classifyingPoints k H ⟶ S) (η' : (ClassicalPrestack.quotient A).animatedPoints ⟶ W)
  (φ : W ⟶ S) (hfac : η'.left ≫ φ.left = nerveMap A.torsorFunctor ≫ η.left)
  (R : CommAlgCat.{u} k)

local instance kanFibre {X : Over (animatedAlgebras k : SSet.{u + 1})}
    [hX : Fact (leftFibrations X.hom)] (v : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    KanComplex (pullback X.hom (SSet.const (X := Δ[0]) v) : SSet.{u + 1}) :=
  kanComplex_fibre_of_leftFibration hX.out v

include hfac in
/-- The action groupoid lies over its point. -/
theorem pointsFamily_overFibreMap :
    pointsFamily R A η' ≫ overFibreMap φ _ =
      nerveMap (toPointOver A R) ≫
        pointsFamily R (ActedFunctor.point (affineGroupFunctor k H)) η := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ.left) (pullback.lift_fst _ _ _))).trans
    ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hfac).trans ?_)
  rfl

include hfac in
/-- **The action groupoid is the components of the quotient stack over the trivial torsor.** -/
theorem isWeakEquivalence_liftFull_quotientPoints (hS : leftFibrations S.hom)
    (hφ : leftFibrations φ.left)
    (hk : IsStronglyInitial ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k))))
    (hq : HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.ofFunctor A.space).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm R))
        (pullback.snd φ.left (sliceEnd (torsorVertex H η)) ≫
          sliceEnd (torsorVertex H η) ≫ S.hom)
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
        (quotientFibreMap η η' φ hfac).left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k)
        (Over.w (quotientFibreMap η η' φ hfac)).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (hpt : HigherCat.IsWeakEquivalence
      (liftFull (pointsFamily R (ActedFunctor.point (affineGroupFunctor k H)) η)
        (HigherCat.app_mem_reached _))) :
    HigherCat.IsWeakEquivalence (liftFull (pointsFamily R A η') (HigherCat.app_mem_reached _)) ∧
      ∀ x, x ∈ reached (pointsFamily R A η') ↔ (overFibreMap φ _).app _ x ∈
        reached (pointsFamily R (ActedFunctor.point (affineGroupFunctor k H)) η) := by
  have := animatedAlgebras.quasicategory k
  let v := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm R)
  have : Fact (leftFibrations S.hom) := ⟨hS⟩
  have hWl : leftFibrations W.hom := by
    rw [← Over.w φ]
    exact MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hφ hS
  have : Fact (leftFibrations W.hom) := ⟨hWl⟩
  let p := overFibreMap φ v
  have hp : leftFibrations p := by
    have outer : IsPullback (p ≫ pullback.snd S.hom (SSet.const (X := Δ[0]) v))
        (pullback.fst W.hom _) (SSet.const (X := Δ[0]) v) (φ.left ≫ S.hom) := by
      rw [Over.w φ, show p ≫ pullback.snd S.hom (SSet.const (X := Δ[0]) v) = pullback.snd W.hom _
        from (pullback.lift_snd _ _ _).trans (Category.comp_id _)]
      exact (IsPullback.of_hasPullback _ _).flip
    exact MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_right outer (pullback.lift_fst _ _ _)
        (IsPullback.of_hasPullback S.hom (SSet.const (X := Δ[0]) v)).flip).flip hφ
  have : Fibration p := hp.fibration_of_kanComplex
  let ι₀' := ActedFunctor.point (affineGroupFunctor k H)
  let h := pointsFamily R ι₀' η
  let T := reached h
  let i := (InfinityCat.fullSubcomplex (pullback S.hom (SSet.const (X := Δ[0]) v)) T).ι
  have hg := pointsFamily_overFibreMap η η' φ hfac R
  let g₁ := nerveMap (ofElements A R) ≫ pointsFamily R A η'
  let π := nerveMap (CategoryOfElements.π (pointsAction A R))
  have hπ : leftFibrations π := leftFibrations_nerveMap_π_small _
  have hg₁ : g₁ ≫ p = π ≫ h :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hg).trans
      ((Category.assoc _ _ _).symm.trans rfl))
  let c : nerve (pointsAction A R).Elements ⟶ pullback p h := pullback.lift g₁ π hg₁
  -- the unit point of the torsor slice
  let o : Translation k H := ⟨R, (1 : (affineGroupFunctor k H).obj R)⟩
  let σ := sliceEnd (torsorVertex H η)
  let P := pullback (σ ≫ S.hom) (SSet.const (X := Δ[0]) v)
  let s := (torsorSlice H η).app (op ⦋0⦌) (nerveEquiv.symm o)
  have hs : (SSet.const (X := Δ[0]) s) ≫ σ =
      SSet.const (η.left.app (op ⦋0⦌)
        (nerveEquiv.symm (Translation.torsor R : TrivialTorsors k H))) :=
    (SSet.const_comp _ _).trans (congrArg SSet.const
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (torsorSlice_sliceEnd H η) _) _).trans
        (congrArg (η.left.app _) (nerveMap_app_mk₀ _ _))))
  let t₀ : Δ[0] ⟶ P := pullback.lift (SSet.const s) (𝟙 _) (by
    rw [← Category.assoc, hs, SSet.const_comp, Category.id_comp]
    exact congrArg SSet.const ((ConcreteCategory.congr_hom
      (NatTrans.congr_app (Over.w η) _) _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) (nerveMap_app_mk₀ _ _))))
  have hPsnd : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (pullback.snd (σ ≫ S.hom) (SSet.const (X := Δ[0]) v)) :=
    MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
      (IsPullback.of_hasPullback _ _) (rlp_slice_torsorVertex H η hS hk)
  have ht₀ : HigherCat.IsWeakEquivalence t₀ :=
    (HigherCat.isWeakEquivalence_of_rlp_monomorphisms hPsnd).of_comp_right (by
      rw [pullback.lift_snd]; exact HigherCat.isWeakEquivalence_id _)
  have : KanComplex P :=
    kanComplex_fibre_of_leftFibration (p := σ ≫ S.hom)
      (fun _ _ j hj => rlp_slice_torsorVertex H η hS hk _
        (SSet.leftAnodyne_le_monomorphisms _ (leftHornInclusions_le_leftAnodyne _ hj))) v
  let q : P ⟶ pullback S.hom (SSet.const (X := Δ[0]) v) :=
    overFibreMap (Over.homMk σ rfl : Over.mk (σ ≫ S.hom) ⟶ S) v
  let m₀ : (nerve (ActedFunctor.PointsOver ι₀' R)) _⦋0⦌ := nerveEquiv.symm ⟨PUnit.unit⟩
  let b := h.app _ m₀
  have hb : SSet.const (X := Δ[0]) b = t₀ ≫ q := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    refine (SSet.const_comp _ _).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (t₀ ≫ ·)
      (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ σ) (pullback.lift_fst _ _ _)).trans hs)))).symm
    refine congrArg SSet.const ?_
    have hh : h ≫ pullback.fst S.hom (SSet.const (X := Δ[0]) v) =
        nerveMap (ActedFunctor.PointsOver.incl ι₀' R) ≫ η.left := pullback.lift_fst _ _ _
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hh (op ⦋0⦌)) m₀).trans ?_
    exact congrArg (η.left.app (op ⦋0⦌))
      (nerveMap_app_mk₀ (ActedFunctor.PointsOver.incl ι₀' R) ⟨PUnit.unit⟩)
  let Y := pullback (pullback.snd φ.left σ ≫ σ ≫ S.hom) (SSet.const (X := Δ[0]) v)
  obtain ⟨j, hj₁, hj₂⟩ : ∃ j : pullback p q ≅ Y,
      j.hom ≫ pullback.fst _ _ ≫ pullback.fst φ.left σ = pullback.fst _ _ ≫ pullback.fst W.hom _ ∧
        j.hom ≫ pullback.fst _ _ ≫ pullback.snd φ.left σ =
          pullback.snd _ _ ≫ pullback.fst (σ ≫ S.hom) _ :=
    exists_fibrePullbackIso φ.left σ S.hom W.hom (Over.w φ) _
  have := HigherCat.kanComplex_stdSimplex_zero.{u + 1}
  let mb : pullback p (SSet.const (X := Δ[0]) b) ⟶ pullback p q :=
    pullback.map _ _ _ _ (𝟙 _) t₀ (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans hb)
  have hmb : HigherCat.IsWeakEquivalence mb :=
    Export.isWeakEquivalence_pullback_map (HigherCat.isWeakEquivalence_id _) ht₀
      (HigherCat.isWeakEquivalence_id _) _ _
  have hc : HigherCat.IsWeakEquivalence c := by
    refine hπ.isWeakEquivalence_of_fibres
      (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hp) c
      (pullback.lift_snd _ _ _) fun m => ?_
    obtain rfl : m₀ = m := ComposableArrows.ext₀ rfl
    let e : pullback (pullback.snd p h) (SSet.const (X := Δ[0]) m₀) ≅
        pullback p (SSet.const (X := Δ[0]) b) :=
      pullbackLeftPullbackSndIso p h _ ≪≫ pullback.congrHom rfl (SSet.const_comp _ _)
    let θ := SSet.pullbackFibreMap c (pullback.lift_snd _ _ _) (SSet.const (X := Δ[0]) m₀)
    have he : e.hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst p h :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((pullback.lift_fst _ _ _).trans
        (Category.comp_id _))).trans (pullbackLeftPullbackSndIso_hom_fst _ _ _))
    have hsq : nerveFiberToPullback (CategoryOfElements.π (pointsAction A R)) ⟨PUnit.unit⟩ ≫
        θ ≫ e.hom ≫ mb ≫ j.hom =
        (nerveMap (toElementsFiber A R) ≫ nerveFiberToPullback (CategoryOfElements.π A.space) R) ≫
          pullback.map (ClassicalPrestack.ofFunctor A.space).pointsProjection
            (SSet.const (X := Δ[0]) (nerveEquiv.symm R))
            (pullback.snd φ.left σ ≫ σ ≫ S.hom) (SSet.const v)
            (quotientFibreMap η η' φ hfac).left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k)
            (Over.w (quotientFibreMap η η' φ hfac)).symm
            ((SSet.const_comp _ _).trans (Category.id_comp _).symm) := by
      let JF := toElementsFiber A R
      let ιπ := Functor.Fiber.fiberInclusion (p := CategoryOfElements.π (pointsAction A R))
        (S := ⟨PUnit.unit⟩)
      let ιA := Functor.Fiber.fiberInclusion (p := CategoryOfElements.π A.space) (S := R)
      let qm := pullback.map (ClassicalPrestack.ofFunctor A.space).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm R))
        (pullback.snd φ.left σ ≫ σ ≫ S.hom) (SSet.const v)
        (quotientFibreMap η η' φ hfac).left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k)
        (Over.w (quotientFibreMap η η' φ hfac)).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)
      have hr : ∀ {Z : SSet.{u + 1}} (r : pullback φ.left σ ⟶ Z),
          ((nerveMap JF ≫ nerveFiberToPullback (CategoryOfElements.π A.space) R) ≫ qm) ≫
              pullback.fst _ _ ≫ r =
            nerveMap JF ≫ nerveMap ιA ≫ (quotientFibreMap η η' φ hfac).left ≫ r := fun r ↦
        (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((pullback.lift_fst_assoc _ _ _ r).trans
          (Category.assoc _ _ _))).trans ((Category.assoc _ _ _).trans
            (congrArg (nerveMap JF ≫ ·) (pullback.lift_fst_assoc _ _ _ _))))
      refine pullback.hom_ext (pullback.hom_ext ?_ ?_)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      · simp only [Category.assoc, hj₁, mb, θ, pullback.lift_fst_assoc, Category.comp_id,
          reassoc_of% he]
        refine Eq.trans ?_ (((Category.assoc _ _ _).symm.trans (hr _)).trans
          (congrArg (nerveMap JF ≫ ·) (congrArg (nerveMap ιA ≫ ·) (pullback.lift_fst _ _ _)))).symm
        refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
        refine (congrArg (nerveMap ιπ ≫ ·) ((pullback.lift_fst_assoc _ _ _ _).trans
          ((Category.assoc _ _ _).trans (congrArg (nerveMap (ofElements A R) ≫ ·)
            (pullback.lift_fst _ _ _))))).trans ?_
        exact (congrArg (fun F => nerveMap F ≫ η'.left)
          (ActedFunctor.PointsOver.toElementsFiber_atlasFunctor (R := R) A)).symm
      · simp only [Category.assoc, hj₂, mb, θ, pullback.lift_snd_assoc]
        refine Eq.trans ?_ (((Category.assoc _ _ _).symm.trans (hr _)).trans
          (congrArg (nerveMap JF ≫ ·) (congrArg (nerveMap ιA ≫ ·) (pullback.lift_snd _ _ _)))).symm
        have hF : JF ⋙ ιA ⋙ A.unitPoint = (Functor.const _).obj o :=
          CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ =>
            heq_of_eq (Translation.hom_ext rfl)
        have hR : nerveMap JF ≫ nerveMap ιA ≫ nerveMap A.unitPoint ≫ torsorSlice H η =
            SSet.const s :=
          ((congrArg (fun F => nerveMap F ≫ torsorSlice H η) hF).trans
            ((congrArg (· ≫ torsorSlice H η) (nerveMap_const o)).trans (SSet.const_comp _ _)))
        refine Eq.trans ?_ hR.symm
        refine (congrArg (fun t => _ ≫ _ ≫ _ ≫ _ ≫ t) (pullback.lift_fst _ _ _)).trans ?_
        simp only [SSet.comp_const]
    have hR : HigherCat.IsWeakEquivalence
        (nerveFiberToPullback (CategoryOfElements.π (pointsAction A R)) ⟨PUnit.unit⟩ ≫
          θ ≫ e.hom ≫ mb ≫ j.hom) := hsq ▸
      ((HigherCat.isWeakEquivalence_nerveMap_of_isEquivalence _).comp
        (HigherCat.isWeakEquivalence_of_isIso _)).comp hq
    exact ((HigherCat.isWeakEquivalence_of_isIso e.hom).comp
      (hmb.comp (HigherCat.isWeakEquivalence_of_isIso j.hom))).of_comp_right
        ((HigherCat.isWeakEquivalence_of_isIso _).of_comp_left hR)
  -- onto the preimage
  let U : Set ((pullback W.hom (SSet.const (X := Δ[0]) v)) _⦋0⦌) := p.app _ ⁻¹' T
  let iU := (InfinityCat.fullSubcomplex (pullback W.hom (SSet.const (X := Δ[0]) v)) U).ι
  have := InfinityCat.kanComplex_fullSubcomplex (X := pullback S.hom (SSet.const (X := Δ[0]) v)) T
  let _ : Groupoid.{u} (ActedFunctor.PointsOver ι₀' R) := ActedFunctor.PointsOver.groupoid
  have := HigherCat.kanComplex_nerve_of_groupoid (ActedFunctor.PointsOver ι₀' R)
  let h' := liftFull h (HigherCat.app_mem_reached h)
  let mT : pullback p h ⟶ pullback p i :=
    pullback.map _ _ _ _ (𝟙 _) h' (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (SSet.Subcomplex.lift_ι _ _).symm)
  let jU : pullback p i ≅
      (InfinityCat.fullSubcomplex (pullback W.hom (SSet.const (X := Δ[0]) v)) U :
      SSet.{u + 1}) :=
    { hom := liftFull (pullback.fst p i) fun w => by
        show p.app _ ((pullback.fst p i).app _ w) ∈ T
        exact Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.condition (f := p) (g := i)) _) w :
            p.app _ ((pullback.fst p i).app _ w) = i.app _ ((pullback.snd p i).app _ w))
          ((vertex_mem_fullSubcomplex_iff _).1 ((pullback.snd p i).app _ w).2)
      inv := pullback.lift iU (HigherCat.restrictFull p fun _ hx => hx)
        (HigherCat.restrictFull_ι p fun _ hx => hx).symm
      hom_inv_id := by
        refine pullback.hom_ext ?_ ((cancel_mono i).1 ?_)
        · simp [iU, pullback.lift_fst]
        · simp [iU, i, pullback.condition, pullback.lift_snd]
      inv_hom_id := (cancel_mono iU).1 (by simp [iU, pullback.lift_fst]) }
  have hmT : HigherCat.IsWeakEquivalence mT :=
    Export.isWeakEquivalence_pullback_map (HigherCat.isWeakEquivalence_id _) hpt
      (HigherCat.isWeakEquivalence_id _) _ _
  have : IsIso jU.hom := Iso.isIso_hom jU
  let G₁ := c ≫ mT ≫ jU.hom
  have hG₁ : HigherCat.IsWeakEquivalence G₁ :=
    hc.comp (hmT.comp (HigherCat.isWeakEquivalence_of_isIso (f := jU.hom)))
  have hG₁ι : G₁ ≫ iU = g₁ := by simp [G₁, jU, iU, mT, c, pullback.lift_fst]
  have hUcl : ∀ x ∈ U, ∀ x', SSet.π₀.mk x = SSet.π₀.mk x' → x' ∈ U := fun x hx x' e =>
    HigherCat.reached_closed h _ hx _
      ((SSet.mapπ₀_mk p x).symm.trans ((congrArg (SSet.mapπ₀ p) e).trans (SSet.mapπ₀_mk p x')))
  have hmem : ∀ a, (pointsFamily R A η').app _ a ∈ U := fun a =>
    show p.app _ ((pointsFamily R A η').app _ a) ∈ T from
      Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom (NatTrans.congr_app hg _) a :)
        (HigherCat.app_mem_reached h ((nerveMap (toPointOver A R)).app _ a))
  have hG : G₁ = nerveMap (ofElements A R) ≫ liftFull (pointsFamily R A η') hmem :=
    (cancel_mono iU).1 (hG₁ι.trans ((congrArg (_ ≫ ·)
      (SSet.Subcomplex.lift_ι _ _).symm).trans (Category.assoc _ _ _).symm))
  have hU : reached (pointsFamily R A η') = U := by
    refine Set.ext fun x => ⟨fun ⟨a, ha⟩ => hUcl _ (hmem a) _ ha, fun hx => ?_⟩
    obtain ⟨z, hz⟩ := hG₁.bijective_mapπ₀.2
      (SSet.π₀.mk (⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩ :
        (InfinityCat.fullSubcomplex (pullback W.hom (SSet.const (X := Δ[0]) v)) U :
          SSet.{u + 1}) _⦋0⦌))
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective z
    refine ⟨(nerveMap (ofElements A R)).app _ a, ?_⟩
    have h₁ := (SSet.mapπ₀_mk iU _).symm.trans ((congrArg (SSet.mapπ₀ iU)
      ((SSet.mapπ₀_mk _ _).symm.trans hz)).trans (SSet.mapπ₀_mk iU _))
    refine Eq.trans (congrArg SSet.π₀.mk ?_) h₁
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hG₁ι _) a).symm
  refine ⟨?_, Set.ext_iff.1 hU⟩
  have key : ∀ (V : Set _) (hV : ∀ a, (pointsFamily R A η').app _ a ∈ V), V = U →
      HigherCat.IsWeakEquivalence (liftFull (pointsFamily R A η') hV) := by
    rintro _ hV rfl
    exact (HigherCat.isWeakEquivalence_of_isIso (nerveMap (ofElements A R))).of_comp_left
      (hG ▸ hG₁)
  exact key _ _ hU

end DerivedGeometry

end
