/-
Points of the adjoint quotient that are transported to the origin.
-/
import Canon.Lemmas.AffineGroup.Torsor.LiftTrivialisation
import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteModels
import Canon.Lemmas.InfinityCat.FibreRetraction
import Canon.Lemmas.InfinityCat.FibreTransports
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.Proofs.AdjointPoints
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.TrivialTorsorPoints
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.UniversalSections

/-!
# Points of the adjoint quotient that are transported to the origin

Let `φ : A → T` be a surjection with kernel of square zero and `G` smooth.  A torsor over `A`
whose base change to `T` is trivial is trivial, so a point over `A` of a quotient stack that is
transported to the origin over `T` comes from a point of the functor over `A`, and in the adjoint
quotient from a vector killed by `φ`.

## Main results

* `DerivedGeometry.TorsorValues.mem_reached_trivialTorsors_of_transports`
* `LanglandsStatement.ProjectiveLine.mem_reached_smallVectors_of_transports`
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat DerivedGeometry DerivedGeometry.DeRhamLine.LinePoint HopfAlgebra
open HigherCat (liftFull reached)
open SSet (leftFibrations overFibreMap)
open InfinityCat.LeftLocalization InfinityCat.CatTransfer

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] {C : Type (u + 1)} [Category.{u} C]
  {P : C ⥤ CommAlgCat.{u} k} {X : Over (animatedAlgebras k : SSet.{u + 1})}
  (η : Over.mk (nerveMap P ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ X)

/-- The images of a morphism of points are transported into one another. -/
theorem transports_of_hom {R S : CommAlgCat.{u} k} (φ : R ⟶ S) {c d : C} (g : c ⟶ d)
    (hc : P.obj c = R) (hd : P.obj d = S) (hg : P.map g = eqToHom hc ≫ φ ≫ eqToHom hd.symm)
    {x : (pullback X.hom (SSet.const (X := Δ[0]) (discretePoint R))) _⦋0⦌}
    {y : (pullback X.hom (SSet.const (X := Δ[0]) (discretePoint S))) _⦋0⦌}
    (hx : (pullback.fst _ _ : _ ⟶ X.left).app _ x = η.left.app (op ⦋0⦌) (nerveEquiv.symm c))
    (hy : (pullback.fst _ _ : _ ⟶ X.left).app _ y = η.left.app (op ⦋0⦌) (nerveEquiv.symm d)) :
    Transports (discreteClass φ) x y := by
  subst hc hd
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hg
  subst hg
  refine Transports.of_edge _ (((nerve.edgeMk g).map η.left).ofEq hx.symm hy.symm) ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋1⦌))
    (nerve.edgeMk g).edge :).trans ?_
  refine congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌)) ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

namespace DeRhamLine.LinePoint

variable {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (Act : ActedFunctor G)
  (η : Over.mk (nerveMap (ActedFunctor.QuotientPoint.forget Act) ≫
    animatedAlgebras.ofAlgebraFunctor k) ⟶ X) (R : CommAlgCat.{u} k)

/-- The image of a point over an algebra. -/
theorem fst_app_pointsFamily (a : ActedFunctor.PointsOver Act R) :
    (pullback.fst _ _ : _ ⟶ X.left).app _
        ((pointsFamily R Act η).app (op ⦋0⦌) (nerveEquiv.symm a)) =
      η.left.app (op ⦋0⦌)
        (nerveEquiv.symm ((ActedFunctor.PointsOver.incl Act R).obj a)) := by
  have h : pointsFamily R Act η ≫ pullback.fst _ _ =
      nerveMap (ActedFunctor.PointsOver.incl Act R) ≫ η.left := pullback.lift_fst _ _ _
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) (nerveEquiv.symm a) :).trans
    (congrArg (η.left.app (op ⦋0⦌)) (nerveMap_app_mk₀ _ a))

/-- A map of quotients gives the points of the composite. -/
theorem pointsFamily_overFibreMap_comp {Y : Over (animatedAlgebras k : SSet.{u + 1})}
    (f : X ⟶ Y) :
    pointsFamily R Act η ≫ overFibreMap f _ = pointsFamily R Act (η ≫ f) := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f.left) (pullback.lift_fst _ _ _))).trans
    ((Category.assoc _ _ _).trans (pullback.lift_fst _ _ _).symm)

/-- Naturally equivalent families have their points in one component. -/
theorem π₀_mk_pointsFamily_eq {η₁ η₂ : Over.mk (nerveMap (ActedFunctor.QuotientPoint.forget Act) ≫
      animatedAlgebras.ofAlgebraFunctor k) ⟶ X}
    (h : AreNaturallyEquivalentOver X.hom η₁.left η₂.left)
    (a : ActedFunctor.PointsOver Act R) :
    SSet.π₀.mk ((pointsFamily R Act η₁).app (op ⦋0⦌) (nerveEquiv.symm a)) =
      SSet.π₀.mk ((pointsFamily R Act η₂).app (op ⦋0⦌) (nerveEquiv.symm a)) := by
  let c := (pointsFamily R Act (𝟙 _)).app (op ⦋0⦌) (nerveEquiv.symm a)
  have hc : ∀ f : Over.mk (nerveMap (ActedFunctor.QuotientPoint.forget Act) ≫
      animatedAlgebras.ofAlgebraFunctor k) ⟶ X,
      (overFibreMap f _).app _ c = (pointsFamily R Act f).app (op ⦋0⦌) (nerveEquiv.symm a) :=
    fun f ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pointsFamily_overFibreMap_comp Act _ R f) _)
      _ :).trans (by rw [Category.id_comp])
  rw [← hc, ← hc]
  exact (SSet.mapπ₀_mk _ _).symm.trans
    ((congrFun (mapπ₀_overFibreMap_eq h _) _).trans (SSet.mapπ₀_mk _ _))

end DeRhamLine.LinePoint

namespace TorsorValues

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- **A torsor over a square-zero extension that is trivial on the quotient is trivial.** -/
theorem mem_reached_trivialTorsors_of_transports [Algebra.Smooth k H] {BG : Prestack k}
    (η : classifyingPoints k H ⟶ BG.obj)
    {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (hψη : AreNaturallyEquivalentOver BG.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    {A T : CommAlgCat.{u} k} (φ : A ⟶ T) (hsurj : Function.Surjective φ.hom)
    (hsq : ∀ x y, φ.hom x = 0 → φ.hom y = 0 → x * y = 0)
    {x : (pullback BG.obj.hom (SSet.const (X := Δ[0]) (discretePoint A))) _⦋0⦌}
    {y : (pullback BG.obj.hom (SSet.const (X := Δ[0]) (discretePoint T))) _⦋0⦌}
    (hy : y ∈ reached (pointsFamily T (ActedFunctor.point (affineGroupFunctor k H)) η))
    (hx : Transports (discreteClass φ) x y) :
    x ∈ reached (pointsFamily A (ActedFunctor.point (affineGroupFunctor k H)) η) := by
  have := animatedAlgebras.quasicategory k
  let Pt := ActedFunctor.point (affineGroupFunctor k H)
  let η₀ : classifyingPoints k H ⟶ BG.obj :=
    ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ
  let v (R : CommAlgCat.{u} k) := nerveFiberToPullback (LocallyTrivialTorsor.forget k H) R ≫
    pullback.map (ClassicalPrestack.torsors k H).pointsProjection
      (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) BG.obj.hom
      (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
      ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
      ((SSet.const_comp _ _).trans (Category.id_comp _).symm)
  have hv : ∀ R, HigherCat.IsWeakEquivalence (v R) := fun R ↦
    (HigherCat.isWeakEquivalence_of_isIso _).comp (hψ R)
  have hvf : ∀ R (F : (LocallyTrivialTorsor.forget k H).Fiber R),
      (pullback.fst _ _ : _ ⟶ BG.obj.left).app _ ((v R).app (op ⦋0⦌) (nerveEquiv.symm F)) =
        ψ.left.app (op ⦋0⦌) (nerveEquiv.symm F.1) := fun R F ↦ by
    have h : v R ≫ pullback.fst _ _ = nerveMap Functor.Fiber.fiberInclusion ≫ ψ.left :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (pullback.lift_fst_assoc _ _ _ _))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌))
      (nerveEquiv.symm F) :).trans (congrArg (ψ.left.app (op ⦋0⦌)) (nerveMap_app_mk₀ _ F))
  have htriv : ∀ R (a : ActedFunctor.PointsOver Pt R),
      SSet.π₀.mk ((v R).app (op ⦋0⦌) (nerveEquiv.symm ((trivialInFiber H R).obj a))) =
        SSet.π₀.mk ((pointsFamily R Pt η).app (op ⦋0⦌) (nerveEquiv.symm a)) := fun R a ↦ by
    refine Eq.trans (congrArg SSet.π₀.mk (fibre_point_ext ?_))
      (π₀_mk_pointsFamily_eq Pt R (η₁ := η₀) hψη a)
    refine (hvf R _).trans ((fst_app_pointsFamily Pt η₀ R a).trans ?_).symm
    exact congrArg (ψ.left.app (op ⦋0⦌)) (nerveMap_app_mk₀ (torsorClassifyingFunctor k H) _)
  -- the torsor of the point and its base change
  obtain ⟨F', hF⟩ := (hv A).bijective_mapπ₀.2 (SSet.π₀.mk x)
  obtain ⟨F₀, rfl⟩ := SSet.π₀.mk_surjective F'
  obtain ⟨⟨S, hS⟩, rfl⟩ := nerveEquiv.symm.surjective F₀
  replace hF := (SSet.mapπ₀_mk _ _).symm.trans hF
  subst hS
  obtain ⟨S₁, m, hm⟩ := (ClassicalPrestack.torsors k H).exists_lift S φ
  have hm₀ : (LocallyTrivialTorsor.forget k H).IsHomLift φ m := hm
  have hS₁ : (LocallyTrivialTorsor.forget k H).obj S₁ = T :=
    IsHomLift.codomain_eq (LocallyTrivialTorsor.forget k H) φ m
  subst hS₁
  have hmφ : (LocallyTrivialTorsor.forget k H).map m = φ :=
    (IsHomLift.eq_of_isHomLift (LocallyTrivialTorsor.forget k H) φ m).symm
  have hm' : Transports (discreteClass φ)
      ((v _).app (op ⦋0⦌) (nerveEquiv.symm (⟨S, rfl⟩ : (LocallyTrivialTorsor.forget k H).Fiber _)))
      ((v _).app (op ⦋0⦌)
        (nerveEquiv.symm (⟨S₁, rfl⟩ : (LocallyTrivialTorsor.forget k H).Fiber _))) :=
    transports_of_hom (P := LocallyTrivialTorsor.forget k H) ψ φ m rfl rfl
      (by simpa using hmφ) (hvf _ _) (hvf _ _)
  obtain ⟨w, hw⟩ := hy
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective w
  have hiso := hm'.π₀_mk_eq BG.property (hx.congr BG.property hF.symm rfl)
  let _ : Groupoid.{u} ((LocallyTrivialTorsor.forget k H).Fiber
      ((LocallyTrivialTorsor.forget k H).obj S₁)) := fiberGroupoid _
  have := HigherCat.kanComplex_nerve_of_groupoid ((LocallyTrivialTorsor.forget k H).Fiber
    ((LocallyTrivialTorsor.forget k H).obj S₁))
  obtain ⟨i⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _
    ((hv _).bijective_mapπ₀.1 ((SSet.mapπ₀_mk _ _).trans
      ((hiso.trans (hw.symm.trans (htriv _ a).symm)).trans (SSet.mapπ₀_mk _ _).symm)))
  have hi := (nerve.homEquiv i).2
  let m' := m ≫ (nerve.homEquiv i).1
  have hbase : m'.base = φ := by
    have h := IsHomLift.fac' (LocallyTrivialTorsor.forget k H)
      (𝟙 ((LocallyTrivialTorsor.forget k H).obj S₁)) (nerve.homEquiv i).1
    refine ((LocallyTrivialTorsor.forget k H).map_comp m (nerve.homEquiv i).1).trans ?_
    exact (congrArg₂ (fun p q ↦ p ≫ q) hmφ (h.trans (eqToHom_id_eqToHom _ _))).trans
      (Category.comp_id φ)
  -- trivialisations lift
  have hker : IsNilpotent (RingHom.ker m'.base.hom.toRingHom) := ⟨2, by
    rw [hbase, pow_two]
    exact le_bot_iff.1 (Ideal.mul_le.2 fun p hp q hq ↦ Ideal.mem_bot.2 (hsq p q hp hq))⟩
  obtain ⟨τ, -⟩ := AffineTorsor.exists_lift_trivialisation (hbase ▸ hsurj) hker m'.map
    (AffineTorsor.trivialisation k H _)
  obtain ⟨t, -⟩ := AffineTorsor.exists_hom_trivial (AlgHom.id k S.base) τ
  let pt : ActedFunctor.PointsOver Pt S.base := ⟨PUnit.unit⟩
  let g : ((trivialInFiber H S.base).obj pt).1 ⟶ S := ⟨𝟙 S.base, t⟩
  have : (LocallyTrivialTorsor.forget k H).IsHomLift (𝟙 S.base) g :=
    IsHomLift.map (LocallyTrivialTorsor.forget k H) g
  refine ⟨nerveEquiv.symm pt, (htriv _ pt).symm.trans (Eq.trans ?_ hF)⟩
  exact (SSet.π₀.sound ((nerve.edgeMk (Functor.Fiber.homMk (LocallyTrivialTorsor.forget k H)
    S.base g : (trivialInFiber H S.base).obj pt ⟶
      (⟨S, rfl⟩ : (LocallyTrivialTorsor.forget k H).Fiber S.base))).map (v S.base))).trans rfl

end TorsorValues

end DerivedGeometry

namespace LanglandsStatement.ProjectiveLine

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The adjoint action fixes the origin. -/
theorem adjointActedFunctor_act_one (R : CommAlgCat.{u} k) (g : (affineGroupFunctor k H).obj R) :
    (adjointActedFunctor k H).act R g (1 : (pointReduction k H R).ker) =
      (1 : (pointReduction k H R).ker) :=
  ((zeroSection k H).equivariant R g PUnit.unit).symm

/-- **The points transported to the origin are small vectors.** Let a map from a stack under
`[g/G]` to `BG` identify what the points over `A` reach with what lies over the trivial torsors,
and let the points over `T` be components of the stack.  A point over `A` that is transported to
the origin over `T` is then reached by a vector killed by `φ`. -/
theorem mem_reached_smallVectors_of_quotientPoints [Algebra.Smooth k H] {BG : Prestack k}
    (η : classifyingPoints k H ⟶ BG.obj)
    {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (hψη : AreNaturallyEquivalentOver BG.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    {Q : Over (animatedAlgebras k : SSet.{u + 1})} (hQ : leftFibrations Q.hom)
    (η' : (adjointQuotient k H).animatedPoints ⟶ Q) (r : Q ⟶ BG.obj)
    {A T : CommAlgCat.{u} k} (φ : A ⟶ T) (hsurj : Function.Surjective φ.hom)
    (hsq : ∀ x y, φ.hom x = 0 → φ.hom y = 0 → x * y = 0)
    (hA : ∀ x, (overFibreMap r _).app _ x ∈
      reached (pointsFamily A (ActedFunctor.point (affineGroupFunctor k H)) η) →
      x ∈ reached (pointsFamily A (adjointActedFunctor k H) η'))
    (hT₀ : (overFibreMap r _).app _ ((pointsFamily T (adjointActedFunctor k H) η').app (op ⦋0⦌)
      (nerveEquiv.symm (⟨(1 : (pointReduction k H T).ker)⟩ :
        ActedFunctor.PointsOver (adjointActedFunctor k H) T))) ∈
        reached (pointsFamily T (ActedFunctor.point (affineGroupFunctor k H)) η))
    (hT : HigherCat.IsWeakEquivalence
      (liftFull (pointsFamily T (adjointActedFunctor k H) η') (HigherCat.app_mem_reached _)))
    {x : (pullback Q.hom (SSet.const (X := Δ[0]) (discretePoint A))) _⦋0⦌}
    (hx : Transports (discreteClass φ) x
      ((pointsFamily T (adjointActedFunctor k H) η').app (op ⦋0⦌)
        (nerveEquiv.symm (⟨(1 : (pointReduction k H T).ker)⟩ :
        ActedFunctor.PointsOver (adjointActedFunctor k H) T)))) :
    x ∈ reached (nerveMap (smallVectorsIncl H φ.hom) ≫
      pointsFamily A (adjointActedFunctor k H) η') := by
  have := animatedAlgebras.quasicategory k
  let Act := adjointActedFunctor k H
  obtain ⟨v, hv⟩ := hA x
    (TorsorValues.mem_reached_trivialTorsors_of_transports η hψ hψη φ hsurj hsq hT₀ (hx.map r))
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective v
  -- the image of the vector over the quotient
  let b : ActedFunctor.PointsOver Act T := ⟨(lieAlgebraFunctor k H).map φ a.point⟩
  let g : (ActedFunctor.PointsOver.incl Act A).obj a ⟶ (ActedFunctor.PointsOver.incl Act T).obj b :=
    { base := φ, elem := 1, act_map := by rw [map_one]; rfl }
  have htr := transports_of_hom (P := ActedFunctor.QuotientPoint.forget Act) η' φ g rfl rfl
    ((Category.comp_id φ).symm.trans (Category.id_comp _).symm)
    (fst_app_pointsFamily Act η' A a) (fst_app_pointsFamily Act η' T b)
  let o : ActedFunctor.PointsOver Act T := ⟨(1 : (pointReduction k H T).ker)⟩
  have hπ : SSet.π₀.mk ((pointsFamily T Act η').app _ (nerveEquiv.symm b)) =
      SSet.π₀.mk ((pointsFamily T Act η').app _ (nerveEquiv.symm o)) :=
    htr.π₀_mk_eq hQ (hx.congr hQ hv.symm rfl)
  have := kanComplex_fibre_of_leftFibration hQ (discretePoint T)
  let _ : Groupoid.{u} (ActedFunctor.PointsOver Act T) := ActedFunctor.PointsOver.groupoid
  have := HigherCat.kanComplex_nerve_of_groupoid (ActedFunctor.PointsOver Act T)
  obtain ⟨m⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ (hT.bijective_mapπ₀.1
    ((SSet.mapπ₀_mk _ _).trans ((HigherCat.π₀_mk_eq_of_fullSubcomplex hπ.symm).trans
      (SSet.mapπ₀_mk _ _).symm)))
  have hb : b.point = (1 : (pointReduction k H T).ker) :=
    ((nerve.homEquiv m).act_point.symm.trans
      (adjointActedFunctor_act_one T (nerve.homEquiv m).elem :))
  have ha : AlgHom.convMap H φ.hom (vectorForm a) = 0 := by
    refine Eq.trans (WithConv.ofConv_injective (LinearMap.ext fun h ↦
      (form_tangentVector_map φ a.point h).symm)) ?_
    exact (congrArg (fun t ↦ (tangentVector (R := T) t).form) hb).trans form_tangentVector_one
  refine ⟨nerveEquiv.symm (⟨a, ha⟩ : SmallVectors H φ.hom), ?_⟩
  refine Eq.trans (congrArg (fun t ↦ SSet.π₀.mk ((pointsFamily A Act η').app (op ⦋0⦌) t))
    (nerveMap_app_mk₀ (smallVectorsIncl H φ.hom) ⟨a, ha⟩)) hv

attribute [local instance] algebraRatOf

/-- **The points of the adjoint quotient stack transported to the origin are small vectors.** -/
theorem mem_reached_smallVectors_of_transports [CharZero k] [Algebra.Smooth k H]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {BG : Prestack k}
    {η : classifyingPoints k H ⟶ BG.obj} {Q : Over (animatedAlgebras k : SSet.{u + 1})}
    {η' : (adjointQuotient k H).animatedPoints ⟶ Q}
    (hη : SSet.IsUniversalMapTo IsDerivedStack η) (hη' : SSet.IsUniversalMapTo IsDerivedStack η')
    (hloop : ∀ R : TrivialTorsors k H, IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget BG.obj.left) ≫
        arrowSource BG.obj.left)
      ((torsorArrows η).app _ (universalPair R)))
    {A T : CommAlgCat.{u} k} (φ : A ⟶ T) (hsurj : Function.Surjective φ.hom)
    (hsq : ∀ x y, φ.hom x = 0 → φ.hom y = 0 → x * y = 0)
    {x : (pullback Q.hom (SSet.const (X := Δ[0]) (discretePoint A))) _⦋0⦌}
    (hx : Transports (discreteClass φ) x
      ((pointsFamily T (adjointActedFunctor k H) η').app (op ⦋0⦌)
        (nerveEquiv.symm (⟨(1 : (pointReduction k H T).ker)⟩ :
          ActedFunctor.PointsOver (adjointActedFunctor k H) T)))) :
    x ∈ reached (nerveMap (smallVectorsIncl H φ.hom) ≫
      pointsFamily A (adjointActedFunctor k H) η') := by
  obtain ⟨F, hF⟩ := exists_projection_adjointPoints hT hη hη' hloop
  obtain ⟨ψ, hψη, hψ⟩ := exists_torsorsMap_fibrewise hT hη hloop
  exact mem_reached_smallVectors_of_quotientPoints η hψ hψη hη'.1 η' F φ hsurj hsq
    (fun y ↦ ((hF A).2 y).2) (((hF T).2 _).1 (HigherCat.app_mem_reached _ _)) (hF T).1 hx

end LanglandsStatement.ProjectiveLine

end
