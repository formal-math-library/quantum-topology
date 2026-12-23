import Canon.DerivedGeometry.ZariskiOpen
import Canon.Lemmas.InfinityCat.LeftFibrationWeakPushout
import Canon.Lemmas.LanglandsSpectral.LS.ShiftPushforward

/-!
# Images of deformations along maps of prestacks

A map of prestacks `F : Y' ⟶ Y` keeps evaluations, so it takes a deformation over `K ⊕ V[1]` of a
point `σ'` to deformations of any point `σ` with a map from the image of `σ'` over the identity of
`K`, and takes pushforwards to pushforwards.

## Main definitions

* `LanglandsSpectral.ShiftDeformation.IsImage`: a deformation is the image of another.

## Main results

* `LanglandsSpectral.isEvaluationAlong_map`: evaluations are kept;
* `LanglandsSpectral.exists_isImage`, `LanglandsSpectral.ShiftDeformation.IsImage.isPushforward`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack CommDGAlgCat
open SSet.Truncated.HomotopyCategory (homMk)
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {Y Y' : Prestack k} (F : Y' ⟶ Y)

/-- A map of prestacks keeps the rings of points. -/
theorem pointRing_points (x : Y'.points _⦋0⦌) :
    pointRing (animatedAlgebras.piZero k) Y.proj ((Hom.points F).app _ x) =
      pointRing (animatedAlgebras.piZero k) Y'.proj x :=
  congrArg nerveEquiv (congrArg ((animatedAlgebras.piZero k).app _)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w F.hom) (op ⦋0⦌)) x))

/-- A map of prestacks keeps the maps of rings of edges. -/
theorem pointMap_points {x y : Y'.points _⦋0⦌} (e : Edge x y) :
    pointMap (animatedAlgebras.piZero k) Y.proj (e.map (Hom.points F)) ≫
        eqToHom (pointRing_points F y) =
      eqToHom (pointRing_points F x) ≫ pointMap (animatedAlgebras.piZero k) Y'.proj e := by
  have key : ∀ {S : SSet.{u + 1}} {D : Type (u + 1)} [Category.{u} D] (m m' : S ⟶ nerve D)
      (_ : m = m') {a b : S _⦋0⦌} (g : Edge a b)
      (p : nerveEquiv (m.app _ b) = nerveEquiv (m'.app _ b))
      (q : nerveEquiv (m.app _ a) = nerveEquiv (m'.app _ a)),
      nerve.homEquiv (g.map m) ≫ eqToHom p = eqToHom q ≫ nerve.homEquiv (g.map m') := by
    rintro S D _ m _ rfl a b g p q
    simp
  exact key _ _ (Over.w_assoc F.hom (animatedAlgebras.piZero k)) e (pointRing_points F y)
    (pointRing_points F x)

/-- The rings of a dg point and of its image are identified compatibly. -/
theorem eqToHom_pointRingEquiv_map [Algebra ℚ k] (v : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌)
    (p : pointRing (animatedAlgebras.piZero k) Y.proj ((dgPointsMap F).app _ v).1.1 =
      pointRing (animatedAlgebras.piZero k) Y'.proj v.1.1)
    (z : zeroHomology (algebraOf ((dgPoints.algebra Y').app _ v)).1) :
    (eqToHom p).hom (dgPoints.pointRingEquiv ((dgPointsMap F).app _ v) z) =
      dgPoints.pointRingEquiv v z := by
  obtain ⟨a, rfl⟩ : ∃ a, CommDGAlgCat.toZeroHomology _ a = z := Ideal.Quotient.mk_surjective z
  exact eq_of_heq ((eqToHom_apply_heq _ _).trans
    ((dgPoints.piZeroEquiv_heq ((dgPointsMap F).app _ v) a).trans
      (dgPoints.piZeroEquiv_heq v a).symm))

variable [Algebra ℚ k] {K : CommAlgCat.{u} k}

omit [Algebra ℚ k] in
/-- The image of a point over a constant algebra lies over it. -/
theorem proj_map_eq_constantVertex {σ' : Y'.points _⦋0⦌}
    (hσ : Y'.proj.app _ σ' = constantVertex K) :
    Y.proj.app _ ((Hom.points F).app _ σ') = constantVertex K :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w F.hom) (op ⦋0⦌)) σ').trans hσ

/-- The constants of two points over one constant algebra are identified compatibly. -/
theorem eqToHom_constantEquiv {σ : Y.points _⦋0⦌} {σ' : Y'.points _⦋0⦌}
    (hσ : Y.proj.app _ σ = constantVertex K) (hσ' : Y'.proj.app _ σ' = constantVertex K)
    (p : pointRing (animatedAlgebras.piZero k) Y.proj σ =
      pointRing (animatedAlgebras.piZero k) Y'.proj σ') (c : K) :
    (eqToHom p).hom (constantEquiv hσ c) = constantEquiv hσ' c := by
  rw [constantEquiv_apply, constantEquiv_apply]
  exact eq_of_heq ((eqToHom_apply_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))

omit [Algebra ℚ k] in
/-- A square of rings with invertible sides transports a value. -/
theorem apply_eq_of_square {A B A' B' : CommAlgCat.{u} k} {f : A ⟶ B} {g : A' ⟶ B'}
    (p : A = A') (q : B = B') (h : f ≫ eqToHom q = eqToHom p ≫ g) {a : A} {a' : A'} {b : B}
    {b' : B'} (ha : (eqToHom p).hom a = a') (hg : g.hom a' = b') (hb : (eqToHom q).hom b = b') :
    f.hom a = b := by
  subst p q
  obtain rfl : f = g := by simpa using h
  exact ((congrArg f.hom ha).trans hg).trans hb.symm

/-- An edge with the map of rings of an evaluation up to identifications has that evaluation. -/
theorem isEvaluationAlong_of_square {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {τ : Y.points _⦋0⦌}
    (hτ : Y.proj.app _ τ = constantVertex K) (g : Edge w.1.1 τ)
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K}
    {A B : CommAlgCat.{u} k} (p : pointRing (animatedAlgebras.piZero k) Y.proj w.1.1 = A)
    (q : pointRing (animatedAlgebras.piZero k) Y.proj τ = B) {g' : A ⟶ B}
    (h : pointMap (animatedAlgebras.piZero k) Y.proj g ≫ eqToHom q = eqToHom p ≫ g')
    (a : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 → A) (b : K → B)
    (ha : ∀ z, (eqToHom p).hom (dgPoints.pointRingEquiv w z) = a z)
    (hb : ∀ c, (eqToHom q).hom (constantEquiv hτ c) = b c)
    (hg : ∀ z, g'.hom (a z) = b (θ z)) : dgPoints.IsEvaluationAlong (edgeClass g) θ := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  refine (isEvaluationAlong_iff hτ).2 fun z => ?_
  exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (pointRingFunctor_map_homMk _ _ g))
      _).trans
    (apply_eq_of_square p q h (ha z) (hg z) (hb _))

/-- The values of the map of rings along an edge with an evaluation. -/
theorem pointMap_eq_of_isEvaluationAlong {w : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌}
    {τ : Y'.points _⦋0⦌} (hτ : Y'.proj.app _ τ = constantVertex K) (g : Edge w.1.1 τ)
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y').app _ w)).1 →ₐ[k] K}
    (h : dgPoints.IsEvaluationAlong (edgeClass g) θ)
    (z : zeroHomology (algebraOf ((dgPoints.algebra Y').app _ w)).1) :
    (pointMap (animatedAlgebras.piZero k) Y'.proj g).hom (dgPoints.pointRingEquiv w z) =
      constantEquiv hτ (θ z) := by
  have := animatedAlgebras.quasicategory k
  have := Y'.property.innerFibration
  have : Quasicategory Y'.points := quasicategory_of_innerFibration Y'.proj
  exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (pointRingFunctor_map_homMk _ _ g))
      _).symm.trans
    ((isEvaluationAlong_iff hτ).1 h z)

/-- **A map of prestacks keeps evaluations.** -/
theorem isEvaluationAlong_map {σ' : Y'.points _⦋0⦌} {v : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌}
    {h : hoObj v.1.1 ⟶ hoObj σ'}
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y').app _ v)).1 →ₐ[k] K}
    (hh : dgPoints.IsEvaluationAlong h θ) :
    dgPoints.IsEvaluationAlong (w := (dgPointsMap F).app _ v) (imageClass (Hom.points F) h) θ := by
  have := animatedAlgebras.quasicategory k
  have := Y'.property.innerFibration
  have : Quasicategory Y'.points := quasicategory_of_innerFibration Y'.proj
  obtain ⟨hσ, -⟩ := id hh
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq h
  exact isEvaluationAlong_of_square (w := (dgPointsMap F).app _ v)
    (proj_map_eq_constantVertex F hσ) (e.map (Hom.points F)) (pointRing_points F v.1.1)
    (pointRing_points F σ') (pointMap_points F e) (fun z => dgPoints.pointRingEquiv v z)
    (fun c => constantEquiv hσ c) (eqToHom_pointRingEquiv_map F v _)
    (eqToHom_constantEquiv (proj_map_eq_constantVertex F hσ) hσ _)
    (pointMap_eq_of_isEvaluationAlong hσ e hh)

variable {V : Type u} [AddCommGroup V] [Module k V] [Module K V] [Module Kᵐᵒᵖ V]
  [IsCentralScalar K V] [IsScalarTower k K V] {σ : Y.points _⦋0⦌} {σ' : Y'.points _⦋0⦌}
  (m : hoObj ((Hom.points F).app _ σ') ⟶ hoObj σ)

/-- The deformation `d` of `σ` is the image along `F` and `m` of the deformation `d'` of `σ'`. -/
def ShiftDeformation.IsImage (d' : ShiftDeformation K V σ') (d : ShiftDeformation K V σ) : Prop :=
  d.IsPushforward (x := (dgPointsMap F).app _ (resolvedDGPoint d'.point))
    (imageClass (Hom.points F) d'.map ≫ m) (resolutionProj _)

variable {F m}

/-- **Images of pushforwards are pushforwards.** -/
theorem ShiftDeformation.IsImage.isPushforward {d' : ShiftDeformation K V σ'}
    {d : ShiftDeformation K V σ} (hd : d'.IsImage F m d)
    {v : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌} {h : hoObj v.1.1 ⟶ hoObj σ'}
    {G : (algebraOf ((dgPoints.algebra Y').app _ v)).1 ⟶ squareZeroShift k K V 1}
    (hd' : d'.IsPushforward h G) :
    d.IsPushforward (x := (dgPointsMap F).app _ v) (imageClass (Hom.points F) h ≫ m) G := by
  obtain ⟨φ, g, rfl, hg, rfl⟩ := hd'
  obtain ⟨E, hE, rfl⟩ := exists_dgEdge (v := v) (w := resolvedDGPoint d'.point) φ g hg
  exact (congrArg (fun a => d.IsPushforward (x := (dgPointsMap F).app _ v) a _)
    ((congrArg (· ≫ m) (imageClass_comp (Hom.points F) _ _)).trans (Category.assoc _ _ _))).mpr
    (isPushforward_comp_edge (E.map (dgPointsMap F)) hE hd)

/-- **Images exist.** -/
theorem exists_isImage
    (hm : ∀ (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
      (h : hoObj w.1.1 ⟶ hoObj ((Hom.points F).app _ σ'))
      (θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K),
      dgPoints.IsEvaluationAlong h θ → dgPoints.IsEvaluationAlong (h ≫ m) θ)
    (d' : ShiftDeformation K V σ') : ∃ d : ShiftDeformation K V σ, d'.IsImage F m d :=
  exists_isPushforward _ (hm _ _ _ (isEvaluationAlong_map F d'.isEvaluation))

end LanglandsSpectral

end
