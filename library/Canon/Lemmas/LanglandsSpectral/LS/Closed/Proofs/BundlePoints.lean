import Canon.Lemmas.LanglandsSpectral.LS.Nilp.AnnihilatedImages
import Canon.Lemmas.LanglandsSpectral.LS.Proofs.FieldPointsOver
import Canon.Lemmas.LanglandsSpectral.LS.EvaluationChange
import Canon.Lemmas.LanglandsSpectral.RK1.ClassifyingRestriction
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.DiscreteDeformations

/-!
# The points of bundles with connection over all algebras

A classifying family of bundles with connection over all algebras is moved along a homotopy of
discrete algebras with constant simplicial algebras.  The resulting points lie over constant
vertices, the edge of a morphism of bundles takes evaluations to their composites, and every
value of a dg point in an algebra passes through the point of a bundle over that algebra.

## Main definitions

* `LanglandsSpectral.IsComparedBundlePoints`: the family and the points with their comparison.
* `LanglandsSpectral.bundlePoint`, `LanglandsSpectral.bundleMorphismClass`.

## Main results

* `LanglandsSpectral.exists_comparedBundlePoints_over`,
  `LanglandsSpectral.exists_comparedBundlePoints`
* `LanglandsSpectral.IsComparedBundlePoints.isEvaluationAlong_comp`
* `LanglandsSpectral.IsComparedBundlePoints.exists_bundle_of_eval`
* `LanglandsSpectral.IsComparedBundlePoints.exists_comparedFieldPoints`: the bundles over fields.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands DerivedGeometry InfinityCat LanglandsStatement
open DerivedGeometry.Prestack CommDGAlgCat
open InfinityCat.mappingFibration InfinityCat.LeftLocalization SSet.ArrowRetraction
open SSet (leftFibrations hoObj)

noncomputable section

namespace LanglandsSpectral

/-- **A weak equivalence on a fibre reaches every point of the fibre by an edge over it.** -/
theorem exists_edge_of_fibrePushforward {A B : SSet.{u}} [SSet.Quasicategory B] {P : Over A}
    {F : Over B} (hF : leftFibrations F.hom) (g : P.left ⟶ F.left) {w : A ⟶ B}
    (h : g ≫ F.hom = P.hom ≫ w) {a : A _⦋0⦌}
    (hfib : HigherCat.IsWeakEquivalence (mapOver.fibrePushforward g h (rfl : w.app _ a = _)))
    {y : F.left _⦋0⦌} (hy : F.hom.app _ y = w.app _ a) :
    ∃ x : P.left _⦋0⦌, P.hom.app _ x = a ∧
      ∃ r : SSet.Edge y (g.app _ x), F.hom.app _ r.edge = B.σ 0 (w.app _ a) := by
  have : SSet.KanComplex (pullback F.hom (SSet.const (X := Δ[0]) (w.app _ a))) :=
    InfinityCat.kanComplex_fibre_of_leftFibration hF _
  let v : (pullback F.hom (SSet.const (X := Δ[0]) (w.app _ a)) : SSet.{u}) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const y) (𝟙 _)
      ((SSet.const_comp _ _).trans ((congrArg SSet.const hy).trans (Category.id_comp _).symm)))
  obtain ⟨c, hc⟩ := hfib.bijective_mapπ₀.2 (SSet.π₀.mk v)
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨d⟩ := SSet.exists_edge_of_π₀_eq ((SSet.mapπ₀_mk _ _).symm.trans hc).symm
  refine ⟨(pullback.fst P.hom (SSet.const (X := Δ[0]) a)).app _ z, ?_,
    (d.map (pullback.fst _ _)).ofEq ?_ ?_, ?_⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := P.hom) (g := SSet.const (X := Δ[0]) a)) (op ⦋0⦌)) z).trans (SSet.const_app_vertex _ _)
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _)).trans (SSet.yonedaEquiv_const _))
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (show mapOver.fibrePushforward g h (rfl : w.app _ a = _) ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ g from pullback.lift_fst _ _ _) (op ⦋0⦌)) z
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := F.hom) (g := SSet.const (X := Δ[0]) (w.app _ a))) (op ⦋1⦌)) d.edge).trans
        (SSet.const_app_edge _ _)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]

/-- The bundles with connection over all algebras. -/
abbrev allBundles (X : Over (Spec (CommRingCat.of k))) [IsSeparated X.hom]
    [SmoothOfRelativeDimension 1 X.hom] (H : Type u) [CommRing H] [HopfAlgebra k H] :
    ObjectProperty (LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver
      (Spec (CommRingCat.of k)))) :=
  fun _ => True

/-- A bundle with connection among all of them. -/
abbrev allBundlesObj
    (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    (allBundles X H).FullSubcategory :=
  ⟨A, trivial⟩

variable {BG : Prestack k}

/-- The point of a bundle with connection under a map from bundles to points. -/
abbrev bundlePoint
    (g : (nerve (allBundles X H).FullSubcategory : SSet.{u + 1}) ⟶ (localSystems X BG).points)
    (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    (localSystems X BG).points _⦋0⦌ :=
  g.app (op ⦋0⦌) (ComposableArrows.mk₀ (allBundlesObj A))

/-- The class of the edge of a morphism of bundles with connection. -/
abbrev bundleMorphismClass
    (g : (nerve (allBundles X H).FullSubcategory : SSet.{u + 1}) ⟶ (localSystems X BG).points)
    {A B : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
    (m : A ⟶ B) : hoObj (bundlePoint g A) ⟶ hoObj (bundlePoint g B) :=
  SSet.edgeClass ((nerve.edgeMk (ObjectProperty.homMk m : allBundlesObj A ⟶ allBundlesObj B)).map g)

/-- The bundles over a field are all bundles over it. -/
theorem isEquivalence_fiber_fieldBundles (R : CommAlgCat.{u} k) (hR : IsField R) :
    (Functor.Fiber.inducedFunctor (p := propertyAlgebras (allBundles X H)) (S := R)
      (F := Functor.Fiber.fiberInclusion (p := propertyAlgebras (fieldBundles X H)) (S := R) ⋙
        ObjectProperty.ιOfLE (P := fieldBundles X H) (P' := allBundles X H) fun _ _ => trivial)
      (Functor.Fiber.fiberInclusion_comp_eq_const (p := propertyAlgebras (fieldBundles X H))
        (S := R))).IsEquivalence := by
  set Φ := Functor.Fiber.inducedFunctor (p := propertyAlgebras (allBundles X H)) (S := R)
    (F := Functor.Fiber.fiberInclusion (p := propertyAlgebras (fieldBundles X H)) (S := R) ⋙
      ObjectProperty.ιOfLE (P := fieldBundles X H) (P' := allBundles X H) fun _ _ => trivial)
    (Functor.Fiber.fiberInclusion_comp_eq_const (p := propertyAlgebras (fieldBundles X H))
      (S := R))
  have : Φ.EssSurj := ⟨fun A => ⟨⟨⟨A.1.obj, by
    have hA : A.1.obj.toBunPoint.algebra = R := A.2
    change IsField A.1.obj.toBunPoint.algebra
    rw [hA]
    exact hR⟩, A.2⟩, ⟨eqToIso (Subtype.ext rfl)⟩⟩⟩
  have : Φ.Faithful := ⟨fun {a b} f g e => Subtype.ext (ObjectProperty.hom_ext _
    (congrArg (fun z : Φ.obj a ⟶ Φ.obj b => z.1.hom) e))⟩
  have : Φ.Full := ⟨fun {a b} f => by
    let φ : a.1 ⟶ b.1 := ObjectProperty.homMk f.1.hom
    have := f.2
    exact ⟨⟨φ, IsHomLift.of_fac' _ _ _ a.2 b.2
      (IsHomLift.fac' (propertyAlgebras (allBundles X H)) (𝟙 R) f.1 :)⟩,
      Subtype.ext (ObjectProperty.hom_ext _ rfl)⟩⟩
  exact { }

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H]

/-- A classifying family of all bundles and their points over constant simplicial algebras, **with
their comparison**: both are weak equivalences on fibres and a homotopy from the family to the
points lies over a comparison of discrete and constant algebras. -/
structure IsComparedBundlePoints
    (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
    (ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left)
    (hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _))
    (f : Over.mk (nerveMap (propertyAlgebras (allBundles X H)) ≫
        animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj)
    (g : (nerve (allBundles X H).FullSubcategory : SSet.{u + 1}) ⟶ (localSystems X BG).points) :
    Prop where
  /-- The family classifies the torsors of the bundles. -/
  classifying : IsClassifyingFamily (propertyAlgebras (allBundles X H)) (ReductionPoint.forget X)
    ψ ρ hρ (LanglandsStatement.classicalPointsMap X) (propertyTorsors (allBundles X H)) f
  /-- The family is the whole fibre over every algebra. -/
  fibres : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
    (familyAt (propertyAlgebras (allBundles X H)) R Functor.Fiber.fiberInclusion
      Functor.Fiber.fiberInclusion_comp_eq_const f)
  /-- The points lie over constant simplicial algebras. -/
  proj_eq : g ≫ (localSystems X BG).proj =
    nerveMap (propertyAlgebras (allBundles X H)) ≫ constantPoints k
  /-- The points are the whole fibre over every constant algebra. -/
  fibrewise : ∀ c : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌,
    HigherCat.IsWeakEquivalence (mapOver.fibrePushforward
      (P := Over.mk (nerveMap (propertyAlgebras (allBundles X H))))
      (F := (localSystems X BG).obj) g proj_eq (rfl : (constantPoints k).app _ c = _))
  /-- The homotopy from the family to the points. -/
  comparison : ∃ (G : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k)
      (L : (nerve (allBundles X H).FullSubcategory : SSet.{u + 1}) ⊗ Δ[1] ⟶
        (localSystems X BG).points),
    SSet.ι₀ ≫ G = animatedAlgebras.ofAlgebraFunctor k ∧ SSet.ι₁ ≫ G = constantPoints k ∧
      IsInvertibleTransformation G ∧
      L ≫ (localSystems X BG).proj =
        nerveMap (propertyAlgebras (allBundles X H)) ▷ Δ[1] ≫ G ∧
      SSet.ι₀ ≫ L = f.left ∧ SSet.ι₁ ≫ L = g

/-- **The points of all bundles with connection exist over a given comparison** of discrete and
constant algebras, for a map of torsors that is a weak equivalence over algebras. -/
theorem exists_comparedBundlePoints_over
    {G : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k}
    (hG₀ : SSet.ι₀ ≫ G = animatedAlgebras.ofAlgebraFunctor k)
    (hG₁ : SSet.ι₁ ≫ G = constantPoints k) (hGi : IsInvertibleTransformation G)
    (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left)
    (hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _))
    (hρc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
      pullback.fst (schemeDeRham X).obj.hom (𝟙 _)) :
    ∃ f g, IsComparedBundlePoints (X := X) ψ ρ hρ f g ∧
      ∃ L : (nerve (allBundles X H).FullSubcategory : SSet.{u + 1}) ⊗ Δ[1] ⟶
          (localSystems X BG).points,
        L ≫ (localSystems X BG).proj = nerveMap (propertyAlgebras (allBundles X H)) ▷ Δ[1] ≫ G ∧
          SSet.ι₀ ≫ L = f.left ∧ SSet.ι₁ ≫ L = g := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨f, hf, hfR⟩ :=
    exists_classifyingFamily_connectionTorsors (allBundles X H) ψ hψ ρ hρ hρc
  let LS := localSystems X BG
  let r := nerveMap (propertyAlgebras (allBundles X H))
  have hq : leftFibrations LS.proj := LS.property
  have := hq.innerFibration
  have hw : f.left ≫ LS.proj = r ≫ animatedAlgebras.ofAlgebraFunctor k := Over.w f
  let Z : SSet.{u + 1} := nerve (allBundles X H).FullSubcategory
  obtain ⟨L, hL, -, hL₀⟩ := hq.exists_homotopy_lift (⊥ : Z.Subcomplex).ι (r ▷ Δ[1] ≫ G)
    (fst _ _ ≫ (⊥ : Z.Subcomplex).ι ≫ f.left) f.left
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim)
    (by rw [SSet.ι₀_comp_assoc, hG₀, hw])
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2.elim)
  have hL₁ : (SSet.ι₁ ≫ L) ≫ LS.proj = r ≫ constantPoints k := by
    rw [Category.assoc, hL, SSet.ι₁_comp_assoc, hG₁]
  exact ⟨f, SSet.ι₁ ≫ L, ⟨hf, fun R => hfR R fun _ _ => trivial, hL₁, fun c =>
    isWeakEquivalence_fibrePushforward_end hq (W := Over.mk r) G hGi L hL hG₀ hG₁ hL₀ rfl hw hL₁
      c (isWeakEquivalence_fibrePushforward_of_familyAt f (fun R => hfR R fun _ _ => trivial) c),
    G, L, hG₀, hG₁, hGi, hL, hL₀, rfl⟩, L, hL, hL₀, rfl⟩

/-- **The points of all bundles with connection exist**, over a map of torsors that is a weak
equivalence over algebras. -/
theorem exists_comparedBundlePoints
    (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left)
    (hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _))
    (hρc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
      pullback.fst (schemeDeRham X).obj.hom (𝟙 _)) :
    ∃ f g, IsComparedBundlePoints (X := X) ψ ρ hρ f g := by
  obtain ⟨G, hG₀, hG₁, hGi⟩ := areNaturallyEquivalent_ofAlgebraFunctor_const k
  obtain ⟨f, g, hg, -⟩ := exists_comparedBundlePoints_over (X := X) hG₀ hG₁ hGi ψ hψ ρ hρ hρc
  exact ⟨f, g, hg⟩

namespace IsComparedBundlePoints

variable {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  {ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
  {hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
  {f : Over.mk (nerveMap (propertyAlgebras (allBundles X H)) ≫
      animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj}
  {g : (nerve (allBundles X H).FullSubcategory : SSet.{u + 1}) ⟶ (localSystems X BG).points}
  (hg : IsComparedBundlePoints ψ ρ hρ f g)

include hg

/-- The point of a bundle lies over the constant simplicial algebra of its algebra. -/
theorem proj_bundlePoint
    (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    (localSystems X BG).proj.app _ (bundlePoint g A) = constantVertex A.toBunPoint.algebra :=
  (congrArg (fun φ => φ.app (op ⦋0⦌) (ComposableArrows.mk₀ (allBundlesObj A))) hg.proj_eq).trans
    (congrArg ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app _)
      (ComposableArrows.ext₀ rfl))

/-- **Evaluation composes with the edge of a morphism of bundles.** -/
theorem isEvaluationAlong_comp
    {A B : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
    (m : A ⟶ B) {v : (dgPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
    {h : hoObj v.1.1 ⟶ hoObj (bundlePoint g A)}
    {θ : zeroHomology (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ v)).1 →ₐ[k]
      A.toBunPoint.algebra}
    (hh : dgPoints.IsEvaluationAlong h θ) :
    dgPoints.IsEvaluationAlong (h ≫ bundleMorphismClass g m) (m.toBunHom.map.hom.comp θ) := by
  let m' : allBundlesObj A ⟶ allBundlesObj B := ObjectProperty.homMk m
  refine isEvaluationAlong_comp_constantEdge (hg.proj_bundlePoint B)
    ((nerve.edgeMk m').map g) m.toBunHom.map ?_ hh
  refine (congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ m')) hg.proj_eq).trans
    (congrArg ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋1⦌)) ?_)
  exact (congrArg _ (CategoryTheory.nerveMap_app_mk₁ _ m')).trans
    (CategoryTheory.nerveMap_app_mk₁ _ _)

/-- **Every point over a constant algebra is joined over that algebra to the point of a bundle.** -/
theorem exists_edge_bundlePoint {T : CommAlgCat.{u} k} {τ : (localSystems X BG).points _⦋0⦌}
    (hτ : (localSystems X BG).proj.app _ τ = constantVertex T) :
    ∃ (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
      (_ : A.toBunPoint.algebra = T) (r : SSet.Edge τ (bundlePoint g A)),
      (localSystems X BG).proj.app _ r.edge =
        (animatedAlgebras k).σ 0 (constantVertex T) := by
  let t : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌ := nerveEquiv.symm T
  have hc : (constantPoints k).app (op ⦋0⦌) t = constantVertex T :=
    congrArg ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app _) (ComposableArrows.ext₀ rfl)
  obtain ⟨x, hx, r, hr⟩ := exists_edge_of_fibrePushforward
    (P := Over.mk (nerveMap (propertyAlgebras (allBundles X H))))
    (F := (localSystems X BG).obj) (localSystems X BG).property g (w := constantPoints k)
    hg.proj_eq (a := t) (hg.fibrewise t) (y := τ) (hτ.trans hc.symm)
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  exact ⟨a.obj, congrArg nerveEquiv hx,
    r.ofEq rfl (congrArg (g.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)),
    hr.trans (congrArg _ hc)⟩

/-- **Every value of a dg point in an algebra passes through the point of a bundle over it.** -/
theorem exists_bundle_of_eval (v : (dgPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌)
    {T : CommAlgCat.{u} k}
    (π : zeroHomology (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ v)).1 →ₐ[k] T) :
    ∃ (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
      (e : A.toBunPoint.algebra ≃ₐ[k] T) (h : hoObj v.1.1 ⟶ hoObj (bundlePoint g A)),
      dgPoints.IsEvaluationAlong h (e.symm.toAlgHom.comp π) := by
  obtain ⟨τ, h, hh⟩ := exists_point_of_eval v π
  obtain ⟨hτ, -⟩ := id hh
  obtain ⟨A, rfl, r, hr⟩ := hg.exists_edge_bundlePoint hτ
  refine ⟨A, AlgEquiv.refl, h ≫ SSet.edgeClass r, ?_⟩
  refine isEvaluationAlong_comp_constantEdge (hg.proj_bundlePoint A) r (𝟙 _) ?_ hh
  rw [hr, CategoryTheory.Functor.map_id]
  exact (SSet.σ_naturality_apply (animatedAlgebras.ofSimplicialAlgebraFunctor k) 0 _).symm.trans
    (congrArg _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))

/-- **The bundles over fields**: the points restrict to compared points over fields. -/
theorem exists_comparedFieldPoints (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm))) :
    ∃ (f' : Over.mk (nerveMap (propertyAlgebras (fieldBundles X H)) ≫
          animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj)
      (e : (nerve (fieldBundles X H).FullSubcategory : SSet.{u + 1}) ⟶
        pullback (localSystems X BG).proj (fieldConstants k)),
      IsClassifyingFamily (propertyAlgebras (fieldBundles X H)) (ReductionPoint.forget X) ψ ρ hρ
          (LanglandsStatement.classicalPointsMap X) (propertyTorsors (fieldBundles X H)) f' ∧
        IsEquivalenceOver (nerveMap (toField X H)) (pullback.snd _ _) e ∧
        IsComparedFieldPoints ψ f' e ∧
        AreNaturallyEquivalent f'.left (e ≫ pullback.fst _ _) ∧
        e ≫ pullback.fst _ _ = nerveMap (ObjectProperty.ιOfLE (P := fieldBundles X H)
          (P' := allBundles X H) fun _ _ => trivial) ≫ g := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨G, L, hG₀, hG₁, hGi, hL, hL₀, hL₁⟩ := hg.comparison
  let LS := localSystems X BG
  have hq : leftFibrations LS.proj := LS.property
  have := hq.innerFibration
  have : SSet.Quasicategory (localSystems X BG).obj.left :=
    SSet.quasicategory_of_innerFibration LS.proj
  let i := ObjectProperty.ιOfLE (P := fieldBundles X H) (P' := allBundles X H) fun _ _ => trivial
  let f' : Over.mk (nerveMap (propertyAlgebras (fieldBundles X H)) ≫
      animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj :=
    restrictionMap (propertyAlgebras (allBundles X H)) i ≫ f
  have hf' : IsClassifyingFamily (propertyAlgebras (fieldBundles X H)) (ReductionPoint.forget X)
      ψ ρ hρ (LanglandsStatement.classicalPointsMap X) (propertyTorsors (fieldBundles X H)) f' :=
    isClassifyingFamily_comp hg.classifying i
  let L' : (nerve (fieldBundles X H).FullSubcategory : SSet.{u + 1}) ⊗ Δ[1] ⟶ LS.points :=
    nerveMap i ▷ Δ[1] ≫ L
  have hL' : L' ≫ LS.proj = nerveMap (propertyAlgebras (fieldBundles X H)) ▷ Δ[1] ≫ G := by
    rw [Category.assoc, hL, ← Category.assoc, ← comp_whiskerRight]
    rfl
  have hL'₀ : SSet.ι₀ ≫ L' = f'.left := by
    rw [SSet.ι₀_comp_assoc, hL₀]
    rfl
  have hL'₁ : SSet.ι₁ ≫ L' = nerveMap i ≫ g := by rw [SSet.ι₁_comp_assoc, hL₁]
  have hr : nerveMap (propertyAlgebras (fieldBundles X H)) =
      nerveMap (toField X H) ≫ nerveMap (fieldAlgebras k).ι := rfl
  have hproj : (SSet.ι₁ ≫ L') ≫ LS.proj = nerveMap (toField X H) ≫ fieldConstants k := by
    rw [Category.assoc, hL', SSet.ι₁_comp_assoc, hG₁]
    rfl
  let e := pullback.lift (f := LS.proj) (g := fieldConstants k) (SSet.ι₁ ≫ L')
    (nerveMap (toField X H)) hproj
  have hef : SSet.ι₁ ≫ L' = e ≫ pullback.fst _ _ := (pullback.lift_fst _ _ _).symm
  have hGk : IsInvertibleTransformation (nerveMap (fieldAlgebras k).ι ▷ Δ[1] ≫ G) := fun a => by
    rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]
    exact hGi _
  have hLk : L' ≫ LS.proj =
      nerveMap (toField X H) ▷ Δ[1] ≫ nerveMap (fieldAlgebras k).ι ▷ Δ[1] ≫ G := by
    rw [hL', hr, comp_whiskerRight, Category.assoc]
  have hwk : f'.left ≫ LS.proj = nerveMap (toField X H) ≫ nerveMap (fieldAlgebras k).ι ≫
      animatedAlgebras.ofAlgebraFunctor k := by
    rw [← Category.assoc, ← hr]
    exact Over.w f'
  have hfR : ∀ R : CommAlgCat.{u} k, IsField R → HigherCat.IsWeakEquivalence
      (familyAt (propertyAlgebras (fieldBundles X H)) R Functor.Fiber.fiberInclusion
        Functor.Fiber.fiberInclusion_comp_eq_const f') := fun R hR => by
    have := isEquivalence_fiber_fieldBundles (X := X) (H := H) R hR
    refine (congrArg HigherCat.IsWeakEquivalence ?_).mpr
      ((HigherCat.isWeakEquivalence_nerveMap_of_isEquivalence
        (Functor.Fiber.inducedFunctor (p := propertyAlgebras (allBundles X H)) (S := R)
          (F := Functor.Fiber.fiberInclusion (p := propertyAlgebras (fieldBundles X H)) (S := R) ⋙
            i)
          (Functor.Fiber.fiberInclusion_comp_eq_const (p := propertyAlgebras (fieldBundles X H))
            (S := R)))).comp (hg.fibres R))
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc]
    refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_
      (congrArg (fun q => nerveMap _ ≫ q) (pullback.lift_fst _ _ _)).symm)
    rfl
  refine ⟨f', e, hf', ?_, ⟨hψ, G, L', hG₀, hG₁, hGi, hL', hL'₀, hef⟩,
    ⟨L', hL'₀, hef, fun x => (InfinityCat.isInvertibleEdge_iff_edge _).2
      (hq.isInvertibleEdge_of_map ?_)⟩, hef.symm.trans hL'₁⟩
  · exact isEquivalenceOver_lift_end (A := nerve (fieldAlgebras k).FullSubcategory) hq
      (W := Over.mk (nerveMap (toField X H))) leftFibrations_toField
      (nerveMap (fieldAlgebras k).ι ▷ Δ[1] ≫ G) hGk
      (w₀ := nerveMap (fieldAlgebras k).ι ≫ animatedAlgebras.ofAlgebraFunctor k)
      (w₁ := fieldConstants k) (by rw [SSet.ι₀_comp_assoc, hG₀])
      (by rw [SSet.ι₁_comp_assoc, hG₁]; rfl) L' hLk hL'₀ hwk hproj
      (isWeakEquivalence_fibrePushforward_fields f' hfR hwk)
  · change (animatedAlgebras k).IsInvertibleEdge
      (LS.proj.app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 _) ≫ L')))
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hL', ← Category.assoc, lift_whiskerRight,
      SSet.const_comp]
    exact (InfinityCat.isInvertibleEdge_iff_edge _).1 (hGi _)

end IsComparedBundlePoints

end LanglandsSpectral

end
