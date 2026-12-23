import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.SchemePointsSheaf
import Canon.Lemmas.DerivedGeometry.MapOfAlgebraEdge
import Canon.Lemmas.DerivedGeometry.SingularSupport.PullbackClass
import Canon.Lemmas.InfinityCat.LocalAlongInjective
import Canon.Lemmas.LanglandsTheory.LocalSystem.MapEvaluation
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpotentPoints
import Canon.Lemmas.LanglandsStatement.LocalSystems.PointSmoothPoint
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartExtension

/-!
# The global nilpotent cone lies over the image of the classifying map

On `Spec k` local systems with values in the line are the line.  For a map of the classifying
prestack of any group through one `k`-point of the line the reductions to parabolic subgroups
reach that point only: maps out of their classifying stacks into the stack of functions on
algebras of components agree with the constant one, so the coordinate is a constant on them.  So
the zero section over another closed point is outside the cone.

## Main results

* `LanglandsTheory.areNaturallyEquivalentOver_comp_of_isInducedClassifyingMap`
* `LanglandsTheory.exists_zeroSection_notMem_nilpotentSupport`
-/

universe u

open CategoryTheory Simplicial Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  MonoidalCategory CartesianMonoidalCategory Limits LanglandsStatement
open InfinityCat (mappingFibration nerveElements elementsOverVertex baseHom baseObject)
open CommDGAlgCat (zeroCycles zeroHomology zeroHomologyMap)
open DerivedGeometry.animatedAlgebras (piZero)

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [CommRing k]

/-- A map induced on classifying stacks from one that factors through a point agrees, after a map
to a derived stack, with the constant map at that point. -/
theorem areNaturallyEquivalentOver_comp_of_isInducedClassifyingMap {H H' : Type u} [CommRing H]
    [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'] {ρ : H →ₐc[k] H'} {Z Z' W : Prestack k}
    {η' : classifyingPoints k H' ⟶ Z'.obj} (hη' : IsClassifyingStack k H' η')
    (π : Prestack.point k ⟶ Z) {f : Z' ⟶ Z}
    (hf : IsInducedClassifyingMap ρ η'
      (Over.homMk (classifyingPoints k H).hom (Category.comp_id _) ≫ π.hom) f)
    (hW : IsDerivedStack W.obj) (c : Z ⟶ W) :
    InfinityCat.AreNaturallyEquivalentOver W.proj (f.hom.left ≫ c.hom.left)
      (Z'.proj ≫ π.hom.left ≫ c.hom.left) := by
  have := animatedAlgebras.quasicategory k
  let g : Z'.obj ⟶ W.obj := Over.homMk Z'.proj (Category.comp_id _) ≫ π.hom ≫ c.hom
  refine (hη'.2.2 W.obj W.property hW).areNaturallyEquivalentOver W.property
    (f := f.hom ≫ c.hom) (f' := g) ?_
  have h := InfinityCat.areNaturallyEquivalentOver_comp_overHom W.property c.hom hf
  have el : (classifyingPointsMap ρ).left ≫ (classifyingPoints k H).hom =
      η'.left ≫ Z'.proj :=
    (Over.w (classifyingPointsMap ρ)).trans (Over.w η').symm
  simp only [Over.comp_left, Category.assoc, g] at h ⊢
  have el' : (classifyingPointsMap ρ).left ≫ (classifyingPoints k H).hom ≫ π.hom.left ≫
      c.hom.left = η'.left ≫ Z'.proj ≫ π.hom.left ≫ c.hom.left :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ π.hom.left ≫ c.hom.left) el).trans
      (Category.assoc _ _ _))
  exact (congrArg (InfinityCat.AreNaturallyEquivalentOver W.proj
    (η'.left ≫ f.hom.left ≫ c.hom.left)) el').mp h

/-- The algebra of the line. -/
private abbrev coordinates (k : Type u) [CommRing k] : CommAlgCat.{u} k :=
  CommAlgCat.of k (MvPolynomial (Fin 1) k)

/-- The stack of functions on algebras of components: the points of the line over them. -/
private abbrev functions (k : Type u) [CommRing k] : Prestack k :=
  ⟨nerveElements (piZero k)
    (largeSchemePoints ((algSpec (CommRingCat.of k)).obj (op (coordinates k)))),
    InfinityCat.leftFibrations_elementsOver _ _⟩

/-- An element of an algebra as a point of the line. -/
private def element {R : CommAlgCat.{u} k} (r : R) :
    (largeSchemePoints ((algSpec (CommRingCat.of k)).obj (op (coordinates k)))).obj R :=
  ⟨LanglandsTheory.pointsOfSpecEquiv (coordinates k) R
    (CommAlgCat.ofHom (MvPolynomial.aeval fun _ => r))⟩

private theorem map_element {R S : CommAlgCat.{u} k} (h : R ⟶ S) (r : R) :
    (largeSchemePoints ((algSpec (CommRingCat.of k)).obj (op (coordinates k)))).map h (element r) =
      element (h.hom r) := by
  refine ULift.ext _ _ ?_
  have e : CommAlgCat.ofHom (MvPolynomial.aeval fun _ : Fin 1 => h.hom r) =
      CommAlgCat.ofHom (MvPolynomial.aeval fun _ : Fin 1 => r) ≫ h :=
    CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun i => by simp)
  rw [element, element, e]
  exact ((algSpec (CommRingCat.of k)).map_comp h.op
    (CommAlgCat.ofHom (MvPolynomial.aeval fun _ : Fin 1 => r)).op).symm

private theorem element_injective {R : CommAlgCat.{u} k} :
    Function.Injective (element (k := k) (R := R)) := fun r r' h => by
  have := congrArg (fun φ : coordinates k ⟶ R => φ.hom (MvPolynomial.X (0 : Fin 1)))
    ((LanglandsTheory.pointsOfSpecEquiv (coordinates k) R).injective (congrArg ULift.down h))
  simpa using this

private theorem element_surjective {R : CommAlgCat.{u} k} :
    Function.Surjective (element (k := k) (R := R)) := fun a => by
  obtain ⟨φ, hφ⟩ := (LanglandsTheory.pointsOfSpecEquiv (coordinates k) R).surjective a.down
  refine ⟨φ.hom (MvPolynomial.X 0), ULift.ext _ _ (Eq.trans ?_ hφ)⟩
  refine congrArg (LanglandsTheory.pointsOfSpecEquiv (coordinates k) R)
    (CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun i => ?_))
  rw [Subsingleton.elim i 0]
  exact MvPolynomial.aeval_X _ _

/-- Every point of the stack of functions is an element of the components of its algebra. -/
private theorem exists_element (w : (functions k).points _⦋0⦌)
    {s : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌} (hs : (functions k).proj.app _ w = s) :
    ∃ a : (baseObject (piZero k) s : CommAlgCat.{u} k),
      w = elementsOverVertex (piZero k) _ s (element a) := by
  obtain ⟨a, ha⟩ := InfinityCat.exists_eq_elementsOverVertex (piZero k) _ w hs
  obtain ⟨a, rfl⟩ := element_surjective a
  exact ⟨a, ha⟩

/-- An edge of the stack of functions takes the element to its image. -/
private theorem hom_eq_of_edge {s s' : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌}
    {a : (baseObject (piZero k) s : CommAlgCat.{u} k)}
    {a' : (baseObject (piZero k) s' : CommAlgCat.{u} k)}
    {w w' : (functions k).points _⦋0⦌}
    (hw : w = elementsOverVertex (piZero k) _ s (element a))
    (hw' : w' = elementsOverVertex (piZero k) _ s' (element a'))
    (E : SSet.Edge w w') (ε : SSet.Edge s s')
    (hE : (functions k).proj.app _ E.edge = ε.edge) :
    (baseHom (piZero k) ε).hom a = a' :=
  element_injective ((map_element _ _).symm.trans
    (InfinityCat.map_eq_of_elementsOver_edge (piZero k) _ ε E.edge hE
      ((InfinityCat.vertexOf_zero_one _).trans (E.src_eq.trans hw))
      ((InfinityCat.vertexOf_edge_one _).trans (E.tgt_eq.trans hw'))))

/-- A map takes base edges to base edges. -/
private theorem proj_app {Y Y' : Prestack k} (F : Y ⟶ Y') {n : SimplexCategoryᵒᵖ}
    (x : Y.points.obj n) : Y'.proj.app n (F.hom.left.app n x) = Y.proj.app n x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w F.hom) n) x

private theorem app_app_of_comp_eq_id {S T : SSet.{u + 1}} {a : S ⟶ T} {b : T ⟶ S}
    (h : a ≫ b = 𝟙 S) {n : SimplexCategoryᵒᵖ} (x : S.obj n) : b.app n (a.app n x) = x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h n) x

/-- An edge to the image of a point over dg algebras is carried by a commuting square of maps to
an edge to the image of its value, over the same edge of algebras. -/
private theorem exists_edge_of_comp_eq {Y Y' Z Z' : Prestack k} {F : Y' ⟶ Y} {ev : Y ⟶ Z}
    {ev' : Y' ⟶ Z'} {f : Z' ⟶ Z} (hF : F.hom ≫ ev.hom = ev'.hom ≫ f.hom)
    {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {w' : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌}
    (e : SSet.Edge w ((dgPointsMap F).app _ w')) :
    ∃ E : SSet.Edge (ev.hom.left.app _ w.1.1) (f.hom.left.app _ (ev'.hom.left.app _ w'.1.1)),
      Z.proj.app _ E.edge = (toAnimated k).app _ ((dgPoints.algebra Y).app _ e.edge) :=
  ⟨((e.map ((dgPoints Y).ι ≫ fst _ _)).map ev.hom.left).ofEq rfl
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg CommaMorphism.left hF) (op ⦋0⦌)) w'.1.1),
    (proj_app ev _).trans e.edge.2⟩

/-- The coordinate of the line. -/
private def coordinate (k : Type u) [CommRing k] : zeroCycles (polynomialDGAlgebra k 1).1 :=
  ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 1) k), CommDGAlgCat.mem_degreeZeroDeg_zero _, rfl⟩

/-- If two maps to the stack of functions agree, one sends an edge out of a point with element `t`
to the image of `t`, and the other factors through a point with constant element `r`, then the
image of `t` is `r`. -/
private theorem baseHom_eq_algebraMap {Z Z' : Prestack k} (π : Prestack.point k ⟶ Z)
    (c : Z ⟶ functions k) {f : Z' ⟶ Z}
    (hfg : InfinityCat.AreNaturallyEquivalentOver (functions k).proj (f.hom.left ≫ c.hom.left)
      (Z'.proj ≫ π.hom.left ≫ c.hom.left))
    {A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌}
    {t : (baseObject (piZero k) A : CommAlgCat.{u} k)} {z : Z.points _⦋0⦌}
    (hz : c.hom.left.app _ z = elementsOverVertex (piZero k) _ A (element t))
    {r : k} (hr : ∀ (A' : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌),
      c.hom.left.app _ (π.hom.left.app _ A') =
        elementsOverVertex (piZero k) _ A' (element (algebraMap k _ r)))
    {u' : Z'.points _⦋0⦌} {A' : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌}
    (hu : Z'.proj.app _ u' = A') (E : SSet.Edge z (f.hom.left.app _ u'))
    (ε : SSet.Edge A A') (hE : Z.proj.app _ E.edge = ε.edge) :
    (baseHom (piZero k) ε).hom t = algebraMap k _ r := by
  subst hu
  obtain ⟨af, haf⟩ := exists_element (c.hom.left.app _ (f.hom.left.app _ u'))
    ((proj_app c _).trans (proj_app f u'))
  have h₁ : (baseHom (piZero k) ε).hom t = af :=
    hom_eq_of_edge hz haf (E.map c.hom.left) ε ((proj_app c E.edge).trans hE)
  obtain ⟨T, T₀, T₁, hT, -⟩ := hfg.exists_invertibleTransformation
  have h₂ := hom_eq_of_edge haf (hr (Z'.proj.app _ u'))
    (InfinityCat.MapEdge.component T T₀ T₁ u') (SSet.Edge.id _)
    ((SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      ((Category.assoc _ _ _).trans (congrArg (lift (SSet.const u') (𝟙 Δ[1]) ≫ ·) hT))).trans
        ((InfinityCat.component_fst_comp _ u').trans (Eq.trans
          (congrArg ((animatedAlgebras k).σ 0) ((proj_app c _).trans (proj_app f u')))
          (SSet.Edge.id_edge _).symm))))
  have hbase : baseHom (piZero k) (SSet.Edge.id (Z'.proj.app _ u')) = 𝟙 _ := by
    rw [baseHom, SSet.Edge.map_id]
    exact nerve.homEquiv_id _
  rw [hbase] at h₂
  exact h₁.trans h₂

section Field

variable (k : Type u) [Field k]

/-- The discrete animated algebra of the ground field. -/
private abbrev ground : (animatedAlgebras k) _⦋0⦌ :=
  AffineOpenPoints.discrete (CommAlgCat.of k k)

private theorem isStronglyInitial_ground : InfinityCat.IsStronglyInitial (ground k) :=
  (congrArg InfinityCat.IsStronglyInitial (congrArg
    ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))).mpr
      (isStronglyInitial_ofAlgebraFunctor_ground k)

variable {k} in
/-- An algebra isomorphic to the ground field consists of scalars. -/
private theorem exists_eq_algebraMap {R : CommAlgCat.{u} k} (ι : R ≅ CommAlgCat.of k k) (r₀ : R) :
    ∃ r : k, r₀ = algebraMap k R r :=
  let e := CommAlgCat.algEquivOfIso ι
  ⟨(e r₀ : k), e.injective (e.commutes (e r₀ : k)).symm⟩

/-- A map from the point to the stack of functions has a constant element. -/
private theorem exists_constant_element {Z : Prestack k} (π : Prestack.point k ⟶ Z)
    (c : Z ⟶ functions k) :
    ∃ r : k, ∀ A' : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌,
      c.hom.left.app _ (π.hom.left.app _ A') =
        elementsOverVertex (piZero k) _ A' (element (algebraMap k _ r)) := by
  obtain ⟨r₀, hr₀⟩ := exists_element (c.hom.left.app _ (π.hom.left.app _ (ground k)))
    ((proj_app c _).trans (proj_app π (ground k)))
  obtain ⟨r, rfl⟩ :=
    exists_eq_algebraMap (piZeroOfAlgebraIso (CommAlgCat.of k k)) r₀
  refine ⟨r, fun A' => ?_⟩
  obtain ⟨e₁⟩ := (isStronglyInitial_ground k).nonempty_edge A'
  obtain ⟨a, ha⟩ := exists_element (c.hom.left.app _ (π.hom.left.app _ A'))
    ((proj_app c _).trans (proj_app π A'))
  rw [ha, ← hom_eq_of_edge hr₀ ha (e₁.map (π.hom.left ≫ c.hom.left)) e₁
    ((proj_app c _).trans (proj_app π e₁.edge))]
  refine congrArg _ (congrArg element ?_)
  exact AlgHom.commutes _ _

variable [Algebra ℚ k]

/-- Along an edge of algebras the class of a cycle of degree zero goes to the constant `r` only if
its image in `H₀` is `r`. -/
private theorem zeroHomologyMap_eq_algebraMap {R R' : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (φ : R.1 ⟶ R'.1) (x : zeroCycles R.1) (r : k)
    (h : (baseHom (piZero k) ((algebraEdge φ).map (toAnimated k))).hom
      (piZeroClass (algebraVertex R) (0 : Fin 1) x) = algebraMap k _ r) :
    zeroHomologyMap φ (CommDGAlgCat.toZeroHomology _ x) = algebraMap k _ r := by
  apply (zeroHomologyEquiv (algebraVertex R') (0 : Fin 1)).injective
  exact (animatedAlgebras.homEquiv_piZeroClass_algebraEdge φ x).symm.trans
    (h.trans ((zeroHomologyEquiv (algebraVertex R') (0 : Fin 1)).commutes r).symm)

/-- There is a point of the line. -/
private theorem nonempty_point_line :
    Nonempty (Prestack.point k ⟶
      Prestack.Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1)))) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨e₀'⟩ := nonempty_edge_groundPolynomials k
  let F₀ : (polynomialDGAlgebra k 1).1 ⟶ (polynomialDGAlgebra k 0).1 :=
    polynomialMap (a := (⟨1⟩ : PolynomialAlgebraCat k)) (b := ⟨0⟩) (MvPolynomial.aeval fun _ => 0)
  obtain ⟨e₀, -⟩ := InfinityCat.exists_compStruct ((algebraEdge F₀).map (toAnimated k)) e₀'
  obtain ⟨π₀, hπ₀, -⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial
    (Prestack.Spec _).property (Prestack.point k).proj
    (isStronglyInitial_ofAlgebraFunctor_ground k) (Spec.edgePoint e₀)
    (Spec.proj_edgePoint_eq e₀)
  exact ⟨ObjectProperty.homMk (Over.homMk π₀ hπ₀)⟩

/-- The value of the coordinate at `a ∈ k`, on `H₀` of the line. -/
private def evaluation (a : k) :
    zeroHomology (polynomialDGAlgebra k 1).1 →ₐ[k] k :=
  Ideal.Quotient.liftₐ _
    ((MvPolynomial.aeval fun _ : Fin 1 => a).comp (zeroCycles (polynomialDGAlgebra k 1).1).val)
    fun x hx => by
      obtain ⟨y, -, hy⟩ := hx
      exact (congrArg (MvPolynomial.aeval fun _ : Fin 1 => a) hy.symm).trans (map_zero _)

omit [Algebra ℚ k] in
private theorem evaluation_coordinate (a : k) :
    evaluation k a (CommDGAlgCat.toZeroHomology _ (coordinate k)) = a :=
  MvPolynomial.aeval_X _ _

omit [Algebra ℚ k] in
/-- The algebra of a smooth point of a prestack is that of its vertex. -/
private theorem proj_smoothPoint (Y : Prestack k)
    (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) :
    Y.proj.app _ y.1.1.1 = (toAnimated k).app _
      (algebraVertex (algebraOf ((smoothPoints.algebra Y).app _ y))) :=
  (show Y.proj.app _ y.1.1.1 = (toAnimated k).app _ y.1.1.2 from y.1.2).trans
    (congrArg ((toAnimated k).app _) (CoherentNerve.eq_vertexOf_obj y.1.1.2))

/-- A section of the de Rham prestack of the point. -/
private def pointSection' :
    Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
      (schemeDeRham (Over.mk (𝟙 (Spec (CommRingCat.of k))))).obj :=
  haveI := isIso_schemeDeRham_proj k
  Over.homMk (inv (schemeDeRham (Over.mk (𝟙 (Spec (CommRingCat.of k))))).proj)
    (IsIso.inv_hom_id _)

omit [Algebra ℚ k] in
/-- A map to local systems on the point whose family is the projection is inverse to evaluation. -/
private theorem isEquivalence_left_of_uncurry {Z : Prestack k}
    {τ : Z.obj ⟶ (localSystems (Over.mk (𝟙 (Spec (CommRingCat.of k)))) Z).obj}
    (hτ : (mappingFibration.uncurry τ).left =
      pullback.fst Z.obj.hom (schemeDeRham (Over.mk (𝟙 (Spec (CommRingCat.of k))))).obj.hom) :
    InfinityCat.IsEquivalence τ.left := by
  let X : Over (Spec (CommRingCat.of k)) := Over.mk (𝟙 _)
  let N := (schemeDeRham X).obj
  let M := mappingFibration N Z.obj
  let ev : M ⟶ Z.obj := mappingFibration.evalSection (pointSection' k) Z.obj
  have := animatedAlgebras.quasicategory k
  have := Z.property.innerFibration
  have := (localSystems X Z).property.innerFibration
  have hev : τ.left ≫ ev.left = 𝟙 _ :=
    (mappingFibration.comp_evalSection_left _ τ).trans
      ((congrArg (_ ≫ ·) hτ).trans (pullback.lift_fst _ _ _))
  have hσ : N.hom ≫ (pointSection' k).left = 𝟙 _ := by
    have := isIso_schemeDeRham_proj k
    exact IsIso.hom_inv_id N.hom
  have h : (mappingFibration.uncurry (ev ≫ τ)).left = (mappingFibration.uncurry (𝟙 M)).left := by
    refine (mappingFibration.uncurry_comp_left ev τ).trans
      ((congrArg (_ ≫ ·) hτ).trans ((pullback.lift_fst _ _ _).trans ?_))
    refine (congrArg (pullback.fst _ _ ≫ ·) ((congrArg CommaMorphism.left
      (Category.id_comp ev).symm).trans (mappingFibration.comp_evalSection_left _ (𝟙 M)))).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.hom_ext ?_ ?_)).trans
        (Category.id_comp _)))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.condition, Category.assoc,
        hσ, Category.comp_id, Category.id_comp]
  exact ⟨SSet.quasicategory_of_innerFibration Z.proj,
    SSet.quasicategory_of_innerFibration (localSystems X Z).proj, ev.left,
    (congrArg (InfinityCat.AreNaturallyEquivalent (𝟙 Z.points)) hev).mpr
      (InfinityCat.areNaturallyEquivalent_refl _),
    (InfinityCat.mappingFibration.areNaturallyEquivalentOver_of_uncurry
      (localSystems X Z).property Z.property ((congrArg (InfinityCat.AreNaturallyEquivalentOver
        Z.obj.hom (mappingFibration.uncurry (ev ≫ τ)).left) h).mp
          (InfinityCat.CatTransfer.areNaturallyEquivalentOver_rfl
            (q := Z.obj.hom) _))).areNaturallyEquivalent⟩

omit [Algebra ℚ k] in
/-- The identity point of a spectrum gives a smooth point of local systems on the point with it
as value. -/
private theorem exists_smoothPoint_identityPoint (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    ∃ y : (smoothPoints (localSystems (Over.mk (𝟙 (Spec (CommRingCat.of k))))
        (Prestack.Spec ((toAnimated k).app _ (algebraVertex R)))) : SSet.{u + 1}) _⦋0⦌,
      (smoothPoints.algebra _).app _ y = algebraVertex R ∧
        (mappingFibration.evalSection (pointSection' k) _).left.app _ y.1.1.1 =
          Spec.identityPoint ((toAnimated k).app _ (algebraVertex R)) := by
  have := animatedAlgebras.quasicategory k
  let X : Over (Spec (CommRingCat.of k)) := Over.mk (𝟙 _)
  let A := (toAnimated k).app _ (algebraVertex R)
  let Z := Prestack.Spec A
  obtain ⟨τ, hτ⟩ := mappingFibration.exists_uncurry_eq_fst (schemeDeRham X).obj Z.obj Z.property
  have hev : τ.left ≫ (mappingFibration.evalSection (pointSection' k) Z.obj).left = 𝟙 _ :=
    (mappingFibration.comp_evalSection_left _ τ).trans
      ((congrArg (_ ≫ ·) hτ).trans (pullback.lift_fst _ _ _))
  have hz : (localSystems X Z).proj.app _ (τ.left.app _ (Spec.identityPoint A)) = A :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w τ) (op ⦋0⦌)) _).trans
      (Spec.proj_identityPoint A)
  have hτe := isEquivalence_left_of_uncurry k hτ
  have : SSet.Quasicategory (localSystems X Z).points := hτe.2.1
  exact ⟨⟨⟨(τ.left.app _ (Spec.identityPoint A), algebraVertex R), hz⟩,
      mem_smoothPoints_of_isSmoothPoint (isSmoothPoint_of_isHomInitial _
        (hτe.isStronglyInitial_app (x := Spec.identityPoint A)
          (InfinityCat.HomInitial.isStronglyInitial_identity A)).isHomInitial)⟩,
    rfl, app_app_of_comp_eq_id hev _⟩

omit [Algebra ℚ k] in
/-- A point of the singularities along a map goes to one over the functions that the map sends to
zero. -/
private theorem sub_algebraMap_mem {R R' : CommDGAlgCat.{u} k} [Fact (IsSemifree R)] (φ : R ⟶ R')
    {a : zeroHomology R} {r : k} (x : PrimeSpectrum (DG.SingularityRingAlong φ))
    (ha : zeroHomologyMap φ a = algebraMap k _ r) :
    algebraMap _ (DG.SingularityRing R) (a - algebraMap k _ r) ∈
      (PrimeSpectrum.comap (DG.singularityProjection φ) x).asIdeal := by
  change DG.singularityProjection φ _ ∈ x.asIdeal
  rw [DG.singularityProjection_algebraMap, map_sub, ha, AlgHom.commutes, sub_self, map_zero]
  exact zero_mem _

/-- Along a map of algebras under an edge into a map that agrees with a constant one, the points of
the singularities along it lie over the value of the coordinate equal to the constant. -/
private theorem sub_mem_of_edge {Z Z' : Prestack k} (π : Prestack.point k ⟶ Z)
    (c : Z ⟶ functions k) {f : Z' ⟶ Z}
    (hfg : InfinityCat.AreNaturallyEquivalentOver (functions k).proj (f.hom.left ≫ c.hom.left)
      (Z'.proj ≫ π.hom.left ≫ c.hom.left))
    {r : k} (hr : ∀ A' : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌,
      c.hom.left.app _ (π.hom.left.app _ A') =
        elementsOverVertex (piZero k) _ A' (element (algebraMap k _ r)))
    {R R' : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ R'.1) (x : zeroCycles R.1)
    {z : Z.points _⦋0⦌}
    (hx : c.hom.left.app _ z = elementsOverVertex (piZero k) _
      ((toAnimated k).app _ (algebraVertex R))
      (element (piZeroClass (algebraVertex R) (0 : Fin 1) x)))
    {u' : Z'.points _⦋0⦌} (hu : Z'.proj.app _ u' = (toAnimated k).app _ (algebraVertex R'))
    (E : SSet.Edge z (f.hom.left.app _ u'))
    (hE : Z.proj.app _ E.edge = (toAnimated k).app _ (algebraEdge φ).edge)
    (p : PrimeSpectrum (DG.SingularityRingAlong φ)) :
    algebraMap (zeroHomology R.1) (DG.SingularityRing R.1)
        (CommDGAlgCat.toZeroHomology _ x - algebraMap k _ r) ∈
      (PrimeSpectrum.comap (DG.singularityProjection φ) p).asIdeal :=
  sub_algebraMap_mem k φ p (zeroHomologyMap_eq_algebraMap k φ x r
    (baseHom_eq_algebraMap π c hfg hx hr hu E ((algebraEdge φ).map (toAnimated k)) hE))

omit [Algebra ℚ k] in
private theorem algebraOf_eq_of_eq_algebraVertex {v : (DGAlgebra k) _⦋0⦌}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (h : v = algebraVertex R) : algebraOf v = R := by
  subst h
  rfl

omit [Algebra ℚ k] in
/-- The coordinate of the line as a map to the stack of functions. -/
private theorem exists_coordinateMap :
    ∃ c : Prestack.Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1))) ⟶
        functions k,
      c.hom.left.app _ (Spec.identityPoint _) = elementsOverVertex (piZero k) _ _
        (element (piZeroClass (algebraVertex (polynomialDGAlgebra k 1)) (0 : Fin 1)
          (coordinate k))) := by
  have := animatedAlgebras.quasicategory k
  let A := (toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1))
  obtain ⟨c₀, hc₀, hcA⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial
    (functions k).property (Prestack.Spec A).proj
    (InfinityCat.HomInitial.isStronglyInitial_identity A)
    (elementsOverVertex (piZero k) _ A
      (element (piZeroClass (algebraVertex (polynomialDGAlgebra k 1)) (0 : Fin 1) (coordinate k))))
    ((InfinityCat.hom_elementsOverVertex _ _ _ _).trans (Spec.proj_identityPoint A).symm)
  exact ⟨ObjectProperty.homMk (Over.homMk c₀ hc₀), hcA⟩

variable {k} in
/-- The value of the function `f` at a smooth point is the class of `x`. -/
private def IsCoordinate {Y : Prestack k} (f : Y ⟶ functions k)
    (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    (x : zeroCycles (algebraOf ((smoothPoints.algebra Y).app _ y)).1) : Prop :=
  f.hom.left.app _ y.1.1.1 = elementsOverVertex (piZero k) _ ((toAnimated k).app _
      (algebraVertex (algebraOf ((smoothPoints.algebra Y).app _ y))))
    (element (piZeroClass (algebraVertex (algebraOf ((smoothPoints.algebra Y).app _ y)))
      (0 : Fin 1) x))

omit [Algebra ℚ k] in
private theorem exists_isCoordinate {Y : Prestack k} (f : Y ⟶ functions k)
    (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) : ∃ x, IsCoordinate f y x := by
  obtain ⟨a, ha⟩ := exists_element (f.hom.left.app _ y.1.1.1)
    ((proj_app f _).trans (proj_smoothPoint k Y y))
  obtain ⟨x, rfl⟩ := surjective_piZeroClass (algebraVertex _) (0 : Fin 1) a
  exact ⟨x, ha⟩

/-- An edge of the stack of functions over a map of semifree algebras takes the class of a cycle to
its image. -/
private theorem toZeroHomology_eq_of_edge {R R' : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {φ : R.1 ⟶ R'.1} {x : zeroCycles R.1} {x' : zeroCycles R'.1}
    {w w' : (functions k).points _⦋0⦌}
    (hw : w = elementsOverVertex (piZero k) _ ((toAnimated k).app _ (algebraVertex R))
      (element (piZeroClass (algebraVertex R) (0 : Fin 1) x)))
    (hw' : w' = elementsOverVertex (piZero k) _ ((toAnimated k).app _ (algebraVertex R'))
      (element (piZeroClass (algebraVertex R') (0 : Fin 1) x')))
    (E : SSet.Edge w w')
    (hE : (functions k).proj.app _ E.edge = (toAnimated k).app _ (algebraEdge φ).edge) :
    CommDGAlgCat.toZeroHomology _ x' =
      CommDGAlgCat.toZeroHomology _ (CommDGAlgCat.zeroCyclesMap φ x) :=
  (zeroHomologyEquiv (algebraVertex R') (0 : Fin 1)).injective
    ((hom_eq_of_edge hw hw' E ((algebraEdge φ).map (toAnimated k)) hE).symm.trans
      (animatedAlgebras.homEquiv_piZeroClass_algebraEdge φ x))

/-- Along a map of smooth points the value at the one goes to the value at the other. -/
private theorem IsCoordinate.toZeroHomology_eq {Y : Prestack k} {f : Y ⟶ functions k}
    {y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge y y')
    {φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ y')).1}
    (hφ : (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ e.edge)
    {x : zeroCycles (algebraOf ((smoothPoints.algebra Y).app _ y)).1} (hx : IsCoordinate f y x)
    {x' : zeroCycles (algebraOf ((smoothPoints.algebra Y).app _ y')).1}
    (hx' : IsCoordinate f y' x') : CommDGAlgCat.toZeroHomology _ x' =
      CommDGAlgCat.toZeroHomology _ (CommDGAlgCat.zeroCyclesMap φ x) :=
  toZeroHomology_eq_of_edge k hx hx'
    ((e.map ((smoothPoints Y).ι ≫ (dgPoints Y).ι ≫ fst _ _)).map f.hom.left)
    ((proj_app f _).trans (e.edge.1.2.trans (congrArg ((toAnimated k).app _) hφ.symm)))

omit [Algebra ℚ k] in
/-- A point of the singularities lies over `x = r` when the point under it does. -/
private theorem sub_mem_iff_of_liesOver {R R' : CommDGAlgCat.{u} k} [Fact (IsSemifree R)]
    [Fact (IsSemifree R')] {φ : R ⟶ R'}
    {p : PrimeSpectrum (DG.SingularityRing R)} {q : PrimeSpectrum (DG.SingularityRing R')}
    (h : DG.LiesOver φ q p) {x : zeroCycles R} {x' : zeroCycles R'}
    (hx : CommDGAlgCat.toZeroHomology _ x' =
      CommDGAlgCat.toZeroHomology _ (CommDGAlgCat.zeroCyclesMap φ x)) (r : k) :
    algebraMap _ (DG.SingularityRing R') (CommDGAlgCat.toZeroHomology _ x' - algebraMap k _ r) ∈
        q.asIdeal ↔
      algebraMap _ (DG.SingularityRing R) (CommDGAlgCat.toZeroHomology _ x - algebraMap k _ r) ∈
        p.asIdeal := by
  obtain ⟨z, rfl, rfl⟩ := h
  refine iff_of_eq (congrArg (· ∈ z.asIdeal) ?_)
  change DG.singularCodifferential φ _ = DG.singularityProjection φ _
  rw [AlgHom.commutes, DG.singularityProjection_algebraMap, map_sub (zeroHomologyMap φ),
    AlgHom.commutes (zeroHomologyMap φ), hx]
  rfl

/-- If the points of subsets of the charts lie over `f = r`, those of their union do. -/
private theorem sub_mem_of_mem_ofCharts {Y : Prestack k} {f : Y ⟶ functions k} {r : k}
    {S : ∀ y, Set (ChartSingularities Y y)}
    (hS : ∀ y, ∀ p ∈ S y, ∀ x, IsCoordinate f y x →
      algebraMap _ (DG.SingularityRing _) (CommDGAlgCat.toZeroHomology _ x - algebraMap k _ r) ∈
        p.asIdeal)
    {y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} {p : ChartSingularities Y y}
    (hp : p ∈ SupportCondition.ofCharts S y)
    {x : zeroCycles (algebraOf ((smoothPoints.algebra Y).app _ y)).1} (hx : IsCoordinate f y x) :
    algebraMap _ (DG.SingularityRing _) (CommDGAlgCat.toZeroHomology _ x - algebraMap k _ r) ∈
      p.asIdeal := by
  let M : ∀ y, Set (ChartSingularities Y y) := fun y => {p | ∀ x, IsCoordinate f y x →
    algebraMap _ (DG.SingularityRing _) (CommDGAlgCat.toZeroHomology _ x - algebraMap k _ r) ∈
      p.asIdeal}
  have hM : SupportCondition.ofCharts M y = M y := by
    refine SupportCondition.ofCharts_apply (S := M)
      (fun y y' e φ hφ q p h => ⟨fun hq x hx => ?_, fun hp x hx => ?_⟩) y
    · obtain ⟨x', hx'⟩ := exists_isCoordinate k f y'
      exact (sub_mem_iff_of_liesOver k h (hx.toZeroHomology_eq k e hφ hx') r).1 (hq x' hx')
    · obtain ⟨x', hx'⟩ := exists_isCoordinate k f y
      exact (sub_mem_iff_of_liesOver k h (hx'.toZeroHomology_eq k e hφ hx) r).2 (hp x' hx')
  have h : (SupportCondition.ofCharts S).points ⊆ (SupportCondition.ofCharts M).points :=
    Set.iUnion_mono fun y => Set.image_mono (hS y)
  exact hM.subset (h hp) x hx

/-- The value of a local system on the point. -/
private abbrev valueMap (Z : Prestack k) :
    localSystems (Over.mk (𝟙 (Spec (CommRingCat.of k)))) Z ⟶ Z :=
  ObjectProperty.homMk (mappingFibration.evalSection (pointSection' k) Z.obj)

variable [IsAlgClosed k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- Where the coordinate is the class of `x`, and its value at the point of the line is `r`, the
nilpotent points lie over `x = r`. -/
private theorem sub_mem_of_mem_nilpotentPoints {Z : Prestack k} (π : Prestack.point k ⟶ Z)
    (c : Z ⟶ functions k) {r : k}
    (hr : ∀ A' : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌,
      c.hom.left.app _ (π.hom.left.app _ A') =
        elementsOverVertex (piZero k) _ A' (element (algebraMap k _ r)))
    (y : (smoothPoints (localSystems (Over.mk (𝟙 (Spec (CommRingCat.of k)))) Z) :
      SSet.{u + 1}) _⦋0⦌)
    (x : zeroCycles (algebraOf ((smoothPoints.algebra _).app _ y)).1)
    (hx : IsCoordinate (valueMap k Z ≫ c) y x) {p : ChartSingularities _ y}
    (hp : p ∈ nilpotentPoints (Over.mk (𝟙 (Spec (CommRingCat.of k)))) H
      (Over.homMk (classifyingPoints k H).hom (Category.comp_id _) ≫ π.hom) y) :
    algebraMap (zeroHomology (algebraOf ((smoothPoints.algebra _).app _ y)).1) (DG.SingularityRing _)
      (CommDGAlgCat.toZeroHomology _ x - algebraMap k _ r) ∈ p.asIdeal := by
  obtain ⟨H', _, _, ρ, Z', η', f, -, hη', hf, y', e, φ, p', hφ, -, rfl⟩ := hp
  have hW : IsDerivedStack (functions k).obj := isDerivedStack_nerveElements_schemePoints _
    (InfinityCat.areNaturallyEquivalent_refl _)
  let X : Over (Spec (CommRingCat.of k)) := Over.mk (𝟙 _)
  let R' := algebraOf ((smoothPoints.algebra (localSystems X Z')).app _ y')
  let ev' : localSystems X Z' ⟶ Z' :=
    ObjectProperty.homMk (mappingFibration.evalSection (pointSection' k) Z'.obj)
  have hu : Z'.proj.app _
      ((mappingFibration.evalSection (pointSection' k) Z'.obj).left.app _ y'.1.1.1) =
        (toAnimated k).app _ (algebraVertex R') :=
    (proj_app ev' y'.1.1.1).trans (proj_smoothPoint k (localSystems X Z') y')
  obtain ⟨E, hE⟩ := exists_edge_of_comp_eq (F := localSystemsMap X f)
    (ev := ObjectProperty.homMk (mappingFibration.evalSection (pointSection' k) Z.obj)) (ev' := ev')
    (LanglandsTheory.localSystemsMap_comp_evalSection (pointSection' k) f) e
  exact sub_mem_of_edge k π c
    (areNaturallyEquivalentOver_comp_of_isInducedClassifyingMap hη' π hf hW c) hr φ x hx hu E
    (hE.trans (congrArg ((toAnimated k).app _) hφ.symm)) p'

/-- So does the whole cone. -/
private theorem sub_mem_of_mem_nilpotentSupport {Z : Prestack k} (π : Prestack.point k ⟶ Z)
    (c : Z ⟶ functions k) {r : k}
    (hr : ∀ A' : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌,
      c.hom.left.app _ (π.hom.left.app _ A') =
        elementsOverVertex (piZero k) _ A' (element (algebraMap k _ r)))
    (y : (smoothPoints (localSystems (Over.mk (𝟙 (Spec (CommRingCat.of k)))) Z) :
      SSet.{u + 1}) _⦋0⦌)
    (x : zeroCycles (algebraOf ((smoothPoints.algebra _).app _ y)).1)
    (hx : IsCoordinate (valueMap k Z ≫ c) y x) {p : ChartSingularities _ y}
    (hp : p ∈ nilpotentSupport (Over.mk (𝟙 (Spec (CommRingCat.of k)))) H
      (Over.homMk (classifyingPoints k H).hom (Category.comp_id _) ≫ π.hom) y) :
    algebraMap (zeroHomology (algebraOf ((smoothPoints.algebra _).app _ y)).1) (DG.SingularityRing _)
      (CommDGAlgCat.toZeroHomology _ x - algebraMap k _ r) ∈ p.asIdeal :=
  sub_mem_of_mem_ofCharts k (fun y _ hp x hx => sub_mem_of_mem_nilpotentPoints k H π c hr y x hx hp)
    hp hx

omit [IsAlgClosed k] [Algebra ℚ k] in
/-- A closed point of the zero section lies over the point of a map from `H₀` to the ground
field. -/
private theorem exists_zeroSection_notMem {R : CommDGAlgCat.{u} k} [Fact (IsSemifree R)]
    (χ : zeroHomology R →ₐ[k] k) {a : zeroHomology R} (ha : χ a ≠ 0) :
    ∃ p ∈ DG.zeroSectionLocus R,
      p.asIdeal.IsMaximal ∧ algebraMap _ (DG.SingularityRing R) a ∉ p.asIdeal := by
  let Z₀ : DG.SingularityRing R →ₐ[zeroHomology R] zeroHomology R := SymmetricAlgebra.algebraMapInv
  refine ⟨⟨RingHom.ker (χ.toRingHom.comp Z₀.toRingHom), RingHom.ker_isPrime _⟩, ?_,
    RingHom.ker_isMaximal_of_surjective _
      fun b => ⟨algebraMap _ _ (algebraMap k (zeroHomology R) b), ?_⟩, fun h => ?_⟩
  · rintro _ ⟨ξ, rfl⟩
    show χ (Z₀ (SymmetricAlgebra.ι _ _ ξ)) = 0
    rw [SymmetricAlgebra.algebraMapInv_ι, map_zero]
  · show χ (Z₀ (algebraMap _ _ (algebraMap k (zeroHomology R) b))) = b
    rw [AlgHom.commutes]
    exact χ.commutes b
  · have h' : χ (Z₀ (algebraMap _ (DG.SingularityRing R) a)) = 0 := h
    rw [AlgHom.commutes] at h'
    exact ha h'

/-- Where the coordinate has another value at a `k`-point, a closed point of the zero section is
outside the cone. -/
private theorem exists_notMem_of_value_ne {Z : Prestack k} (π : Prestack.point k ⟶ Z)
    (c : Z ⟶ functions k) {r : k}
    (hr : ∀ A' : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌,
      c.hom.left.app _ (π.hom.left.app _ A') =
        elementsOverVertex (piZero k) _ A' (element (algebraMap k _ r)))
    (y : (smoothPoints (localSystems (Over.mk (𝟙 (Spec (CommRingCat.of k)))) Z) :
      SSet.{u + 1}) _⦋0⦌)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hy : (smoothPoints.algebra _).app _ y = algebraVertex R) (x : zeroCycles R.1) {z : Z.points _⦋0⦌}
    (hz : (mappingFibration.evalSection (pointSection' k) Z.obj).left.app _ y.1.1.1 = z)
    (hx : c.hom.left.app _ z = elementsOverVertex (piZero k) _
      ((toAnimated k).app _ (algebraVertex R))
      (element (piZeroClass (algebraVertex R) (0 : Fin 1) x)))
    (χ : zeroHomology R.1 →ₐ[k] k) (hχ : χ (CommDGAlgCat.toZeroHomology _ x) ≠ r) :
    ∃ p : PrimeSpectrum (DG.SingularityRing (algebraOf ((smoothPoints.algebra _).app _ y)).1),
      p ∈ DG.zeroSectionLocus _ ∧ p.asIdeal.IsMaximal ∧
        p ∉ nilpotentSupport (Over.mk (𝟙 (Spec (CommRingCat.of k)))) H
          (Over.homMk (classifyingPoints k H).hom (Category.comp_id _) ≫ π.hom) y := by
  subst hz
  have main : ∀ S : {R : CommDGAlgCat.{u} k // IsSemifree R}, S = R →
      ∃ (x : zeroCycles S.1) (χ : zeroHomology S.1 →ₐ[k] k),
        c.hom.left.app _ ((mappingFibration.evalSection (pointSection' k) Z.obj).left.app _
            y.1.1.1) = elementsOverVertex (piZero k) _ ((toAnimated k).app _ (algebraVertex S))
            (element (piZeroClass (algebraVertex S) (0 : Fin 1) x)) ∧
          χ (CommDGAlgCat.toZeroHomology _ x - algebraMap k _ r) ≠ 0 := by
    rintro _ rfl
    refine ⟨x, χ, hx, ?_⟩
    rw [map_sub, AlgHom.commutes, sub_ne_zero]
    exact hχ
  obtain ⟨x', χ', hx', hχ'⟩ := main _ (algebraOf_eq_of_eq_algebraVertex k hy)
  obtain ⟨p, hp, hmax, hne⟩ := exists_zeroSection_notMem k χ' hχ'
  exact ⟨p, hp, hmax, fun h => hne (sub_mem_of_mem_nilpotentSupport k H π c hr y x' hx' h)⟩

/-- **The cone lies over the image of the classifying map.**  For every group some map of its
classifying prestack to the line, through one point, and some smooth point of local systems on
`Spec k` with values in the line have a closed point of the zero section outside the cone. -/
theorem exists_zeroSection_notMem_nilpotentSupport :
    ∃ (A : (animatedAlgebras k) _⦋0⦌) (π : Prestack.point k ⟶ Prestack.Spec A)
      (y : (smoothPoints (localSystems (Over.mk (𝟙 (Spec (CommRingCat.of k))))
        (Prestack.Spec A)) : SSet.{u + 1}) _⦋0⦌)
      (p : PrimeSpectrum (DG.SingularityRing (algebraOf
        ((smoothPoints.algebra (localSystems (Over.mk (𝟙 (Spec (CommRingCat.of k))))
          (Prestack.Spec A))).app _ y)).1)),
      p ∈ DG.zeroSectionLocus _ ∧ p.asIdeal.IsMaximal ∧
        p ∉ nilpotentSupport (Over.mk (𝟙 (Spec (CommRingCat.of k)))) H
          (Over.homMk (classifyingPoints k H).hom (Category.comp_id _) ≫ π.hom) y := by
  obtain ⟨π⟩ := nonempty_point_line k
  obtain ⟨c, hc⟩ := exists_coordinateMap k
  obtain ⟨r, hr⟩ := exists_constant_element k π c
  obtain ⟨y, hy, hyv⟩ := exists_smoothPoint_identityPoint k (polynomialDGAlgebra k 1)
  refine ⟨_, π, y, exists_notMem_of_value_ne k H π c hr y hy (coordinate k) hyv hc
    (evaluation k (r + 1)) ?_⟩
  rw [evaluation_coordinate]
  simp

end Field

end LanglandsTheory

end
