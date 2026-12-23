import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClassicalPointsPullback
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.EtaleLifts
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.SliceComponents

/-!
# Étale algebras and initial dg points

Let `A` be a dg algebra with reduced components, and map the dg algebras under `A` to the dg points
of the de Rham prestack of the spectrum of the components.  The fibre product with the dg points of
that of an étale algebra over the components has an initial vertex: a dg algebra that is étale over
`A` and has that algebra as components.

## Main definitions and results

* `DerivedGeometry.affinePoints`, `DerivedGeometry.affinePointsMap`: the dg points;
* `DerivedGeometry.isStronglyInitial_of_isCoCartesianEdge`: the initial vertex.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace LanglandsSpectral

variable {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] {G K : C ⥤ Type u} {f : G ⟶ K}
  {Φ : D ⥤ K.Elements}

/-- A vertex over an initial element and a vertex that is initial over `N D` is strongly initial. -/
theorem isStronglyInitial_of_app_eq {X F : SSet.{u + 1}} {a : F ⟶ nerve G.Elements}
    {ρ : F ⟶ X} {π : X ⟶ nerve D}
    (sq : IsPullback a ρ (nerveMap (CategoryOfElements.map f)) (π ≫ nerveMap Φ)) {v : F _⦋0⦌}
    (hs : IsInitialOver π (ρ.app _ v)) {p : (elementsFibre f Φ).Elements}
    (hp : Nonempty (IsInitial p)) (hpv : π.app _ (ρ.app _ v) = nerveEquiv.symm p.1)
    (hav : a.app _ v = nerveEquiv.symm ((elementsFibreMap f Φ).obj p)) : IsStronglyInitial v := by
  have hh := isPullback_nerveMap_elementsFibre f Φ
  let u := hh.lift a (ρ ≫ π) (sq.w.trans (Category.assoc _ _ _).symm)
  have squ : IsPullback u ρ (nerveMap (CategoryOfElements.π (elementsFibre f Φ))) π :=
    IsPullback.of_right ((hh.lift_fst _ _ _).symm ▸ sq) (hh.lift_snd _ _ _) hh
  have h₁ : (nerveMap (elementsFibreMap f Φ)).app (op ⦋0⦌) (u.app _ v) =
      (nerveMap (elementsFibreMap f Φ)).app (op ⦋0⦌) (nerveEquiv.symm p) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (hh.lift_fst a _ _ : u ≫ _ = a) _) v).trans
      (hav.trans (nerveMap_app_symm _ _).symm)
  have h₂ : (nerveMap (CategoryOfElements.π (elementsFibre f Φ))).app (op ⦋0⦌) (u.app _ v) =
      (nerveMap (CategoryOfElements.π (elementsFibre f Φ))).app (op ⦋0⦌) (nerveEquiv.symm p) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (hh.lift_snd a _ _ : u ≫ _ = ρ ≫ π) _)
      v).trans (hpv.trans (nerveMap_app_symm (CategoryOfElements.π (elementsFibre f Φ)) p).symm)
  have huv : u.app _ v = nerveEquiv.symm p :=
    Types.ext_of_isPullback (hh.map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))) h₁ h₂
  intro n σ hσ
  obtain ⟨l, hl⟩ := nerve_boundary_extension_of_isInitial hp.some n (σ ≫ u)
    ((congrArg (u.app _) hσ).trans huv)
  obtain ⟨L, hL, -⟩ := IsInitialOver.of_isPullback squ hs n σ l hl.symm hσ
  exact ⟨L, hL⟩

end LanglandsSpectral

namespace DerivedGeometry

open LanglandsSpectral (elementsFibre elementsFibreMap isStronglyInitial_of_app_eq
  nerveMap_app_symm)
open ClassicalPrestack (ofFunctor ofFunctorMap)

variable {k : Type u} [CommRing k]

/-- The dg points of the de Rham prestack of an affine scheme. -/
abbrev affinePoints (B : CommAlgCat.{u} k) : SSet.{u + 1} :=
  Prestack.dgPoints (ofFunctor (coyoneda.obj (op B))).deRham

/-- A map of algebras on dg points of de Rham prestacks. -/
abbrev affinePointsMap {A B : CommAlgCat.{u} k} (ψ : A ⟶ B) : affinePoints B ⟶ affinePoints A :=
  Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (ofFunctorMap (coyoneda.map ψ.op)))

/-- It is pulled back from the elements. -/
theorem isPullback_affinePointsMap {A B : CommAlgCat.{u} k} (ψ : A ⟶ B) :
    IsPullback (ClassicalPrestack.classicalPoints (ofFunctor (coyoneda.obj (op B))))
      (affinePointsMap ψ) (nerveMap (CategoryOfElements.map (coyoneda.map ψ.op)))
      (ClassicalPrestack.classicalPoints (ofFunctor (coyoneda.obj (op A)))) := by
  refine IsPullback.of_bot (v₂₁ := Prestack.dgPoints.algebra _) ?_ ?_
    (ClassicalPrestack.isPullback_classicalPoints (ofFunctor (coyoneda.obj (op A))))
  · rw [Prestack.dgPointsMap_algebra]
    exact ClassicalPrestack.isPullback_classicalPoints (ofFunctor (coyoneda.obj (op B)))
  · ext d x
    rfl

/-- An identity on components. -/
theorem componentsHom_id (v : (DGAlgebra k) _⦋0⦌) : componentsHom (SSet.Edge.id v) = 𝟙 _ :=
  (congrArg nerve.homEquiv ((congrArg (fun e => SSet.Edge.map e (animatedAlgebras.piZero k))
    (SSet.Edge.map_id v (toAnimated k))).trans (SSet.Edge.map_id _ _))).trans (nerve.homEquiv_id _)

variable [Algebra ℚ k] {v : (DGAlgebra k) _⦋0⦌}
  {q : altSlice (SSet.const v : Δ[0] ⟶ DGAlgebra k) ⟶ nerve (Under (componentsOf v))}
  (hq : q ≫ nerveMap (Under.forget (componentsOf v)) =
    altSlice.forget _ ≫ toAnimated k ≫ animatedAlgebras.piZero k)
  (hq₀ : q.app (op ⦋0⦌) (altSlice.edgeVertex v (SSet.Edge.id v)) =
    nerveEquiv.symm (Under.mk (𝟙 _)))
  {φ : altSlice (SSet.const v : Δ[0] ⟶ DGAlgebra k) ⟶
    affinePoints ((CommAlgCat.nilradicalReduction k).obj (componentsOf v))}
  (hφ : φ ≫ Prestack.dgPoints.algebra _ = altSlice.forget _)
  (hφ₀ : (ClassicalPrestack.classicalPoints _).app (op ⦋0⦌)
      (φ.app (op ⦋0⦌) (altSlice.edgeVertex v (SSet.Edge.id v))) = nerveEquiv.symm ⟨_, 𝟙 _⟩)

include hq hq₀ hφ hφ₀ in
/-- The classical points of the algebras under `A` are the reductions of their components. -/
theorem comp_classicalPoints_eq :
    φ ≫ ClassicalPrestack.classicalPoints _ = q ≫ nerveMap (reductionUnder _) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  refine (ReducedPoints.isDiscreteLeftFibration_elements_small _).hom_ext_of_isStronglyInitial
    (altSlice.isStronglyInitial_edgeVertex_id v) ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·)
      (ClassicalPrestack.isPullback_classicalPoints (ofFunctor (coyoneda.obj (op
        ((CommAlgCat.nilradicalReduction k).obj (componentsOf v)))))).w).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ClosedSupport.dgReducedPiZero k)
      hφ).trans ?_)
    exact (congrArg (· ≫ nerveMap (CommAlgCat.nilradicalReduction k)) hq).symm
  · refine hφ₀.trans (Eq.trans ?_ (congrArg ((nerveMap (reductionUnder (componentsOf v))).app _)
      hq₀).symm)
    refine Eq.trans (congrArg nerveEquiv.symm ?_) (nerveMap_app_symm _ _).symm
    exact congrArg (Sigma.mk _) ((CommAlgCat.nilradicalReduction k).map_id _).symm

variable (hqc : (q ▷ Δ[1]) ≫ nerveHomotopy (animatedAlgebras.underForgetHom (componentsOf v)) =
    altSlice.pointCylinder v ≫ toAnimated k ≫ animatedAlgebras.piZero k)
  (hqe : ∀ {w : (DGAlgebra k) _⦋0⦌} (e : SSet.Edge v w), (q.app _ (altSlice.edgeVertex v e) :
    (nerve (Under (componentsOf v))) _⦋0⦌) = nerveEquiv.symm (Under.mk (componentsHom e)))
  {w : (DGAlgebra k) _⦋0⦌} {e : SSet.Edge v w}

include hqc in
/-- An edge that is coCartesian for the components is initial over them. -/
theorem isInitialOver_edgeVertex
    (he : IsCoCartesianEdge (toAnimated k ≫ animatedAlgebras.piZero k) e.edge) :
    IsInitialOver q (altSlice.edgeVertex v e) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  refine altSlice.isInitialOver_of_isCoCartesianEdge q (Under.forget _) _ hqc
    ((congrArg (IsCoCartesianEdge _) ?_).mpr he)
  exact (altSlice.slicePointEdge_eq_pointCylinder v (altSlice.edgeVertex v e)).symm.trans
    (slicePointEdge_edgeVertex e)

section Initial

variable {B : CommAlgCat.{u} k} {ψ : (CommAlgCat.nilradicalReduction k).obj (componentsOf v) ⟶ B}
  {U : SSet.{u + 1}} {f : U ⟶ affinePoints B}
  {s : U ⟶ altSlice (SSet.const v : Δ[0] ⟶ DGAlgebra k)} (sq : IsPullback f s (affinePointsMap ψ) φ)
  {y : B ⟶ (CommAlgCat.nilradicalReduction k).obj (componentsOf w)} {x : U _⦋0⦌}
  (hx : s.app _ x = altSlice.edgeVertex v e)
  (hxy : (ClassicalPrestack.classicalPoints _).app (op ⦋0⦌) (f.app _ x) = nerveEquiv.symm ⟨_, y⟩)

include hφ hφ₀ sq hx hxy

omit hqc in
/-- The map on components of a point of the fibre product. -/
theorem comp_eq_map_componentsHom :
    ψ ≫ y = (CommAlgCat.nilradicalReduction k).map (componentsHom e) := by
  obtain ⟨q, -, hq, hqe⟩ := exists_underComponents v
  have hφq := comp_classicalPoints_eq hq ((hqe (SSet.Edge.id v)).trans
    (congrArg (fun f => nerveEquiv.symm (Under.mk f)) (componentsHom_id v))) hφ hφ₀
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (hφq ▸
    sq.paste_horiz (isPullback_affinePointsMap ψ)).w (op ⦋0⦌)) x
  have h₂ : (nerveMap (CategoryOfElements.map (coyoneda.map ψ.op))).app (op ⦋0⦌)
      (nerveEquiv.symm ⟨_, y⟩) = (nerveMap (reductionUnder (componentsOf v))).app (op ⦋0⦌)
        (nerveEquiv.symm (Under.mk (componentsHom e))) :=
    (congrArg ((nerveMap (CategoryOfElements.map (coyoneda.map ψ.op))).app (op ⦋0⦌))
      hxy).symm.trans (h₁.trans (congrArg ((nerveMap (reductionUnder (componentsOf v))).app
        (op ⦋0⦌)) ((congrArg (q.app (op ⦋0⦌)) hx).trans (hqe e))))
  have h₃ := congrArg (fun z : ComposableArrows (coyoneda.obj (op
    ((CommAlgCat.nilradicalReduction k).obj (componentsOf v)))).Elements 0 => z.obj 0) h₂
  exact eq_of_heq (Sigma.mk.inj h₃).2

omit hqc in
/-- **The initial point of the slice over an étale algebra.** -/
theorem isStronglyInitial_of_isCoCartesianEdge [IsReduced (componentsOf v)]
    [IsReduced (componentsOf w)] (hψ : ψ.hom.toRingHom.Etale) [IsIso y]
    (he : IsCoCartesianEdge (toAnimated k ≫ animatedAlgebras.piZero k) e.edge) :
    IsStronglyInitial x := by
  obtain ⟨q, hqc, hq, hqe⟩ := exists_underComponents v
  have hφq := comp_classicalPoints_eq hq ((hqe (SSet.Edge.id v)).trans
    (congrArg (fun f => nerveEquiv.symm (Under.mk f)) (componentsHom_id v))) hφ hφ₀
  exact isStronglyInitial_of_app_eq (hφq ▸ sq.paste_horiz (isPullback_affinePointsMap ψ))
    ((congrArg (IsInitialOver q) hx).mpr (isInitialOver_edgeVertex hqc he))
    (isInitial_elementsFibre_of_etale hψ (comp_eq_map_componentsHom hφ hφ₀ sq hx hxy))
    ((congrArg (q.app (op ⦋0⦌)) hx).trans (hqe e)) hxy

end Initial

end DerivedGeometry
