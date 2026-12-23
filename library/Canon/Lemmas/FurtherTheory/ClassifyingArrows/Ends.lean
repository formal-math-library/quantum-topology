import Canon.Lemmas.FurtherTheory.ClassifyingArrows.PathComponents
import Canon.Lemmas.HigherCat.ClosedValue
import Canon.Lemmas.InfinityCat.BarTautologicalMap

/-!
# Ends of values read in an infinity-category

The value at a closed morphism runs from and to the object to which the map to the classifying
diagram sends the image of the unit, and it is unique up to homotopy; reading objects
is natural in the infinity-category and is the map on objects.

## Main results

* `InfinityCat.classifyingSegalSpace.IsEdgeValue.eq_vertexOf`
* `InfinityCat.classifyingSegalSpace.IsEdgeValue.homMk_eq`
* `InfinityCat.classifyingSegalSpace.exists_equiv_vertexOf`
* `InfinityCat.classifyingSegalSpace.vertexOf_comp_map`
* `InfinityCat.classifyingSegalSpace.δ_σ_vertexOf`
-/

universe u

open CategoryTheory SSet Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace InfinityCat.classifyingSegalSpace

variable {X : SSet.{u}}

/-- The object to which a map goes, read as the value at the point of the object of the space of
objects. -/
theorem evalAt_objZero {A : NUpleSimplicialSpace.{u} (0 + 1)}
    (φ : A ⟶ classifyingSegalSpace.obj X) (x : A.Obj) :
    (SSet.evalAt X (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app _
        ((classifyingSegalSpace.obj X).objZero (objMap φ x)).1 =
      vertexOf φ x := by
  refine (evalAt_app_vertex _).trans ?_
  refine congrArg (fun w => SSet.yonedaEquiv ((homVertexEquiv _ X).symm (Subtype.val w))) ?_
  refine (congrArg (fun f => (((classifyingDiagram X).map f).app (op ⦋0⦌)) (objMap φ x))
    (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun l => Subsingleton.elim (α := Fin 1) _ _))) :
        ((toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) 0).op = 𝟙 (op ⦋0⦌))).trans ?_
  exact congrArg (fun η => (η.app (op ⦋0⦌)) (objMap φ x))
    ((classifyingDiagram X).map_id (op ⦋0⦌))

/-- The value at a closed morphism is an endomorphism of the object to which the image of the
unit goes. -/
theorem IsEdgeValue.eq_vertexOf {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    {φ : A.obj (1 : ℕ) ⟶ classifyingSegalSpace.obj X} {Z : (symmMonoidalFun F A).Obj}
    {p : ((F.obj (1 : ℕ)).obj (op (loopIndex 1 (zeroIndex 0)))) _⦋0⦌} {o : (A.obj (0 : ℕ)).Obj}
    {m : X _⦋0⦌} {e : SSet.Edge m m} (h : IsEdgeValue φ Z p o e) :
    m = vertexOf φ (HigherCat.gammaBase A o (1 : ℕ)) := by
  obtain ⟨g, hs, -, -, he⟩ := h
  rw [← evalAt_objZero, ← zeroSliceHom_objZero φ, ← hs]
  refine e.src_eq.symm.trans ((congrArg (X.δ 1) he).trans ?_)
  refine (evalAt_edgeSource (((zeroSliceHom φ).app (op ⦋1⦌)).app (op ⦋0⦌) g)).symm.trans ?_
  exact congrArg (fun w => (SSet.evalAt X (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app _
    (Subtype.val w)) (edgeSource_map (zeroSliceHom φ) g)

/-- **Reading objects.** The objects of the classifying diagram of `X` are the vertices of `X`, one
for one, and under this bijection `vertexOf φ` is the map of `φ` on objects. -/
theorem exists_equiv_vertexOf (X : SSet.{u}) :
    ∃ e : (classifyingSegalSpace.obj X).Obj ≃ X _⦋0⦌,
      ∀ {A : NUpleSimplicialSpace.{u} 1} (φ : A ⟶ classifyingSegalSpace.obj X) (x : A.Obj),
        vertexOf φ x = e (objMap φ x) :=
  ⟨BarTautological.diagramVertexEquiv X 0, fun φ x =>
    BarTautological.yonedaEquiv_homVertexEquiv_symm X 0 (objMap φ x)⟩

/-- Reading objects is natural in the infinity-category. -/
theorem vertexOf_comp_map {Y : SSet.{u}} {A : NUpleSimplicialSpace.{u} 1}
    (φ : A ⟶ classifyingSegalSpace.obj X) (ψ : X ⟶ Y) (x : A.Obj) :
    vertexOf (φ ≫ classifyingSegalSpace.map ψ) x = ψ.app _ (vertexOf φ x) :=
  yonedaEquiv_homVertexEquiv_symm_map ψ (objMap φ x).1

/-- The identity arrow of an object runs from and to the object, read in the infinity-category:
`d₀ s₀ x = x = d₁ s₀ x`. -/
theorem δ_σ_vertexOf {A : NUpleSimplicialSpace.{u} 1} (φ : A ⟶ classifyingSegalSpace.obj X)
    (x : A.Obj) (i : Fin 2) : X.δ i (X.σ 0 (vertexOf φ x)) = vertexOf φ x := by
  fin_cases i
  exacts [δ_comp_σ_self_apply (i := (0 : Fin 1)) _, δ_comp_σ_succ_apply (i := (0 : Fin 1)) _]

/-- **The value is unique up to homotopy**: for a target with Kan levels and weakly contractible
unit part, two values at one closed morphism have one class in the homotopy category. -/
theorem IsEdgeValue.homMk_eq [Quasicategory X] {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    {φ : A.obj (1 : ℕ) ⟶ classifyingSegalSpace.obj X} {Z : (symmMonoidalFun F A).Obj}
    {p : ((F.obj (1 : ℕ)).obj (op (loopIndex 1 (zeroIndex 0)))) _⦋0⦌} {o : (A.obj (0 : ℕ)).Obj}
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (cA : ∀ M, HigherCat.IsWeakEquivalence
      (CartesianMonoidalCategory.toUnit ((A.obj (0 : ℕ)).obj M)))
    {m : X _⦋0⦌} {e e' : SSet.Edge m m} (h : IsEdgeValue φ Z p o e)
    (h' : IsEdgeValue φ Z p o e') :
    SSet.Truncated.HomotopyCategory.homMk e.toTruncated =
      SSet.Truncated.HomotopyCategory.homMk e'.toTruncated := by
  obtain ⟨g, hs, ht, hg, he⟩ := h
  obtain ⟨g', hs', ht', hg', he'⟩ := h'
  have hπ := congrArg (SSet.mapπ₀ (mapSpace.map (zeroSliceHom φ)
    ((A.obj (1 : ℕ)).objZero (HigherCat.gammaBase A o (1 : ℕ)))
    ((A.obj (1 : ℕ)).objZero (HigherCat.gammaBase A o (1 : ℕ)))))
    (symmMonoidalFun.IsLoopValue.π₀_mk_eq kA cA hg hg')
  erw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, mapSpace.map_point, mapSpace.map_point] at hπ
  exact homMk_eq_of_π₀_mk_point_eq _ _ _ _ hπ he he'

end InfinityCat.classifyingSegalSpace
