import Canon.InfinityCat.UnitTransformation
import Canon.Lemmas.InfinityCat.UniversalArrowEdges
import Canon.Lemmas.InfinityCat.SpacesComponents
import Canon.Lemmas.TangleGeneral.Fibration.Deformation
import Canon.Lemmas.InfinityCat.KanNerveConstColimit
import Canon.Lemmas.SSet.SpacesNerve.KanPart
import Canon.Lemmas.InfinityCat.PointMapSpace

/-!
# The point and two points in the infinity-category of spaces

The point is final in the infinity-category of spaces, so any two maps into a mapping space to it
are homotopic; there are two edges from the point to the space of two points, with different
effect on components.  Hence, over the point, the constant functor at the point has a universal
element and the constant functor at two points has none.

## Main results

* `InfinityCat.SpacesPoint.isUniversalArrow_const_point`: the identity of the point is universal.
* `InfinityCat.SpacesPoint.not_isUniversalArrow_const_twoPoints`: no point of two points is.
* `InfinityCat.SpacesPoint.exists_edge_twoPoints`: two points have points.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

namespace SpacesPoint

/-- Maps into the opposite of the point are equal. -/
theorem op_point_hom_ext {X : SSet.{u}} (f g : X ⟶ (Δ[0] : SSet.{u}).op) : f = g := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The vertices of the opposite of the point are equal. -/
theorem op_point_vertex_ext (a b : (Δ[0] : SSet.{u}).op _⦋0⦌) : a = b :=
  stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The opposite of the point is a quasicategory. -/
instance : (Δ[0] : SSet.{u}).op.Quasicategory where
  hornFilling' := fun _ _ _ _ _ => ⟨SSet.const (stdSimplex.obj₀Equiv.symm 0),
    op_point_hom_ext _ _⟩

/-- A vertex of the infinity-category of spaces is determined by its value. -/
theorem vertex_ext (a b : SSet.kanComplexNerve.{u} _⦋0⦌) (h : a.obj ⟨⟨0⟩⟩ = b.obj ⟨⟨0⟩⟩) :
    a = b :=
  (KanNerveConstColimit.eq_vertexOf a).trans
    ((congrArg CoherentNerve.vertexOf h).trans (KanNerveConstColimit.eq_vertexOf b).symm)

/-- The space with two points. -/
def twoPoints : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌ :=
  discreteMap.app _ (nerveEquiv.symm (ULift.{u} (Fin 2)))

/-- Two points have points. -/
theorem exists_edge_twoPoints :
    ∀ i : Fin 2, ∃ e : Edge SSet.kanComplexNerve.point.{u} twoPoints,
      e.edge = (CoherentNerve.ofNerve Kan.{u}).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (C := Kan.{u})
        (show (SSet.kanComplexNerve.point.{u}.obj ⟨⟨0⟩⟩ : Kan.{u}) ⟶
            DerivedGeometry.discreteKanComplex.obj (ULift.{u} (Fin 2)) from
          ObjectProperty.homMk { app := fun _ => ↾fun _ => (ULift.up i : ULift.{u} (Fin 2)) })) :=
  fun _ => ⟨Edge.mk _ (vertex_ext _ _ rfl) (vertex_ext _ _ rfl), rfl⟩

/-- Two points have two homotopy classes of points. -/
theorem exists_edges_ne : ∃ e₀ e₁ : Edge SSet.kanComplexNerve.point.{u} twoPoints,
    IsEmpty (Edge.CompStruct e₀ (Edge.id _) e₁) := by
  obtain ⟨e₀, h₀⟩ := exists_edge_twoPoints.{u} 0
  obtain ⟨e₁, h₁⟩ := exists_edge_twoPoints.{u} 1
  refine ⟨e₀, e₁, ⟨fun s => ?_⟩⟩
  have h := nerve.homEquiv_comp (s.map componentsMap.{u})
  replace h := ((Category.comp_id _).symm.trans
    (congrArg (nerve.homEquiv (e₀.map componentsMap) ≫ ·)
    ((congrArg nerve.homEquiv (Edge.map_id twoPoints.{u} componentsMap)).trans
      (nerve.homEquiv_id _)).symm)).trans h
  have h' := congrArg Edge.edge (nerve.homEquiv.injective h)
  replace h' : componentsMap.{u}.app _ e₀.edge = componentsMap.{u}.app _ e₁.edge := h'
  rw [h₀, h₁] at h'
  have h'' := ((CoherentNerve.toNerveApp_ofOrderFunctor isConstantOnEdges_componentsFunctor 1
    _).symm.trans h').trans (CoherentNerve.toNerveApp_ofOrderFunctor
      isConstantOnEdges_componentsFunctor 1 _)
  have e := CategoryTheory.Functor.congr_hom h'' (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  simp at e
  have e' := congrArg (fun f => π₀.lift (X := ((Functor.const SimplexCategoryᵒᵖ).obj
      (ULift.{u} (Fin 2)) : SSet.{u})) (fun t => (t : ULift.{u} (Fin 2)))
      (fun a b ε => ε.src_eq.symm.trans ε.tgt_eq)
      (f (π₀.mk (stdSimplex.obj₀Equiv.symm 0)))) e
  exact absurd (show (0 : Fin 2) = 1 from congrArg ULift.down e') (by decide)

/-- Any two maps into a mapping space to the point are homotopic. -/
theorem nonempty_homotopy {M : SSet.{u + 1}} {v : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌}
    (f g : M ⟶ SSet.mapSpace SSet.infinityCategoryOfSpaces.{u} v SSet.kanComplexNerve.point) :
    Nonempty (SSet.Homotopy f g) := by
  obtain ⟨H, h₀, h₁, -, -⟩ := TangleGeneral.exists_homotopy_of_rlp_monomorphisms
    (w := toUnit (SSet.mapSpace SSet.infinityCategoryOfSpaces.{u} v SSet.kanComplexNerve.point))
    (SSet.isHomTerminal_pt.{u} v) (⊥ : M.Subcomplex).ι f g
    (SSet.Subcomplex.isInitialBot.hom_ext _ _) (toUnit_unique _ _)
  exact ⟨{ h := H, h₀ := h₀, h₁ := h₁
           rel := by ext n ⟨⟨x, hx⟩, t⟩; exact hx.elim }⟩

/-- The identity of the point is a universal element of the constant functor at the point. -/
theorem isUniversalArrow_const_point :
    ∃ η : Edge SSet.kanComplexNerve.point.{u}
        ((SSet.const SSet.kanComplexNerve.point : (Δ[0] : SSet.{u + 1}).op ⟶ _).app _
          (stdSimplex.obj₀Equiv.symm 0)),
      IsUniversalArrow
        (SSet.const SSet.kanComplexNerve.point : (Δ[0] : SSet.{u + 1}).op ⟶ _) η := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have := SSet.kanComplexNerve_isQuasicategory.{u}
  have hη : (SSet.const SSet.kanComplexNerve.point : (Δ[0] : SSet.{u + 1}).op ⟶ _).app _
      (stdSimplex.obj₀Equiv.symm 0) = SSet.kanComplexNerve.point.{u} :=
    MapSpace.const_app_vertex _ _
  refine ⟨(Edge.id _).ofEq rfl hη.symm, fun y => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_isComparisonMap
    ((Edge.id SSet.kanComplexNerve.point.{u}).ofEq rfl hη.symm) y
  obtain ⟨ψ⟩ : Nonempty (SSet.mapSpace SSet.infinityCategoryOfSpaces.{u}
      SSet.kanComplexNerve.point
      ((SSet.const SSet.kanComplexNerve.point : (Δ[0] : SSet.{u + 1}).op ⟶ _).app _ y) ⟶
      SSet.mapSpace (Δ[0] : SSet.{u + 1}).op (stdSimplex.obj₀Equiv.symm 0) y) := by
    rw [show y = stdSimplex.obj₀Equiv.symm 0 from op_point_vertex_ext _ _]
    exact PointMapSpace.nonempty_hom_mapSpace_self _ _
  refine ⟨φ, hφ, ψ, ⟨SSet.RelativeMorphism.Homotopy.ofEq (congrArg
    SSet.RelativeMorphism.botEquiv.symm (Limits.pullback.hom_ext
      (MonoidalClosed.uncurry_injective (op_point_hom_ext _ _))
      (stdSimplex.isTerminalObj₀.hom_ext _ _)))⟩, ?_⟩
  clear hφ
  revert φ ψ
  rw [show (SSet.const SSet.kanComplexNerve.point : (Δ[0] : SSet.{u + 1}).op ⟶ _).app _ y =
    SSet.kanComplexNerve.point.{u} from MapSpace.const_app_vertex _ _]
  exact fun φ ψ => nonempty_homotopy _ _

/-- No point of two points is a universal element of the constant functor at two points. -/
theorem not_isUniversalArrow_const_twoPoints {x : (Δ[0] : SSet.{u + 1}).op _⦋0⦌}
    (η : Edge SSet.kanComplexNerve.point.{u}
      ((SSet.const twoPoints : (Δ[0] : SSet.{u + 1}).op ⟶ _).app _ x)) :
    ¬ IsUniversalArrow (SSet.const twoPoints : (Δ[0] : SSet.{u + 1}).op ⟶ _) η := fun h => by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have := SSet.kanComplexNerve_isQuasicategory.{u}
  have hx : (SSet.const twoPoints : (Δ[0] : SSet.{u + 1}).op ⟶ _).app _ x = twoPoints :=
    MapSpace.const_app_vertex _ _
  obtain ⟨e₀, e₁, he⟩ := exists_edges_ne.{u}
  have key : ∀ f : Edge SSet.kanComplexNerve.point.{u} twoPoints,
      Truncated.HomotopyCategory.homMk (η.ofEq rfl hx).toTruncated =
        Truncated.HomotopyCategory.homMk f.toTruncated := fun f => by
    obtain ⟨g, ⟨s⟩⟩ := h.exists_compStruct (y := x) (f.ofEq rfl hx.symm)
    have hg : (g.map (SSet.const twoPoints : (Δ[0] : SSet.{u + 1}).op ⟶ _)).edge =
        (Edge.id twoPoints.{u}).edge := by
      rw [Edge.map_edge]
      exact congrArg (fun t => SSet.infinityCategoryOfSpaces.map t twoPoints)
        (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
    have := Truncated.HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk s.simplex s.d₂ (s.d₀.trans hg) s.d₁ :
        Edge.CompStruct (η.ofEq rfl hx) (Edge.id twoPoints) f).toTruncated
    exact ((Category.comp_id _).symm.trans (congrArg
      (Truncated.HomotopyCategory.homMk (η.ofEq rfl hx).toTruncated ≫ ·)
      (Truncated.HomotopyCategory.homMk_id _).symm)).trans this
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff e₀ (Edge.id _) e₁).2
    ((congrArg (Truncated.HomotopyCategory.homMk e₀.toTruncated ≫ ·)
      (Truncated.HomotopyCategory.homMk_id _)).trans ((Category.comp_id _).trans
        ((key e₀).symm.trans (key e₁))))
  exact he.false s

end SpacesPoint

end InfinityCat
