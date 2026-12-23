import Canon.Lemmas.Links2.Proofs.HigherCat.StrictPins
import Canon.Lemmas.Links2.Proofs.HigherCat.TriangleCells
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.EdgeHom

/-!
# Strict 2-morphisms in the bicategory of the pinned space

The morphisms between two objects of an injectively fibrant n-fold Segal space and the components
of the 2-morphisms between them form a category. It maps fully faithfully to the category of
1-morphisms between the marks of the two objects in the bicategory of the pinned space.

## Main results

* `Published2.Links.HigherCat.strictArr`, `strictCell`: the images of morphisms and 2-morphisms.
* `Published2.Links.HigherCat.strictHom`: the functor, full and faithful.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLurie
open MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra SSet.modelCategoryQuillen
open CobordismLow.DimensionTwo.DualPart
open Canon.MultiSimplicialSpace

namespace Published2.Links.HigherCat

section Line

variable {m : ℕ} {P : Canon.MultiSimplicialSpace.{0} (m + 1)} {hZ : IsSegalSpace (firstLine P)}
  {p q r : P.Object}

/-- A component of morphisms in the homotopy category of the first line. -/
noncomputable def lineClass (hZ : IsSegalSpace (firstLine P))
    (φ : SSet.π₀ ((Hom p q).obj (op (Canon.MultiSimplex.zero m)))) :
    (⟨lineObject p⟩ : HoPoint hZ) ⟶ ⟨lineObject q⟩ :=
  SSet.mapπ₀ (homToLine p q) φ

/-- The class of a morphism. -/
theorem lineClass_mk (f : (Hom p q).Object) :
    lineClass hZ (SSet.π₀.mk f) =
      HoPoint.edgeHom f.1 (edgeSource_hom f).1 (edgeSource_hom f).2 :=
  (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk (homToLine_app f))

/-- The class of an identity. -/
theorem lineClass_identity (p : P.Object) :
    lineClass hZ (SSet.π₀.mk (identity p)) = 𝟙 (⟨lineObject p⟩ : HoPoint hZ) := by
  rw [lineClass_mk]
  refine (HoPoint.eq_edgeHom_iff.2 ?_).symm
  refine (HoArrow.id_eq_ofEdge _).trans (congrArg HoArrow.ofEdge ?_)
  exact map_degenerate_self p _

/-- The class of a composite along a triangle. -/
theorem lineClass_comp {f : (Hom p q).Object} {g : (Hom q r).Object} {h : (Hom p r).Object}
    {σ : P.Simplices 2} (hσ : IsComposite f g h σ) :
    lineClass hZ (SSet.π₀.mk f) ≫ lineClass hZ (SSet.π₀.mk g) = lineClass hZ (SSet.π₀.mk h) := by
  rw [lineClass_mk, lineClass_mk, lineClass_mk]
  exact HoPoint.edgeHom_comp σ hσ.1 hσ.2.1 hσ.2.2 _ _ _ _ _ _

/-- The class of a composite of components. -/
theorem lineClass_componentComp (hP : Canon.IsInjectivelyFibrant P)
    (hS : ∀ l, (P.direction 0 l).IsSegalSpace)
    (φ : SSet.π₀ ((Hom p q).obj (op (Canon.MultiSimplex.zero m))))
    (ψ : SSet.π₀ ((Hom q r).obj (op (Canon.MultiSimplex.zero m)))) :
    lineClass hZ (componentComp hP hS φ ψ) = lineClass hZ φ ≫ lineClass hZ ψ := by
  obtain ⟨f, rfl⟩ := φ.mk_surjective
  obtain ⟨g, rfl⟩ := ψ.mk_surjective
  obtain ⟨h, σ, hσ⟩ := exists_isComposite_of_isSegalSpace hP hS f g
  rw [componentComp_eq hP hS hσ, lineClass_comp hσ]

end Line

/-- The square of a simplicial set as a power by two vertices. -/
instance isIso_vertexPair (A : SSet.{u}) :
    IsIso (lift (vertexPower.π (op ⦋1⦌) A (0 : Fin 2)) (vertexPower.π (op ⦋1⦌) A (1 : Fin 2))) := by
  have : ∀ d, IsIso ((lift (vertexPower.π (op ⦋1⦌) A (0 : Fin 2))
      (vertexPower.π (op ⦋1⦌) A (1 : Fin 2))).app d) := fun d =>
    (isIso_iff_bijective _).2 (finTwoArrowEquiv (A.obj d)).bijective
  exact NatIso.isIso_of_isIso_app _

section Fibre

variable {n : ℕ} {X : Canon.MultiSimplicialSpace.{0} (n + 2)}

/-- The ends of a level, as a pair. -/
theorem vertexLeg_comp_pair (b : SimplexCategory) :
    ((vertexLeg (firstTwo X)).app (op ⦋1⦌)).app (op b) ≫
        lift (vertexPower.π (op ⦋1⦌) _ (0 : Fin 2)) (vertexPower.π (op ⦋1⦌) _ (1 : Fin 2)) =
      lift (X.sourceMap.app (op ((Canon.MultiSimplex.cons n).obj (b, Canon.MultiSimplex.zero n))))
        (X.targetMap.app
          (op ((Canon.MultiSimplex.cons n).obj (b, Canon.MultiSimplex.zero n)))) := by
  refine (comp_lift _ _ _).trans (congrArg₂ lift ?_ ?_)
  · refine (firstTwo_map (X := X) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) b).trans ?_
    rw [← SimplexCategory.δ_one_eq_const]
    rfl
  · refine (firstTwo_map (X := X) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) b).trans ?_
    rw [← SimplexCategory.δ_zero_eq_const]
    rfl

/-- The strict space of morphisms is the homotopy fibre over the marks of the two objects. -/
theorem isWeakEquivalence_homToMarkFibre (hX : Canon.IsInjectivelyFibrant X) (x y : X.Object)
    (b : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((hoPullbackFunctor.lift (hasVertices_homι x y).hasMarks).app b) := by
  let K := (Canon.MultiSimplex.cons n).obj (b.unop, Canon.MultiSimplex.zero n)
  let π := lift (vertexPower.π (op ⦋1⦌) (((firstTwo X) _⦋0⦌).obj b) (0 : Fin 2))
    (vertexPower.π (op ⦋1⦌) (((firstTwo X) _⦋0⦌).obj b) (1 : Fin 2))
  have h := fibration_source_target hX K
  have w := congrArg (fun t => t.app b) (hasVertices_homι x y).hasMarks
  have sq : IsPullback ((rowMap (homι x y)).app b) ((toConstPoint (firstLine (Hom x y))).app b)
      (((vertexLeg (firstTwo X)).app (op ⦋1⦌)).app b)
      ((marksPoint (firstTwo X) (objectMark ∘ ![x, y]) ≫ (markLeg (firstTwo X)).app
        (op ⦋1⦌)).app b) := by
    refine (isPullback_homι x y K).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso π).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_ ?_
    · exact ((asIso π).comp_inv_eq.2 (vertexLeg_comp_pair b.unop).symm).trans
        (Category.id_comp _).symm
    · refine ((asIso π).comp_inv_eq.2 ?_).trans (Category.id_comp _).symm
      refine Eq.trans ?_ (comp_lift _ _ _).symm
      exact congrArg₂ lift
        ((congrArg SSet.const (map_objectMark x b).symm).trans
          (marksPoint_comp_π (objectMark ∘ ![x, y]) b 0).symm)
        ((congrArg SSet.const (map_objectMark y b).symm).trans
          (marksPoint_comp_π (objectMark ∘ ![x, y]) b 1).symm)
  have : Fibration (((vertexLeg (firstTwo X)).app (op ⦋1⦌)).app b) := by
    rw [← (asIso π).comp_inv_eq.2 (vertexLeg_comp_pair b.unop).symm]
    have h' : Fibration (asIso π).inv := inferInstance
    exact (fibration_iff _).2 ((fibrations SSet.{0}).comp_mem _ _ ((fibration_iff _).1 h)
      ((fibration_iff _).1 h'))
  exact isWeakEquivalence_hoPullback_lift_of_fibration_fst sq

end Fibre

variable {n : ℕ} {X : Canon.MultiSimplicialSpace.{0} (n + 2)} {a c : ℕ}
  {P P' : Canon.MultiSimplicialSpace.{0} (n + 1)} {v : Fin (a + 1) → X.Object}
  {v' : Fin (c + 1) → X.Object}

/-- A space over a level of the first direction with constant vertices, in the pinned space. -/
noncomputable def pins (ψ : P ⟶ X.slice.obj (op ⦋a⦌)) (h : HasVertices ψ v) :
    firstLine P ⟶ (pinned (firstTwo X)).obj (op ⦋a⦌) :=
  toPinned (rowMap ψ) h.hasMarks

/-- The parts of the image of a point in the pinned space. -/
theorem map_pins {ψ : P ⟶ X.slice.obj (op ⦋a⦌)} {h : HasVertices ψ v}
    {ψ' : P' ⟶ X.slice.obj (op ⦋c⦌)} {h' : HasVertices ψ' v'} (θ : ⦋c⦌ ⟶ ⦋a⦌)
    (hv : v ∘ θ.toOrderHom = v') {b : SimplexCategory} {z : ((firstLine P).obj (op b)) _⦋0⦌}
    {z' : ((firstLine P').obj (op b)) _⦋0⦌}
    (e : ((ψ ≫ X.slice.map θ.op).app
        (op ((Canon.MultiSimplex.cons n).obj (b, Canon.MultiSimplex.zero n)))).app (op ⦋0⦌) z =
      (ψ'.app (op ((Canon.MultiSimplex.cons n).obj (b, Canon.MultiSimplex.zero n)))).app
        (op ⦋0⦌) z') :
    (((pinned (firstTwo X)).map θ.op).app (op b)).app (op ⦋0⦌)
        (((pins ψ h).app (op b)).app (op ⦋0⦌) z) =
      ((pins ψ' h').app (op b)).app (op ⦋0⦌) z' := by
  refine (congrArg (fun t => (t.app (op b)).app (op ⦋0⦌) z)
    (toPinned_map (rowMap ψ) h.hasMarks θ)).trans ?_
  refine toPinned_app_congr _ _ (congrArg (objectMark ∘ ·) hv) (Eq.trans ?_ e)
  exact congrArg (fun t => t.app (op ⦋0⦌)
    ((ψ.app (op ((Canon.MultiSimplex.cons n).obj (b, Canon.MultiSimplex.zero n)))).app
      (op ⦋0⦌) z)) (firstTwo_map θ b)

/-- The marks of the vertices of a point of the pinned space. -/
theorem markAt_pins {ψ : P ⟶ X.slice.obj (op ⦋a⦌)} (h : HasVertices ψ v)
    (z : ((firstLine P) _⦋0⦌) _⦋0⦌) (i : Fin (a + 1)) :
    markAt (pinnedMark (firstTwo X)) (((pins ψ h).app (op ⦋0⦌)).app (op ⦋0⦌) z) i =
      objectMark (v i) :=
  (pinnedMarks_apply _ _ i).symm.trans (congrFun (pinnedMarks_markFibreι _) i)

variable (hr : ∀ a, IsSegalSpace ((firstTwo X).obj a))
  (hc : ∀ b, IsSegalSpace (firstTwo X ⋙ (evaluation _ _).obj b)) {x y z : X.Object}

/-- An object of a multi-simplicial space in the bicategory of its pinned space. -/
abbrev strictObj (x : X.Object) : MarkedBicat (isMarked_pinned hr hc) := ⟨objectMark x⟩

/-- A morphism of a multi-simplicial space in the bicategory of its pinned space. -/
noncomputable def strictArr (f : (Hom x y).Object) :
    MarkedArr (isMarked_pinned hr hc) (strictObj hr hc x) (strictObj hr hc y) where
  edge := ((pins (homι x y) (hasVertices_homι x y)).app (op ⦋0⦌)).app (op ⦋0⦌) (lineObject f)
  start_eq := by
    refine (congrArg (fun θ => markOf _ (levelMap θ _)) SimplexCategory.δ_one_eq_const).trans ?_
    exact markAt_pins _ _ 0
  end_eq := by
    refine (congrArg (fun θ => markOf _ (levelMap θ _)) SimplexCategory.δ_zero_eq_const).trans ?_
    exact markAt_pins _ _ 1

/-- The edge of a morphism, without its marks. -/
theorem mapPoint_strictArr (f : (Hom x y).Object) :
    mapPoint (pinnedι (firstTwo X)) (strictArr hr hc f).edge = cellVertex f.1 := by
  refine (congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌) (lineObject f))
    (toPinned_comp_ι (rowMap (homι x y)) (hasVertices_homι x y).hasMarks)).trans ?_
  exact map_degenerate (homι x y) f _

/-- The homotopy category of a strict space of morphisms is full in that of the pinned space. -/
theorem bijective_mapπ₀_pins (hX : Canon.IsInjectivelyFibrant X)
    (hr : ∀ a, IsSegalSpace ((firstTwo X).obj a)) (x y : X.Object)
    (s t : ((firstLine (Hom x y)) _⦋0⦌) _⦋0⦌) :
    Function.Bijective
      (SSet.mapπ₀ (mapSpace.map (pins (homι x y) (hasVertices_homι x y)) s t)) := by
  have h := isWeakEquivalence_mapSpace_map_of_levelwise
    (hoPullbackFunctor.lift (hasVertices_homι x y).hasMarks)
    (fun m => (isInjectivelyFibrant_hom x y hX).kanComplex_obj _)
    (fun m => by
      have := (hr (op ⦋1⦌)).kanComplex_obj (op ⦋m⦌)
      have := (hr (op ⦋0⦌)).kanComplex_obj (op ⦋m⦌)
      have : SSet.KanComplex ((vertexRows ((firstTwo X) _⦋0⦌) _⦋1⦌) _⦋m⦌) :=
        kanComplex_vertexPower (op ⦋1⦌) (((firstTwo X) _⦋0⦌).obj (op ⦋m⦌))
      have : SSet.KanComplex (((Functor.const SimplexCategoryᵒᵖ).obj (Δ[0] : SSet.{0})) _⦋m⦌) :=
        kanComplex_stdSimplex_zero
      exact kanComplex_hoPullback _ _)
    (fun m => isWeakEquivalence_homToMarkFibre hX x y (op ⦋m⦌)) s t
  have e : SSet.mapπ₀ (mapSpace.map (pins (homι x y) (hasVertices_homι x y)) s t) = fun c =>
      SSet.mapπ₀ (mapSpace.map (markFibreι (firstTwo X) (objectMark ∘ ![x, y])) _ _)
        (SSet.mapπ₀ (mapSpace.map
          (hoPullbackFunctor.lift (hasVertices_homι x y).hasMarks) s t) c) := by
    refine funext fun c => ?_
    obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
    refine Eq.trans (congrArg (fun k => SSet.mapπ₀ k (SSet.π₀.mk c))
      (mapSpace.map_comp (hoPullbackFunctor.lift (hasVertices_homι x y).hasMarks)
        (markFibreι (firstTwo X) (objectMark ∘ ![x, y])) s t).symm) ?_
    exact (SSet.mapπ₀_mk _ _).trans ((congrArg (SSet.mapπ₀ _) (SSet.mapπ₀_mk _ _)).trans
      (SSet.mapπ₀_mk _ _)).symm
  refine (congrArg Function.Bijective e).mpr ?_
  exact (bijective_mapπ₀_markFibreι hr _ _ _).comp h.bijective_mapπ₀

variable {f g : (Hom x y).Object}

/-- A component of 2-morphisms, as a cell of the pinned space. -/
noncomputable def strictCell (φ : SSet.π₀ ((Hom f g).obj (op (Canon.MultiSimplex.zero n)))) :
    (strictArr hr hc f).point ⟶ (strictArr hr hc g).point :=
  SSet.mapπ₀ (mapSpace.map (pins (homι x y) (hasVertices_homι x y)) _ _)
    (SSet.mapπ₀ (homToLine f g) φ)

/-- The cell of a 2-morphism is that of its edge in the pinned space. -/
theorem arrow_strictCell_mk (k : (Hom f g).Object) :
    HoPoint.arrow (strictCell hr hc (SSet.π₀.mk k)) = HoArrow.ofEdge
      (((pins (homι x y) (hasVertices_homι x y)).app (op ⦋1⦌)).app (op ⦋0⦌) k.1) := by
  have e : (⟨lineObject f, lineObject g, SSet.mapπ₀ (homToLine f g) (SSet.π₀.mk k)⟩ :
      HoArrow (firstLine (Hom x y))) = HoArrow.ofEdge k.1 :=
    (congrArg (fun c => (⟨lineObject f, lineObject g, c⟩ : HoArrow (firstLine (Hom x y))))
      ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk (homToLine_app k)))).trans
        (HoArrow.mk_point_eq_ofEdge _ _ _)
  exact (congrArg (HoArrow.map (pins (homι x y) (hasVertices_homι x y))) e).trans
    (HoArrow.map_ofEdge _ _)

/-- Every cell comes from exactly one component of 2-morphisms. -/
theorem bijective_strictCell (hX : Canon.IsInjectivelyFibrant X) :
    Function.Bijective (strictCell hr hc (f := f) (g := g)) :=
  (bijective_mapπ₀_pins hX hr x y _ _).comp
    (isWeakEquivalence_homToLine (isInjectivelyFibrant_hom x y hX) f g).bijective_mapπ₀

variable (hX : Canon.IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace)

/-- The morphisms between two objects and the components of 2-morphisms, in the bicategory of the
pinned space. -/
noncomputable def strictHom (x y : (triangleCalculus hX hN).Obj) :
    (triangleCalculus hX hN).Arr x y ⥤
      (strictObj hr hc (show X.Object from x) ⟶ strictObj hr hc (show X.Object from y)) :=
  let hS := fun l => (hN.hom hX x y).isSegal 0 l
  let hH := isInjectivelyFibrant_hom x y hX
  let hZ := isSegalSpace_of_canon (isSegalSpace_firstLine hH hS)
  let F := HoPoint.map (hZ := hZ) (hZ' := (isMarked_pinned hr hc).isPinned.segal 1)
    (pins (homι x y) (hasVertices_homι x y))
  { obj := strictArr hr hc
    map := fun φ => strictCell hr hc φ
    map_id := fun f => (congrArg F.map (lineClass_identity (P := Hom (X := X) x y) f)).trans
      (F.map_id _)
    map_comp := fun φ ψ => (congrArg F.map (lineClass_componentComp hH hS φ ψ)).trans
      (F.map_comp _ _) }

instance (x y : (triangleCalculus hX hN).Obj) : (strictHom hr hc hX hN x y).Full :=
  ⟨fun φ => (bijective_strictCell hr hc hX (x := x) (y := y)).2 φ⟩

instance (x y : (triangleCalculus hX hN).Obj) : (strictHom hr hc hX hN x y).Faithful :=
  ⟨fun h => (bijective_strictCell hr hc hX (x := x) (y := y)).1 h⟩

end Published2.Links.HigherCat
