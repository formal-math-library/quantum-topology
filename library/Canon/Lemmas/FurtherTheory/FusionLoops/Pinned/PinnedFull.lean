import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.CellMap
import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.Cover

/-!
# Pinned spaces along levelwise weak equivalences

* `snd`: the second projection of homotopy fibre products, row by row.
* `marksOf`: the marks of the vertices of a point of a pinned space.
* `marksOf_levelMap`: Marks go along operators.
* `marksOf_mapPoint`: Marks go along maps.
* `markedPoint`: a point of level `(0, 0)`, marked by itself.
* `marksOf_markedPoint`: the marked point is marked by its point.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherCat

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

/-- The second projection of homotopy fibre products, row by row. -/
noncomputable def hoPullbackRows.snd {A B C : SimplicialObject (SimplicialObject SSet.{u})}
    (f : A ⟶ C) (g : B ⟶ C) : hoPullbackRows f g ⟶ B where
  app a := hoPullbackFunctor.snd (f.app a) (g.app a)
  naturality _ _ φ := NatTrans.ext (funext fun b => hoPullback.map_snd _ _ _
    (congrArg (fun t => t.app b) (f.naturality φ)).symm
    (congrArg (fun t => t.app b) (g.naturality φ)).symm)

/-- The families of marks, as a row. -/
abbrev marksRow (W : SimplicialObject (SimplicialObject SSet.{u})) (a : SimplexCategoryᵒᵖ) :
    SimplicialObject SSet.{u} :=
  (vertexRows (discreteSpace (levelPoint W 0))).obj a

/-- The families of marks of the points of a level. -/
noncomputable abbrev marksLeg (W : SimplicialObject (SimplicialObject SSet.{u})) :
    pinned W ⟶ vertexRows (discreteSpace (levelPoint W 0)) :=
  hoPullbackRows.snd (vertexLeg W) (markLeg W)

/-- The marks of the vertices of a point of a pinned space. -/
noncomputable abbrev marksOf {W : SimplicialObject (SimplicialObject SSet.{u})} {a : ℕ}
    (x : levelPoint (pinned W) a) : Fin (a + 1) → levelPoint W 0 :=
  (((marksLeg W).app (op ⦋a⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) x

/-- A row of families of marks is constant discrete. -/
noncomputable def marksRowMap (W : SimplicialObject (SimplicialObject SSet.{u}))
    (a : SimplexCategoryᵒᵖ) :
    marksRow W a ⟶ discreteSpace (Fin (a.unop.len + 1) → levelPoint W 0) where
  app _ := { app := fun _ => ↾fun x => x }

/-- A row of families of marks is a Segal space. -/
theorem isSegalSpace_marksRow (W : SimplicialObject (SimplicialObject SSet.{u}))
    (a : SimplexCategoryᵒᵖ) : IsSegalSpace (marksRow W a) :=
  isSegalSpace_comp_vertexPower_obj (isSegalSpace_discreteSpace _) a

/-- A row of families of marks is levelwise discrete. -/
theorem isWeakEquivalence_marksRowMap (W : SimplicialObject (SimplicialObject SSet.{u}))
    (a b : SimplexCategoryᵒᵖ) : IsWeakEquivalence ((marksRowMap W a).app b) :=
  @isWeakEquivalence_of_isIso _ _ _
    ⟨{ app := fun _ => ↾fun x => x }, rfl, rfl⟩

/-- Marks go along operators. -/
theorem marksOf_levelMap {W : SimplicialObject (SimplicialObject SSet.{u})} {a c : ℕ}
    (θ : ⦋c⦌ ⟶ ⦋a⦌) (x : levelPoint (pinned W) a) (v : Fin (c + 1)) :
    marksOf (levelMap θ x) v = marksOf x (θ.toOrderHom v) :=
  congrFun (congrArg (fun f => (f.app (op ⦋0⦌)).app (op ⦋0⦌) x)
    ((marksLeg W).naturality θ.op)) v

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})} {ψ : Y' ⟶ Y}

/-- Marks go along maps. -/
theorem marksOf_mapPoint {a : ℕ} (x : levelPoint (pinned Y') a) (v : Fin (a + 1)) :
    marksOf (mapPoint (pinnedMap ψ) x) v = mapPoint ψ (marksOf x v) := by
  exact congrFun (congrArg (fun t => t.app (op ⦋0⦌) x) (hoPullback.map_snd _ _ _
    (congrArg (fun t => (t.app (op ⦋a⦌)).app (op ⦋0⦌)) (vertexLeg_naturality ψ))
    (congrArg (fun t => (t.app (op ⦋a⦌)).app (op ⦋0⦌)) (markLeg_naturality ψ)))) v

variable (hY : ∀ a, IsSegalSpace (Y.obj a)) (hY' : ∀ a, IsSegalSpace (Y'.obj a))
  (hψ : ∀ a b, IsWeakEquivalence ((ψ.app a).app b))

include hY hY' hψ

/-- The pinned source is levelwise the homotopy pullback of the pinned target along marks. -/
theorem isHomotopyPullback_pinnedMap (a b : SimplexCategoryᵒᵖ) :
    IsHomotopyPullback (((pinnedMap ψ).app a).app b) (((marksLeg Y').app a).app b)
      (((marksLeg Y).app a).app b)
      (((vertexRowsMap (pointsSpaceMap (ψ.app (op ⦋0⦌)))).app a).app b) := by
  have := (hY a).kanComplex_obj b
  have := (hY' a).kanComplex_obj b
  have := (hY (op ⦋0⦌)).kanComplex_obj b
  have := (hY' (op ⦋0⦌)).kanComplex_obj b
  have := discrete_kanComplex.{u} (levelPoint Y 0)
  have := discrete_kanComplex.{u} (levelPoint Y' 0)
  have := kanComplex_vertexPower a ((Y _⦋0⦌).obj b)
  have := kanComplex_vertexPower a ((Y' _⦋0⦌).obj b)
  have : SSet.KanComplex ((marksRow Y a).obj b) :=
    kanComplex_vertexPower a (discrete.obj (levelPoint Y 0))
  have : SSet.KanComplex ((marksRow Y' a).obj b) :=
    kanComplex_vertexPower a (discrete.obj (levelPoint Y' 0))
  have : SSet.KanComplex (((vertexRows (Y _⦋0⦌)).obj a).obj b) :=
    kanComplex_vertexPower a ((Y _⦋0⦌).obj b)
  have : SSet.KanComplex (((vertexRows (Y' _⦋0⦌)).obj a).obj b) :=
    kanComplex_vertexPower a ((Y' _⦋0⦌).obj b)
  let f : (Y.obj a).obj b ⟶ ((vertexRows (Y _⦋0⦌)).obj a).obj b := ((vertexLeg Y).app a).app b
  let g : (marksRow Y a).obj b ⟶ ((vertexRows (Y _⦋0⦌)).obj a).obj b := ((markLeg Y).app a).app b
  let d : (marksRow Y' a).obj b ⟶ (marksRow Y a).obj b :=
    ((vertexRowsMap (pointsSpaceMap (ψ.app (op ⦋0⦌)))).app a).app b
  have h₁ := congrArg (fun t => (t.app a).app b) (vertexLeg_naturality ψ)
  have h₂ : ((markLeg Y').app a).app b ≫ ((vertexRowsMap (ψ.app (op ⦋0⦌))).app a).app b =
      𝟙 _ ≫ d ≫ g :=
    (congrArg (fun t => (t.app a).app b) (markLeg_naturality ψ)).trans (Category.id_comp _).symm
  have hω : IsWeakEquivalence (hoPullback.map (f' := f) (g' := d ≫ g) ((ψ.app a).app b) (𝟙 _)
      (((vertexRowsMap (ψ.app (op ⦋0⦌))).app a).app b) h₁ h₂) :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hψ a b) (isWeakEquivalence_id _)
      ((hψ (op ⦋0⦌) b).vertexPower_map a) h₁ h₂
  have h := isHomotopyPullback_hoPullback_map_snd f g d
  refine (isHomotopyPullback_iff_of_isWeakEquivalence hω (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) (isWeakEquivalence_id _) ?_ ?_ ?_ ?_ ?_ h.w).2 h
  · refine (Category.comp_id _).trans (Eq.trans ?_
      (hoPullback.map_comp _ _ _ h₁ h₂ (f'' := f) (g'' := g) _ _ _
        ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)).symm)
    exact hoPullback.map_congr h₁ (congrArg (fun t => (t.app a).app b) (markLeg_naturality ψ))
      (Category.comp_id _).symm (Category.id_comp _).symm (Category.comp_id _).symm
  · exact (Category.comp_id _).trans
      ((hoPullback.map_snd _ _ _ h₁ h₂).trans (Category.comp_id _)).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact hoPullback.map_snd _ _ _ h₁
      (congrArg (fun t => (t.app a).app b) (markLeg_naturality ψ))

/-- Points lift to any marks over theirs. -/
theorem exists_pinnedPoint_lift {a : ℕ} (ω : levelPoint (pinned Y) a)
    (m : Fin (a + 1) → levelPoint Y' 0) (hm : ∀ v, mapPoint ψ (m v) = marksOf ω v) :
    ∃ ω' : levelPoint (pinned Y') a, marksOf ω' = m ∧
      SSet.π₀.mk (mapPoint (pinnedMap ψ) ω') = SSet.π₀.mk ω := by
  obtain ⟨ω', h₁, h₂⟩ := exists_point_of_cover
    (fun b => ((isSegalSpace_pinned_row hY _).kanComplex_obj b))
    (fun b => (isSegalSpace_marksRow Y' (op ⦋a⦌)).kanComplex_obj b)
    (fun b => (isSegalSpace_marksRow Y (op ⦋a⦌)).kanComplex_obj b)
    (fun b => isHomotopyPullback_pinnedMap hY hY' hψ (op ⦋a⦌) b) ω m
    (congrArg SSet.π₀.mk (funext fun v => (hm v).symm))
  refine ⟨ω', funext fun v => ?_, h₁⟩
  have e : SSet.π₀.mk (X := discrete.obj (levelPoint Y' 0)) (marksOf ω' v) =
      SSet.π₀.mk (X := discrete.obj (levelPoint Y' 0)) (m v) :=
    π₀_mk_app_eq (vertexPower.π (op ⦋a⦌) (discrete.obj (levelPoint Y' 0)) v) h₂
  have : SSet.KanComplex (discrete.obj (levelPoint Y' 0)) := discrete_kanComplex _
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq (discrete.obj (levelPoint Y' 0)) e
  exact γ.src_eq.symm.trans γ.tgt_eq

/-- Classes of arrows of a level of the pinned source are those of the pinned target, between
points with equal marks. -/
theorem bijective_mapπ₀_pinnedMap {a : ℕ} (x y : levelPoint (pinned Y') a) :
    Function.Bijective fun c => (SSet.mapπ₀ (mapSpace.map ((pinnedMap ψ).app (op ⦋a⦌)) x y) c,
      SSet.mapπ₀ (mapSpace.map ((marksLeg Y').app (op ⦋a⦌)) x y) c) :=
  bijective_mapπ₀_pair (marksRowMap Y (op ⦋a⦌)) (isSegalSpace_pinned_row hY' _)
    (isSegalSpace_pinned_row hY _) (isSegalSpace_marksRow Y' _) (isSegalSpace_marksRow Y _)
    (isWeakEquivalence_marksRowMap Y _)
    (fun b => isHomotopyPullback_pinnedMap hY hY' hψ (op ⦋a⦌) b) x y

variable (hW : IsPinned (pinned Y')) (hW' : IsPinned (pinned Y))

/-- A cell between images of points with equal marks is the image of a cell. -/
theorem exists_pinnedCell_lift {a : ℕ} {x y : levelPoint (pinned Y') a}
    {x' y' : levelPoint (pinned Y) a} (hx : mapPoint (pinnedMap ψ) x = x')
    (hy : mapPoint (pinnedMap ψ) y = y') (hxy : marksOf x = marksOf y) (f : hW'.Cell x' y') :
    ∃ g : hW.Cell x y, hW.mapCell hW' (pinnedMap ψ) hx hy g = f := by
  subst hx hy
  obtain ⟨d⟩ : Nonempty (SSet.π₀ (mapSpace (marksRow Y' (op ⦋a⦌))
      ((((marksLeg Y').app (op ⦋a⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) x)
      ((((marksLeg Y').app (op ⦋a⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) y))) := by
    rw [show ((((marksLeg Y').app (op ⦋a⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) x) =
      ((((marksLeg Y').app (op ⦋a⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) y) from hxy]
    exact ⟨SSet.π₀.mk (mapSpace.idPoint _ _)⟩
  obtain ⟨g, hg⟩ := (bijective_mapπ₀_pinnedMap hY hY' hψ x y).2 (f, d)
  exact ⟨g, congrArg Prod.fst hg⟩

/-- Cells with equal images are equal. -/
theorem pinnedCell_ext {a : ℕ} {x y : levelPoint (pinned Y') a} {x' y' : levelPoint (pinned Y) a}
    (hx : mapPoint (pinnedMap ψ) x = x') (hy : mapPoint (pinnedMap ψ) y = y') {g g' : hW.Cell x y}
    (e : hW.mapCell hW' (pinnedMap ψ) hx hy g = hW.mapCell hW' (pinnedMap ψ) hx hy g') :
    g = g' := by
  subst hx hy
  refine (bijective_mapπ₀_pinnedMap hY hY' hψ x y).1 (Prod.ext e ?_)
  exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (arrow_ext_of_discrete
    (marksRowMap Y' (op ⦋a⦌)) (isSegalSpace_marksRow Y' _)
    (isWeakEquivalence_marksRowMap Y' _)
    (a := ((HoPoint.arrow g).map ((marksLeg Y').app (op ⦋a⦌))))
    (b := ((HoPoint.arrow g').map ((marksLeg Y').app (op ⦋a⦌)))) rfl rfl)).2)).2

end HigherCat.Bridge

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherCat

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace HigherCat.Bridge

variable {W W' : SimplicialObject (SimplicialObject SSet.{u})}

/-- The degenerate point of dimension zero is the point. -/
theorem levelMap_zero (x : levelPoint W 0) (θ : ⦋0⦌ ⟶ ⦋0⦌) : levelMap θ x = x := by
  rw [show θ = 𝟙 _ from Subsingleton.elim _ _]
  simp [levelMap]

/-- At level `0` the map from the points is the identity. -/
theorem pointsMap_app_zero (Z : SimplicialObject SSet.{u}) (y : (Z _⦋0⦌) _⦋0⦌) :
    ((pointsMap Z).app (op ⦋0⦌)).app (op ⦋0⦌) y = y := by
  change (discreteVertexMap id ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app (op ⦋0⦌) y = y
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id, Z.map_id,
    Category.comp_id, discreteVertexMap_app_zero]
  rfl

/-- A point of level `(0, 0)` and its constant family of marks. -/
theorem vertexLeg_app_eq_markLeg_app (y : levelPoint W 0) :
    (((vertexLeg W).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) y =
      (((markLeg W).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) fun _ => y := by
  funext v
  exact (levelMap_zero y (SimplexCategory.const ⦋0⦌ ⦋0⦌ v)).trans
    (pointsMap_app_zero (W _⦋0⦌) y).symm

/-- A point of level `(0, 0)`, marked by itself. -/
noncomputable def markedPoint (y : levelPoint W 0) : levelPoint (pinned W) 0 :=
  hoPullbackFunctor.pairPoint ((vertexLeg W).app (op ⦋0⦌)) ((markLeg W).app (op ⦋0⦌))
    (x := y) (x' := fun _ => y) (vertexLeg_app_eq_markLeg_app y)

end HigherCat.Bridge

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherCat

universe u

open CategoryTheory Simplicial Opposite HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat.Bridge

variable {W W' : SimplicialObject (SimplicialObject SSet.{u})}

/-- The marked point is marked by its point. -/
theorem marksOf_markedPoint (y : levelPoint W 0) : marksOf (markedPoint y) = fun _ => y :=
  (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
    (hoPullback.lift_snd _)).trans (SSet.yonedaEquiv_const _))

end HigherCat.Bridge

end FurtherTheory.FusionLoops
