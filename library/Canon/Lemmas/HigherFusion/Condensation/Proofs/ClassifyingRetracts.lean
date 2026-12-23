/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.HigherFusion.Condensation.Condenses
import Canon.Lemmas.Checks.InfinityCat.Proofs.ClassifyingEquivalence
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.OneFoldSegal
import Canon.Lemmas.HigherCat.VertexFibre
import Canon.Lemmas.InfinityCat.BarTautologicalMap
import Canon.Lemmas.CobordismLurie.FirstHoCat.HoCat
import Canon.Lemmas.InfinityCat.NerveUniversalArrow
import Canon.Lemmas.InfinityTwo.CompleteRows
import Canon.Lemmas.LanglandsTheory.Rigidity.MapSpaceVertices

/-!
# Condensations in classifying diagrams are retractions

An object of the classifying diagram of an infinity-category condenses exactly onto its retracts in
the homotopy category.

## Main result

* `HigherFusion.condenses_iff_exists_compStruct`
-/

universe u

open CategoryTheory SSet Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open InfinityCat MonoidalCategory
open SSet.Truncated (HomotopyCategory)
open Checks.FullyFaithfulSegal (objectOf arrows isWeakEquivalence_compare)
open InfinityCat.BarTautological (diagramVertexEquiv diagramVertexEquiv_map)
open InfinityCat.MapSpace (vertexEdge exists_vertexEdge_eq vertexEdge_eq_edge)

noncomputable section

namespace HigherFusion

/-- In dimension one a condensation is a pair of arrows with an identity as composite. -/
theorem condenses_iff_exists_isComposite {X : NUpleSimplicialSpace.{u} 1}
    (hX : ∀ K, KanComplex (X.obj K)) {x y : X.Obj} : Condenses X x y ↔
      ∃ (i : SSet.π₀ (mapSpace X.zeroSlice (X.objZero y) (X.objZero x)))
        (r : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y))),
        IsComposite X.zeroSlice i r (SSet.π₀.mk (mapSpace.idPoint X.zeroSlice (X.objZero y))) := by
  constructor
  · rintro ⟨t, c⟩
    exact ⟨_, _, t, rfl, rfl, (SSet.π₀.sound c).trans (congrArg SSet.π₀.mk (idHom_eq_idPoint _ y))⟩
  · rintro ⟨i, r, t, -, -, h⟩
    have := kanComplex_homSpace_obj hX y y (op (zeroIndex 0))
    have h' : (SSet.π₀.mk (objMap (X.compComposite y x y) t) :
        SSet.π₀ ((X.homSpace y y).obj (op (zeroIndex 0)))) = SSet.π₀.mk (X.idHom y) :=
      h.trans (congrArg SSet.π₀.mk (idHom_eq_idPoint _ y)).symm
    obtain ⟨c⟩ := SSet.exists_edge_of_π₀_eq h'
    exact ⟨t, c⟩

variable {D : SSet.{u}}

/-- The vertices of the space of objects of a classifying diagram are its objects. -/
theorem diagramVertexEquiv_objZero (x : (classifyingSegalSpace.obj D).Obj) :
    diagramVertexEquiv D 0 ((classifyingSegalSpace.obj D).objZero x) = objectOf x :=
  (classifyingSegalSpace.evalAt_app_vertex ((classifyingSegalSpace.obj D).objZero x).1).symm

/-- The simplices of an infinity-category are vertices of its classifying diagram, compatibly with
the structure maps. -/
theorem map_diagramVertexEquiv_symm {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (s : D _⦋n⦌) :
    ((classifyingDiagram D).map θ.op).app _ ((diagramVertexEquiv D n).symm s) =
      (diagramVertexEquiv D m).symm (D.map θ.op s) :=
  (Equiv.eq_symm_apply _).2 ((diagramVertexEquiv_map D θ _).trans
    (congrArg (D.map θ.op) (Equiv.apply_symm_apply _ _)))

/-- The objects of an infinity-category as vertices of its classifying diagram. -/
theorem symm_objectOf (x : (classifyingSegalSpace.obj D).Obj) :
    (diagramVertexEquiv D 0).symm (objectOf x) = (classifyingSegalSpace.obj D).objZero x :=
  (Equiv.symm_apply_eq _).2 (diagramVertexEquiv_objZero x).symm

variable {x y z : (classifyingSegalSpace.obj D).Obj}

/-- The source of an arrow of an infinity-category, in its classifying diagram. -/
theorem edgeSource_symm (e : SSet.Edge (objectOf x) (objectOf y)) :
    edgeSource (classifyingSegalSpace.obj D).zeroSlice ((diagramVertexEquiv D 1).symm e.edge) =
      (classifyingSegalSpace.obj D).objZero x := by
  refine (map_diagramVertexEquiv_symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) _).trans ?_
  rw [← symm_objectOf, show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 from by
    ext j; fin_cases j; rfl]
  exact congrArg _ e.src_eq

/-- The target of an arrow of an infinity-category, in its classifying diagram. -/
theorem edgeTarget_symm (e : SSet.Edge (objectOf x) (objectOf y)) :
    edgeTarget (classifyingSegalSpace.obj D).zeroSlice ((diagramVertexEquiv D 1).symm e.edge) =
      (classifyingSegalSpace.obj D).objZero y := by
  refine (map_diagramVertexEquiv_symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) _).trans ?_
  rw [← symm_objectOf, show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 from by
    ext j; fin_cases j; rfl]
  exact congrArg _ e.tgt_eq

/-- The arrow of the classifying diagram that an arrow of the infinity-category is. -/
def classifyingArrow (e : SSet.Edge (objectOf x) (objectOf y)) :
    (mapSpace (classifyingSegalSpace.obj D).zeroSlice ((classifyingSegalSpace.obj D).objZero x)
      ((classifyingSegalSpace.obj D).objZero y)) _⦋0⦌ :=
  mapSpace.point (classifyingSegalSpace.obj D).zeroSlice _ (edgeSource_symm e) (edgeTarget_symm e)

/-- The point of the space of arrows that an arrow gives, however its ends are named. -/
theorem point_eq_arrowPoint {a : ((classifyingSegalSpace.obj D).zeroSlice _⦋1⦌) _⦋0⦌}
    (e : SSet.Edge (objectOf x) (objectOf y)) (h : a = (diagramVertexEquiv D 1).symm e.edge)
    (hx : edgeSource (classifyingSegalSpace.obj D).zeroSlice a =
      (classifyingSegalSpace.obj D).objZero x)
    (hy : edgeTarget (classifyingSegalSpace.obj D).zeroSlice a =
      (classifyingSegalSpace.obj D).objZero y) :
    mapSpace.point (classifyingSegalSpace.obj D).zeroSlice a hx hy = classifyingArrow e := by
  subst h
  rfl

/-- The identities of an infinity-category are those of its classifying diagram. -/
theorem idPoint_eq_arrowPoint (x : (classifyingSegalSpace.obj D).Obj) :
    mapSpace.idPoint (classifyingSegalSpace.obj D).zeroSlice
      ((classifyingSegalSpace.obj D).objZero x) = classifyingArrow (SSet.Edge.id (objectOf x)) := by
  rw [mapSpace.idPoint_eq_point]
  refine point_eq_arrowPoint _ ?_ _ _
  rw [← symm_objectOf]
  exact map_diagramVertexEquiv_symm (SimplexCategory.σ 0) _

/-- The triangles of an infinity-category give composites in its classifying diagram. -/
theorem isComposite_arrowPoint {e : SSet.Edge (objectOf x) (objectOf y)}
    {f : SSet.Edge (objectOf y) (objectOf z)} {g : SSet.Edge (objectOf x) (objectOf z)}
    (s : SSet.Edge.CompStruct e f g) : IsComposite (classifyingSegalSpace.obj D).zeroSlice
      (SSet.π₀.mk (classifyingArrow e)) (SSet.π₀.mk (classifyingArrow f))
      (SSet.π₀.mk (classifyingArrow g)) := by
  let t := (diagramVertexEquiv D 2).symm s.simplex
  have h₂ : ((classifyingSegalSpace.obj D).zeroSlice.δ 2).app (op ⦋0⦌) t =
      (diagramVertexEquiv D 1).symm e.edge :=
    (map_diagramVertexEquiv_symm (SimplexCategory.δ 2) _).trans (congrArg _ s.d₂)
  have h₀ : ((classifyingSegalSpace.obj D).zeroSlice.δ 0).app (op ⦋0⦌) t =
      (diagramVertexEquiv D 1).symm f.edge :=
    (map_diagramVertexEquiv_symm (SimplexCategory.δ 0) _).trans (congrArg _ s.d₀)
  have h₁ : ((classifyingSegalSpace.obj D).zeroSlice.δ 1).app (op ⦋0⦌) t =
      (diagramVertexEquiv D 1).symm g.edge :=
    (map_diagramVertexEquiv_symm (SimplexCategory.δ 1) _).trans (congrArg _ s.d₁)
  let X := (classifyingSegalSpace.obj D).zeroSlice
  refine ⟨compSpace.point X t
    ((edgeSource_δ X t 2).symm.trans ((congrArg (edgeSource X) h₂).trans (edgeSource_symm e)))
    ((edgeSource_δ X t 0).symm.trans ((congrArg (edgeSource X) h₀).trans (edgeSource_symm f)))
    ((edgeTarget_δ X t 0).symm.trans ((congrArg (edgeTarget X) h₀).trans (edgeTarget_symm f))),
    ?_, ?_, ?_⟩
  · exact congrArg SSet.π₀.mk ((compSpace.first_point X t _ _ _).trans
      (point_eq_arrowPoint e h₂ _ _))
  · exact congrArg SSet.π₀.mk ((compSpace.second_point X t _ _ _).trans
      (point_eq_arrowPoint f h₀ _ _))
  · exact congrArg SSet.π₀.mk ((compSpace.composite_point X t _ _ _).trans
      (point_eq_arrowPoint g h₁ _ _))

/-- The arrow that a vertex of a mapping space is. -/
theorem ihomVertexEquiv_fst {a b : D _⦋0⦌} (v : (SSet.mapSpace D a b) _⦋0⦌) :
    ihomVertexEquiv Δ[1] D
      ((Limits.pullback.fst _ _ : SSet.mapSpace D a b ⟶ (ihom Δ[1]).obj D).app _ v) =
        CartesianMonoidalCategory.lift (SSet.const v) (𝟙 Δ[1]) ≫ mapSpaceEval D a b := by
  refine (congrArg MonoidalClosed.uncurry' (unitHomEquiv_symm_app
    (Limits.pullback.fst _ _ : SSet.mapSpace D a b ⟶ (ihom Δ[1]).obj D) v)).trans ?_
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_
  rfl

/-- The vertices of the map to a homotopy pullback with the point that a square gives. -/
theorem hoPullback_lift_app {W A C : SSet.{u}} {a : W ⟶ A} {b : W ⟶ Δ[0]} {f : A ⟶ C}
    {g : Δ[0] ⟶ C} (w : a ≫ f = b ≫ g) (v : W _⦋0⦌) {p : A _⦋0⦌} (hp : a.app _ v = p)
    (w' : SSet.const p ≫ f = 𝟙 Δ[0] ≫ g) :
    (hoPullback.lift w).app _ v = SSet.yonedaEquiv (hoPullback.lift w') := by
  subst hp
  have h := SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm v) (hoPullback.lift w)
  rw [Equiv.apply_symm_apply] at h
  refine h.symm.trans (congrArg SSet.yonedaEquiv ((hoPullback.comp_lift _ _).trans
    (hoPullback.lift_congr _ ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _))))
  rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]

variable [Quasicategory D]

/-- The vertices of the mapping spaces are the arrows of the classifying diagram. -/
theorem arrows_app (v : (D.mapSpace (objectOf x) (objectOf y)) _⦋0⦌) :
    (arrows (objectOf x) (objectOf y)).app _ v =
      (diagramVertexEquiv D 1).symm (vertexEdge v).edge :=
  (Equiv.eq_symm_apply _).2 (congrArg SSet.yonedaEquiv (ihomVertexEquiv_fst v))

/-- The mapping spaces of an infinity-category are those of its classifying diagram, by the
inclusion of the arrows. -/
theorem bijective_arrowPoint (x y : (classifyingSegalSpace.obj D).Obj) :
    ∃ c : D.mapSpace (objectOf x) (objectOf y) ⟶ mapSpace (classifyingSegalSpace.obj D).zeroSlice
      ((classifyingSegalSpace.obj D).objZero x) ((classifyingSegalSpace.obj D).objZero y),
      Function.Bijective (SSet.mapπ₀ c) ∧ ∀ v, c.app _ v = classifyingArrow (vertexEdge v) := by
  exact ⟨hoPullback.lift (Checks.FullyFaithfulSegal.isPullback_arrows rfl rfl).w,
    (isWeakEquivalence_compare (x := x) (y := y) rfl rfl).bijective_mapπ₀, fun v =>
      hoPullback_lift_app _ v (arrows_app v) _⟩

/-- Every arrow of the classifying diagram is one of the infinity-category, up to a path. -/
theorem exists_mk_arrowPoint_eq (c : SSet.π₀ (mapSpace (classifyingSegalSpace.obj D).zeroSlice
    ((classifyingSegalSpace.obj D).objZero x) ((classifyingSegalSpace.obj D).objZero y))) :
    ∃ e : SSet.Edge (objectOf x) (objectOf y), SSet.π₀.mk (classifyingArrow e) = c := by
  obtain ⟨φ, hφ, h⟩ := bijective_arrowPoint x y
  obtain ⟨a, rfl⟩ := hφ.2 c
  obtain ⟨v, rfl⟩ := a.mk_surjective
  exact ⟨vertexEdge v, (congrArg _ (h v)).symm.trans (SSet.mapπ₀_mk _ _).symm⟩

/-- Arrows joined by a path in the classifying diagram are homotopic. -/
theorem homMk_eq_of_mk_arrowPoint_eq {e f : SSet.Edge (objectOf x) (objectOf y)}
    (h : SSet.π₀.mk (classifyingArrow e) = SSet.π₀.mk (classifyingArrow f)) :
    HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk f.toTruncated := by
  obtain ⟨v, rfl⟩ := exists_vertexEdge_eq e
  obtain ⟨w, rfl⟩ := exists_vertexEdge_eq f
  obtain ⟨φ, hφ, h'⟩ := bijective_arrowPoint x y
  have := underObjects.kanComplex_mapSpace (objectOf x) (objectOf y)
  obtain ⟨g⟩ := SSet.exists_edge_of_π₀_eq (hφ.1 (a₁ := SSet.π₀.mk v) (a₂ := SSet.π₀.mk w) (by
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, h', h', h]))
  have := LanglandsTheory.homMk_edge_eq_of_edge (𝟙 _) g
  rw [vertexEdge_eq_edge, vertexEdge_eq_edge, SSet.yonedaEquiv_symm_zero,
    SSet.yonedaEquiv_symm_zero]
  simpa only [Category.comp_id] using this

/-- **Condensates are retracts**: an object of the classifying diagram of an infinity-category
condenses onto another one exactly if a triangle makes the latter a retract. -/
theorem condenses_iff_exists_compStruct : Condenses (classifyingSegalSpace.obj D) x y ↔
    ∃ (i : SSet.Edge (objectOf y) (objectOf x)) (r : SSet.Edge (objectOf x) (objectOf y)),
      Nonempty (SSet.Edge.CompStruct i r (SSet.Edge.id (objectOf y))) := by
  rw [condenses_iff_exists_isComposite (FurtherTheory.kanComplex_classifyingSegalSpace D),
    idPoint_eq_arrowPoint]
  refine ⟨fun ⟨a, b, h⟩ => ?_, fun ⟨i, r, ⟨s⟩⟩ => ⟨_, _, isComposite_arrowPoint s⟩⟩
  obtain ⟨i, rfl⟩ := exists_mk_arrowPoint_eq a
  obtain ⟨r, rfl⟩ := exists_mk_arrowPoint_eq b
  obtain ⟨q, hq⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk i.toTruncated ≫ HomotopyCategory.homMk r.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff i r q).2 hq.symm
  have hD : IsNFoldSegal (classifyingSegalSpace.obj D) :=
    ((isCompleteNFoldSegal_ofSimplicial_iff (classifyingDiagram D)).2
      (AdditionalLemmas.InfinityTwo.isCompleteSegalSpace_classifyingDiagram D)).1
  exact ⟨i, r, (TwoCells.nonempty_compStruct_iff i r _).2 (hq.symm.trans
    (homMk_eq_of_mk_arrowPoint_eq ((SegalComposition.existsUnique
      (hD.isSegalSpace_curry_comp_evaluation (op (zeroIndex 0))) _ _).unique
        (isComposite_arrowPoint s) h)))⟩

end HigherFusion

end
