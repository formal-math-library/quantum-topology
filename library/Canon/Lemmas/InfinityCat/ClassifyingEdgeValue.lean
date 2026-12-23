import Canon.InfinityCat.ClassifyingArrows
import Canon.Lemmas.HigherCat.ClosedCellPath
import Canon.Lemmas.HigherCat.Strictification
import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.GammaDiagonalTransformation
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.Stable.Additive.IsoSquare

/-!
# Values at closed morphisms of natural transformations into classifying diagrams

For a natural transformation into the classifying diagrams of a diagram of quasicategories on
`Γ`, the value at a closed morphism, read at an object of the unit part joined to its ends, is
the arrow of the transformation conjugated by the two joining equivalences.

## Main results

* `InfinityCat.classifyingSegalSpace.isEdgeValue_ofNatTrans`: the value when the ends are the
  chosen object.
* `InfinityCat.classifyingSegalSpace.exists_isEdgeValue_ofNatTrans`: the value in general.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open SSet.Truncated.HomotopyCategory (homMk homMk_comp_homMk)

namespace InfinityCat

variable {T : SSet.{u}}

/-- The map of the vertex given by a curried map is the map restricted to the vertex. -/
theorem homVertexEquiv_symm_yonedaEquiv_curry {K : SSet.{u}} (f : K ⊗ Δ[0] ⟶ T) :
    (homVertexEquiv K T).symm (SSet.yonedaEquiv (MonoidalClosed.curry f)) =
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ f := by
  rw [show SSet.yonedaEquiv (MonoidalClosed.curry f) =
      (MonoidalClosed.curry f).app _ (SSet.yonedaEquiv (𝟙 _)) from
    (congrArg SSet.yonedaEquiv (Category.id_comp _)).symm.trans (SSet.yonedaEquiv_comp _ _),
    homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry,
    SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1)
      (SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))))
      (SSet.stdSimplex.obj₀Equiv (SSet.stdSimplex.obj₀Equiv.symm 0)))]

/-- Two vertices of maps out of a simplex are equal when their simplices are. -/
theorem ihom_vertex_ext {d : SimplexCategory}
    {w w' : ((ihom (SSet.stdSimplex.{u}.obj d)).obj T) _⦋0⦌}
    (h : SSet.yonedaEquiv ((homVertexEquiv _ T).symm w) =
      SSet.yonedaEquiv ((homVertexEquiv _ T).symm w')) : w = w' :=
  (homVertexEquiv _ T).symm.injective (SSet.yonedaEquiv.injective h)

/-- The vertices of maps out of a simplex restrict as the simplices do. -/
theorem yonedaEquiv_homVertexEquiv_symm_pre {d d' : SimplexCategory} (θ : d' ⟶ d)
    (w : ((ihom (SSet.stdSimplex.{u}.obj d)).obj T) _⦋0⦌) :
    SSet.yonedaEquiv ((homVertexEquiv _ T).symm
        (((MonoidalClosed.pre (SSet.stdSimplex.{u}.map θ)).app T).app _ w)) =
      T.map θ.op (SSet.yonedaEquiv ((homVertexEquiv _ T).symm w)) := by
  rw [homVertexEquiv_symm_pre_app, SSet.yonedaEquiv_naturality]

namespace classifyingSegalSpace

/-- A monotone map from `[1]` to itself is the identity or constant. -/
theorem eq_id_or_const (e : ⦋1⦌ ⟶ ⦋1⦌) :
    e = 𝟙 _ ∨ ∃ j, e = SimplexCategory.const ⦋1⦌ ⦋1⦌ j := by
  have hle : e.toOrderHom 0 ≤ e.toOrderHom 1 := e.toOrderHom.monotone (Fin.zero_le _)
  by_cases h : e.toOrderHom 0 = e.toOrderHom 1
  · refine Or.inr ⟨e.toOrderHom 0, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun l => ?_))⟩
    fin_cases l
    exacts [rfl, h.symm]
  · refine Or.inl (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => ?_)))
    have h' := lt_of_le_of_ne hle h
    have hlt : ((e.toOrderHom 1 : Fin 2) : ℕ) < 2 := (e.toOrderHom 1 : Fin 2).isLt
    fin_cases l
    · exact Fin.ext (show ((e.toOrderHom 0 : Fin 2) : ℕ) = 0 by omega)
    · exact Fin.ext (show ((e.toOrderHom 1 : Fin 2) : ℕ) = 1 by omega)

/-- A square with invertible sides in the second direction is a path of arrows. -/
theorem curry_mem_core [Quasicategory T] (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ T)
    (h₀ : T.IsInvertibleEdge (z.app _ (unitSquareEdge.{u} 0 0 0 1).edge))
    (h₁ : T.IsInvertibleEdge (z.app _ (unitSquareEdge.{u} 1 0 1 1).edge)) :
    SSet.yonedaEquiv (MonoidalClosed.curry z) ∈
      (core ((ihom (Δ[1] : SSet.{u})).obj T)).obj (op ⦋1⦌) := by
  intro e
  have h := isInvertibleEdge_curry_of_components (_ ◁ SSet.stdSimplex.{u}.map e ≫ z) fun k => by
    rw [lift_whiskerLeft_assoc, Category.id_comp, SSet.yonedaEquiv_comp]
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective k
    rcases (show e = 𝟙 _ ∨ ∃ j, e = SimplexCategory.const ⦋1⦌ ⦋1⦌ j from eq_id_or_const e) with
      rfl | ⟨j, rfl⟩
    · fin_cases i
      · refine cast (congrArg T.IsInvertibleEdge (congrArg (z.app _) ?_)) h₀
        exact Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
          (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      · refine cast (congrArg T.IsInvertibleEdge (congrArg (z.app _) ?_)) h₁
        exact Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
          (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
    · refine ⟨(Edge.InvStruct.invStructId
        (z.app _ (SSet.stdSimplex.obj₀Equiv.symm i, SSet.stdSimplex.obj₀Equiv.symm j))).ofEq ?_⟩
      refine (σ_naturality_apply z 0 _).symm.trans (congrArg (z.app _) ?_)
      exact Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
  rw [MonoidalClosed.curry_natural_left, ← SSet.yonedaEquiv_naturality] at h
  obtain ⟨I⟩ := h
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- The invertible edge of a path in the space of objects. -/
theorem isInvertibleEdge_evalAt [Quasicategory T]
    (ε : ((classifyingSegalSpace.obj T).zeroSlice _⦋0⦌) _⦋1⦌) :
    T.IsInvertibleEdge
      ((SSet.evalAt T (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌) ε.1) := by
  have h := isInvertibleEdge_of_edge_eq
    (f' := Edge.mk' ε.1) (by simp only [Edge.mk'_edge, op_id, Functor.map_id_apply]) (ε.2 (𝟙 _))
  exact (isInvertibleEdge_iff_edge _).1
    (h.map (SSet.evalAt T (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))))

/-- The simplex of a vertex of maps out of the point is its value at the point. -/
theorem evalAt_app_vertex (w : ((ihom (Δ[0] : SSet.{u})).obj T) _⦋0⦌) :
    (SSet.evalAt T (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app _ w =
      SSet.yonedaEquiv ((homVertexEquiv _ T).symm w) := by
  rw [homVertexEquiv_symm_eq_lift_ev, SSet.yonedaEquiv_comp, SSet.evalAt, NatTrans.comp_app_apply]
  refine congrArg (((ihom.ev (Δ[0] : SSet.{u})).app T).app _) (Prod.ext ?_ ?_)
  · exact SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1)
      (SSet.stdSimplex.obj₀Equiv _) (SSet.stdSimplex.obj₀Equiv _))
  · exact (CategoryTheory.Functor.map_id_apply _ _ _).symm.trans
      (congrArg (fun t => ((ihom (Δ[0] : SSet.{u})).obj T).map t w) (Subsingleton.elim _ _))

/-- Maps out of the point are determined by their value at the point. -/
theorem evalAt_app_injective {d : SimplexCategory}
    {w w' : ((ihom (Δ[0] : SSet.{u})).obj T).obj (op d)}
    (h : (SSet.evalAt T (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app _ w =
      (SSet.evalAt T (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app _ w') : w = w' := by
  apply SSet.yonedaEquiv.symm.injective
  apply MonoidalClosed.uncurry_injective
  have e : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (snd Δ[0] _) =
      𝟙 (Δ[0] ⊗ SSet.stdSimplex.{u}.obj d) :=
    CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by rw [lift_snd, Category.id_comp])
  have hev : ∀ x : ((ihom (Δ[0] : SSet.{u})).obj T).obj (op d),
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm x) = snd Δ[0] _ ≫ SSet.yonedaEquiv.symm
        ((SSet.evalAt T (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app _ x) := fun x => by
    rw [← SSet.yonedaEquiv_symm_comp, SSet.evalAt, comp_lift_const_assoc,
      MonoidalClosed.uncurry_eq, ← Category.assoc (snd _ _), comp_lift, SSet.comp_const,
      Category.comp_id, e, Category.id_comp]
  rw [hev, hev, h]

/-- The simplices of the ends of the path of a square. -/
theorem evalAt_pre_curry (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ T) (j : Fin 2) :
    (SSet.evalAt T (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌)
        (((MonoidalClosed.pre (SSet.stdSimplex.{u}.map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ j))).app T).app _
          (SSet.yonedaEquiv (MonoidalClosed.curry z))) =
      z.app _ (unitSquareEdge.{u} j 0 j 1 le_rfl (Fin.zero_le _)).edge := by
  rw [← SSet.yonedaEquiv_comp, MonoidalClosed.curry_pre_app, SSet.evalAt,
    ← SSet.yonedaEquiv_comp, comp_lift_const_assoc, ← MonoidalClosed.uncurry_eq,
    MonoidalClosed.uncurry_curry, lift_whiskerRight_assoc, SSet.yonedaEquiv_comp]
  refine congrArg (z.app _) (Prod.ext ?_ ?_) <;>
    exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> fin_cases j <;> rfl

/-- The simplices of the vertices of the path of a square. -/
theorem yonedaEquiv_δ_curry (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ T) :
    SSet.yonedaEquiv ((homVertexEquiv _ T).symm
        (((ihom (Δ[1] : SSet.{u})).obj T).δ 1 (SSet.yonedaEquiv (MonoidalClosed.curry z)))) =
      z.app _ (unitSquareEdge.{u} 0 0 1 0).edge ∧
    SSet.yonedaEquiv ((homVertexEquiv _ T).symm
        (((ihom (Δ[1] : SSet.{u})).obj T).δ 0 (SSet.yonedaEquiv (MonoidalClosed.curry z)))) =
      z.app _ (unitSquareEdge.{u} 0 1 1 1).edge := by
  refine ⟨?_, ?_⟩ <;>
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← MonoidalClosed.curry_natural_left,
      homVertexEquiv_symm_yonedaEquiv_curry, lift_whiskerLeft_assoc, SSet.yonedaEquiv_comp]
    refine congrArg (z.app _) (Prod.ext ?_ ?_) <;>
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

variable {F : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)} {S : SegalGamma ⥤ SSet.{u}}
  {X : SSet.{u}}

/-- A closed morphism whose value is joined to an arrow at the unit `o` by a path over paths of
the unit part has that arrow as value. -/
theorem isLoopValue_ofNatTrans {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)} (η : F ⟶ A)
    (p : ((F.obj (1 : ℕ)).obj (op (loopIndex 1 (zeroIndex 0)))) _⦋0⦌)
    (hp : closedCells.HasUnitFaces 1 F (zeroIndex 0) p) (o : (A.obj (0 : ℕ)).Obj)
    {g' : ((A.obj (1 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌}
    (hs : edgeSource (A.obj (1 : ℕ)).zeroSlice g' =
      (A.obj (1 : ℕ)).objZero (HigherCat.gammaBase A o (1 : ℕ)))
    (ht : edgeTarget (A.obj (1 : ℕ)).zeroSlice g' =
      (A.obj (1 : ℕ)).objZero (HigherCat.gammaBase A o (1 : ℕ)))
    (σ : SSet.Edge (((η.app (1 : ℕ)).app (op (loopIndex 1 (zeroIndex 0)))).app (op ⦋0⦌) p) g')
    (γs : SSet.Edge (edgeSource (A.obj (0 : ℕ)).zeroSlice (((η.app (0 : ℕ)).app
      (op (loopIndex 1 (zeroIndex 0)))).app (op ⦋0⦌)
        (closedCells.unitCell F (loopIndex 1 (zeroIndex 0)) p))) ((A.obj (0 : ℕ)).objZero o))
    (γt : SSet.Edge (edgeTarget (A.obj (0 : ℕ)).zeroSlice (((η.app (0 : ℕ)).app
      (op (loopIndex 1 (zeroIndex 0)))).app (op ⦋0⦌)
        (closedCells.unitCell F (loopIndex 1 (zeroIndex 0)) p))) ((A.obj (0 : ℕ)).objZero o))
    (hσs : ((A.obj (1 : ℕ)).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋1⦌)
        σ.edge =
      ((zeroSliceHom (A.map (SegalGamma.unitHom (1 : ℕ)))).app (op ⦋0⦌)).app (op ⦋1⦌) γs.edge)
    (hσt : ((A.obj (1 : ℕ)).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋1⦌)
        σ.edge =
      ((zeroSliceHom (A.map (SegalGamma.unitHom (1 : ℕ)))).app (op ⦋0⦌)).app (op ⦋1⦌) γt.edge) :
    symmMonoidalFun.IsLoopValue 1 (n := 0) (symmMonoidalFun.ofNatTrans η) p o
      (mapSpace.point (A.obj (1 : ℕ)).zeroSlice g' hs ht) := by
  have hu := closedCells.unitCell_app η (loopIndex 1 (zeroIndex 0)) p
  have hg := hp.app η
  have h := closedCells.π₀_mk_ofCell_eq_ofLoop_point o hg hs ht σ
    (SSet.Edge.mk γs.edge (γs.src_eq.trans (congrArg (edgeSource _) hu).symm) γs.tgt_eq)
    (SSet.Edge.mk γt.edge (γt.src_eq.trans (congrArg (edgeTarget _) hu).symm) γt.tgt_eq) hσs hσt
  refine ⟨hp, ?_⟩
  have h' := congrArg (SSet.mapπ₀ ((closedCellsMap 1 (symmMonoidalFun.resolutionUnit A)).app
    (op (zeroIndex 0)))) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
  refine Eq.trans (congrArg SSet.π₀.mk ?_) h'
  rw [symmMonoidalFun.strictify_ofNatTrans, closedCellsMap_comp, ← closedCellsMap_app_ofCell]
  rfl

/-- The value of a natural transformation at a closed morphism with both ends at `o` is its
arrow. -/
theorem isEdgeValue_ofNatTrans (φ : (S ⋙ classifyingSegalSpace).obj (1 : ℕ) ⟶
      classifyingSegalSpace.obj X) (η : F ⟶ S ⋙ classifyingSegalSpace)
    (p : ((F.obj (1 : ℕ)).obj (op (loopIndex 1 (zeroIndex 0)))) _⦋0⦌)
    (hp : closedCells.HasUnitFaces 1 F (zeroIndex 0) p)
    (o : ((S ⋙ classifyingSegalSpace).obj (0 : ℕ)).Obj)
    (hs₀ : edgeSource ((S ⋙ classifyingSegalSpace).obj (0 : ℕ)).zeroSlice (((η.app (0 : ℕ)).app
      (op (loopIndex 1 (zeroIndex 0)))).app (op ⦋0⦌)
        (closedCells.unitCell F (loopIndex 1 (zeroIndex 0)) p)) =
      ((S ⋙ classifyingSegalSpace).obj (0 : ℕ)).objZero o)
    (ht₀ : edgeTarget ((S ⋙ classifyingSegalSpace).obj (0 : ℕ)).zeroSlice (((η.app (0 : ℕ)).app
      (op (loopIndex 1 (zeroIndex 0)))).app (op ⦋0⦌)
        (closedCells.unitCell F (loopIndex 1 (zeroIndex 0)) p)) =
      ((S ⋙ classifyingSegalSpace).obj (0 : ℕ)).objZero o)
    {m : X _⦋0⦌} (e : SSet.Edge m m)
    (he : e.edge = SSet.yonedaEquiv ((homVertexEquiv _ _).symm
      ((φ.app (op (loopIndex 1 (zeroIndex 0)))).app (op ⦋0⦌)
        (((η.app (1 : ℕ)).app (op (loopIndex 1 (zeroIndex 0)))).app (op ⦋0⦌) p)).1)) :
    IsEdgeValue φ (symmMonoidalFun.ofNatTrans η) p o e := by
  let A := S ⋙ classifyingSegalSpace
  let v := A.map (SegalGamma.unitHom (1 : ℕ))
  have hg := hp.app η
  have hu := closedCells.unitCell_app η (loopIndex 1 (zeroIndex 0)) p
  have hends := HaveSameFaces.ends_app_eq_tensorHom (k := 0) (K := zeroIndex 0) v hg
  have hs := (congrArg Prod.fst hends).trans
    (((congrArg (fun c => ((zeroSliceHom v).app (op ⦋0⦌)).app (op ⦋0⦌)
      (edgeSource (A.obj (0 : ℕ)).zeroSlice c)) hu).trans
      (congrArg (((zeroSliceHom v).app (op ⦋0⦌)).app (op ⦋0⦌)) hs₀)).trans
      (zeroSliceHom_objZero v o))
  have ht := (congrArg Prod.snd hends).trans
    (((congrArg (fun c => ((zeroSliceHom v).app (op ⦋0⦌)).app (op ⦋0⦌)
      (edgeTarget (A.obj (0 : ℕ)).zeroSlice c)) hu).trans
      (congrArg (((zeroSliceHom v).app (op ⦋0⦌)).app (op ⦋0⦌)) ht₀)).trans
      (zeroSliceHom_objZero v o))
  refine ⟨_, hs, ht, isLoopValue_ofNatTrans η p hp o hs ht (SSet.Edge.id _)
    ((SSet.Edge.id _).ofEq hs₀.symm rfl) ((SSet.Edge.id _).ofEq ht₀.symm rfl) ?_ ?_, he⟩
  · exact (σ_naturality_apply _ 0 _).trans ((congrArg (((A.obj (1 : ℕ)).zeroSlice _⦋0⦌).σ 0)
      (hs.trans (zeroSliceHom_objZero v o).symm)).trans (σ_naturality_apply _ 0 _).symm)
  · exact (σ_naturality_apply _ 0 _).trans ((congrArg (((A.obj (1 : ℕ)).zeroSlice _⦋0⦌).σ 0)
      (ht.trans (zeroSliceHom_objZero v o).symm)).trans (σ_naturality_apply _ 0 _).symm)

/-- The simplex of a path in the space of objects, as an edge between the simplices of its
ends. -/
noncomputable def pathEdge {x y : ((classifyingSegalSpace.obj T).zeroSlice _⦋0⦌) _⦋0⦌}
    (ε : SSet.Edge x y) :
    SSet.Edge ((SSet.evalAt T (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app _ x.1)
      ((SSet.evalAt T (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app _ y.1) :=
  (SSet.Edge.mk ε.edge.1 (congrArg Subtype.val ε.src_eq) (congrArg Subtype.val ε.tgt_eq)).map _

/-- The edge of a path in the space of objects is invertible. -/
theorem isInvertibleEdge_pathEdge [Quasicategory T]
    {x y : ((classifyingSegalSpace.obj T).zeroSlice _⦋0⦌) _⦋0⦌} (ε : SSet.Edge x y) :
    T.IsInvertibleEdge (pathEdge ε).edge :=
  isInvertibleEdge_evalAt ε.edge

/-- The ends of an arrow, as objects, are the ends of its simplex. -/
theorem evalAt_edgeSource (g : ((classifyingSegalSpace.obj T).zeroSlice _⦋1⦌) _⦋0⦌) :
    (SSet.evalAt T (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app _
        (edgeSource (classifyingSegalSpace.obj T).zeroSlice g).1 =
      T.δ 1 (SSet.yonedaEquiv ((homVertexEquiv _ T).symm g.1)) := by
  refine (evalAt_app_vertex _).trans ?_
  refine (yonedaEquiv_homVertexEquiv_symm_pre (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) g.1).trans ?_
  refine congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => T.map θ.op _) ?_
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => by fin_cases l; rfl))

/-- The ends of an arrow, as objects, are the ends of its simplex. -/
theorem evalAt_edgeTarget (g : ((classifyingSegalSpace.obj T).zeroSlice _⦋1⦌) _⦋0⦌) :
    (SSet.evalAt T (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app _
        (edgeTarget (classifyingSegalSpace.obj T).zeroSlice g).1 =
      T.δ 0 (SSet.yonedaEquiv ((homVertexEquiv _ T).symm g.1)) := by
  refine (evalAt_app_vertex _).trans ?_
  refine (yonedaEquiv_homVertexEquiv_symm_pre (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) g.1).trans ?_
  refine congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => T.map θ.op _) ?_
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => by fin_cases l; rfl))

/-- The arrow of a vertex of the space of arrows, between its ends. -/
noncomputable def arrowEdge (g : ((classifyingSegalSpace.obj T).zeroSlice _⦋1⦌) _⦋0⦌) :
    SSet.Edge
      ((SSet.evalAt T (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app _
        (edgeSource (classifyingSegalSpace.obj T).zeroSlice g).1)
      ((SSet.evalAt T (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app _
        (edgeTarget (classifyingSegalSpace.obj T).zeroSlice g).1) :=
  SSet.Edge.mk (SSet.yonedaEquiv ((homVertexEquiv _ T).symm g.1))
    (evalAt_edgeSource g).symm (evalAt_edgeTarget g).symm

/-- Paths from the ends of an arrow extend to a path of arrows. -/
theorem exists_path_of_ends [Quasicategory T]
    (g : ((classifyingSegalSpace.obj T).zeroSlice _⦋1⦌) _⦋0⦌)
    {b b' : ((classifyingSegalSpace.obj T).zeroSlice _⦋0⦌) _⦋0⦌}
    (εs : SSet.Edge (edgeSource (classifyingSegalSpace.obj T).zeroSlice g) b)
    (εt : SSet.Edge (edgeTarget (classifyingSegalSpace.obj T).zeroSlice g) b') :
    ∃ (g' : ((classifyingSegalSpace.obj T).zeroSlice _⦋1⦌) _⦋0⦌) (σ : SSet.Edge g g')
      (bot : SSet.Edge ((SSet.evalAt T (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app _ b.1)
        ((SSet.evalAt T (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app _ b'.1)),
      edgeSource (classifyingSegalSpace.obj T).zeroSlice g' = b ∧
      edgeTarget (classifyingSegalSpace.obj T).zeroSlice g' = b' ∧
      ((classifyingSegalSpace.obj T).zeroSlice.map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋1⦌) σ.edge = εs.edge ∧
      ((classifyingSegalSpace.obj T).zeroSlice.map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋1⦌) σ.edge = εt.edge ∧
      bot.edge = SSet.yonedaEquiv ((homVertexEquiv _ T).symm g'.1) ∧
      homMk (arrowEdge g).toTruncated ≫ homMk (pathEdge εt).toTruncated =
        homMk (pathEdge εs).toTruncated ≫ homMk bot.toTruncated := by
  let top := arrowEdge g
  have := (SSet.isInvertibleEdge_iff_isIso_homMk (pathEdge εs)).1 (isInvertibleEdge_pathEdge εs)
  obtain ⟨bot, hbot⟩ := TwoCells.exists_homMk_eq (inv (homMk (pathEdge εs).toTruncated) ≫
    homMk top.toTruncated ≫ homMk (pathEdge εt).toTruncated)
  obtain ⟨z, htop, hright, hleft, hbot'⟩ := exists_square_of_homMk_eq top (pathEdge εt)
    (pathEdge εs) bot (by rw [hbot, IsIso.hom_inv_id_assoc])
  let σ : ((classifyingSegalSpace.obj T).zeroSlice _⦋1⦌) _⦋1⦌ :=
    ⟨SSet.yonedaEquiv (MonoidalClosed.curry z), curry_mem_core z
      (hleft ▸ isInvertibleEdge_pathEdge εs) (hright ▸ isInvertibleEdge_pathEdge εt)⟩
  have hσ₀ : ((classifyingSegalSpace.obj T).zeroSlice.map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋1⦌) σ = εs.edge :=
    Subtype.ext (evalAt_app_injective ((evalAt_pre_curry z 0).trans hleft))
  have hσ₁ : ((classifyingSegalSpace.obj T).zeroSlice.map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋1⦌) σ = εt.edge :=
    Subtype.ext (evalAt_app_injective ((evalAt_pre_curry z 1).trans hright))
  have hg : ((classifyingSegalSpace.obj T).zeroSlice _⦋1⦌).δ 1 σ = g :=
    Subtype.ext (ihom_vertex_ext ((yonedaEquiv_δ_curry z).1.trans htop))
  refine ⟨((classifyingSegalSpace.obj T).zeroSlice _⦋1⦌).δ 0 σ, SSet.Edge.mk σ hg rfl, bot,
    ?_, ?_, hσ₀, hσ₁, hbot'.symm.trans (yonedaEquiv_δ_curry z).2.symm,
    by rw [hbot, IsIso.hom_inv_id_assoc]⟩
  · exact (δ_naturality_apply ((classifyingSegalSpace.obj T).zeroSlice.map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) 0 σ).trans
        ((congrArg (((classifyingSegalSpace.obj T).zeroSlice _⦋0⦌).δ 0) hσ₀).trans εs.tgt_eq)
  · exact (δ_naturality_apply ((classifyingSegalSpace.obj T).zeroSlice.map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) 0 σ).trans
        ((congrArg (((classifyingSegalSpace.obj T).zeroSlice _⦋0⦌).δ 0) hσ₁).trans εt.tgt_eq)

/-- The edge of the image of a path in the space of objects is the image of its edge. -/
theorem pathEdge_map_edge {T' : SSet.{u}} (f : T ⟶ T')
    (ε : ((classifyingSegalSpace.obj T).zeroSlice _⦋0⦌) _⦋1⦌) :
    (SSet.evalAt T' (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌)
        (((zeroSliceHom (classifyingSegalSpace.map f)).app (op ⦋0⦌)).app (op ⦋1⦌) ε).1 =
      f.app _ ((SSet.evalAt T (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌) ε.1) :=
  rfl

/-- The value of a natural transformation at a closed morphism exists at any object of the unit
part joined by paths to its ends, and is its arrow conjugated by the equivalences of the
paths. -/
theorem exists_isEdgeValue_ofNatTrans [∀ m, Quasicategory (S.obj m)] [Quasicategory X]
    (ψ : S.obj (1 : ℕ) ⟶ X) (η : F ⟶ S ⋙ classifyingSegalSpace)
    (p : ((F.obj (1 : ℕ)).obj (op (loopIndex 1 (zeroIndex 0)))) _⦋0⦌)
    (hp : closedCells.HasUnitFaces 1 F (zeroIndex 0) p)
    (o : ((S ⋙ classifyingSegalSpace).obj (0 : ℕ)).Obj)
    (γs : SSet.Edge (edgeSource ((S ⋙ classifyingSegalSpace).obj (0 : ℕ)).zeroSlice
      (((η.app (0 : ℕ)).app (op (loopIndex 1 (zeroIndex 0)))).app (op ⦋0⦌)
        (closedCells.unitCell F (loopIndex 1 (zeroIndex 0)) p)))
      (((S ⋙ classifyingSegalSpace).obj (0 : ℕ)).objZero o))
    (γt : SSet.Edge (edgeTarget ((S ⋙ classifyingSegalSpace).obj (0 : ℕ)).zeroSlice
      (((η.app (0 : ℕ)).app (op (loopIndex 1 (zeroIndex 0)))).app (op ⦋0⦌)
        (closedCells.unitCell F (loopIndex 1 (zeroIndex 0)) p)))
      (((S ⋙ classifyingSegalSpace).obj (0 : ℕ)).objZero o)) :
    ∃ (m : X _⦋0⦌) (e : SSet.Edge m m) (x y : X _⦋0⦌) (a : SSet.Edge x y) (l : SSet.Edge x m)
      (r : SSet.Edge y m),
      IsEdgeValue (classifyingSegalSpace.map ψ) (symmMonoidalFun.ofNatTrans η) p o e ∧
      a.edge = ψ.app _ (SSet.yonedaEquiv ((homVertexEquiv _ _).symm
        (((η.app (1 : ℕ)).app (op (loopIndex 1 (zeroIndex 0)))).app (op ⦋0⦌) p).1)) ∧
      l.edge = (S.map (SegalGamma.unitHom (1 : ℕ)) ≫ ψ).app _ (pathEdge γs).edge ∧
      r.edge = (S.map (SegalGamma.unitHom (1 : ℕ)) ≫ ψ).app _ (pathEdge γt).edge ∧
      homMk a.toTruncated ≫ homMk r.toTruncated = homMk l.toTruncated ≫ homMk e.toTruncated := by
  let A := S ⋙ classifyingSegalSpace
  let v := A.map (SegalGamma.unitHom (1 : ℕ))
  have hg := hp.app η
  have hu := closedCells.unitCell_app η (loopIndex 1 (zeroIndex 0)) p
  have hends := HaveSameFaces.ends_app_eq_tensorHom (k := 0) (K := zeroIndex 0) v hg
  let εs := (γs.map ((zeroSliceHom v).app (op ⦋0⦌))).ofEq
    ((congrArg (fun c => ((zeroSliceHom v).app (op ⦋0⦌)).app (op ⦋0⦌)
      (edgeSource (A.obj (0 : ℕ)).zeroSlice c)) hu).symm.trans (congrArg Prod.fst hends).symm)
    (zeroSliceHom_objZero v o)
  let εt := (γt.map ((zeroSliceHom v).app (op ⦋0⦌))).ofEq
    ((congrArg (fun c => ((zeroSliceHom v).app (op ⦋0⦌)).app (op ⦋0⦌)
      (edgeTarget (A.obj (0 : ℕ)).zeroSlice c)) hu).symm.trans (congrArg Prod.snd hends).symm)
    (zeroSliceHom_objZero v o)
  obtain ⟨g', σ, bot, hs, ht, hσs, hσt, hbot, hsquare⟩ := exists_path_of_ends
    (T := S.obj (1 : ℕ))
    (((η.app (1 : ℕ)).app (op (loopIndex 1 (zeroIndex 0)))).app (op ⦋0⦌) p) εs εt
  refine ⟨_, bot.map ψ, _, _, (arrowEdge _).map ψ, (pathEdge εs).map ψ, (pathEdge εt).map ψ,
    ⟨g', hs, ht, isLoopValue_ofNatTrans η p hp o hs ht σ γs γt hσs hσt, ?_⟩, rfl, ?_, ?_, ?_⟩
  · rw [SSet.Edge.map_edge, hbot]
    exact (yonedaEquiv_homVertexEquiv_symm_map ψ g'.1).symm
  · exact congrArg (ψ.app _) (pathEdge_map_edge (S.map (SegalGamma.unitHom (1 : ℕ))) γs.edge)
  · exact congrArg (ψ.app _) (pathEdge_map_edge (S.map (SegalGamma.unitHom (1 : ℕ))) γt.edge)
  · exact (Functor.map_comp _ _ _).symm.trans ((congrArg
      (SSet.Truncated.mapHomotopyCategory ((truncation 2).map ψ)).map hsquare).trans
        (Functor.map_comp _ _ _))

end classifyingSegalSpace

end InfinityCat
