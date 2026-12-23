import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.CellCalculus
import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.DiscreteBase
import Canon.Lemmas.HigherCat.AlgUpleNerve
import Canon.Lemmas.HigherCat.LoopDelooping

/-!
# Pinning the objects of a bisimplicial space

* `hoPullbackRows`: the homotopy fibre products of two maps of bisimplicial spaces, row by row.
* `pinned`: a bisimplicial space with marks of the vertices and paths to them.
* `pinnedι`: the map forgetting marks and paths.
* `pinnedMap`: the map of pinned spaces induced by a map of bisimplicial spaces.
* `map_congr`: Equal maps of cospans give equal maps of homotopy fibre products.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherCat

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

section Rows

variable {A B C A' B' C' : SimplicialObject (SimplicialObject SSet.{u})}

/-- The homotopy fibre products of two maps of bisimplicial spaces, row by row. -/
noncomputable def hoPullbackRows (f : A ⟶ C) (g : B ⟶ C) :
    SimplicialObject (SimplicialObject SSet.{u}) where
  obj a := hoPullbackFunctor (f.app a) (g.app a)
  map φ := hoPullbackFunctor.map (A.map φ) (B.map φ) (C.map φ) (f.naturality φ).symm
    (g.naturality φ).symm
  map_id a := by
    refine NatTrans.ext (funext fun b => Eq.trans ?_ (hoPullback.map_id _ _))
    simp only [CategoryTheory.Functor.map_id]
    rfl
  map_comp φ ψ := by
    rw [hoPullbackFunctor.map_comp]
    exact hoPullbackFunctor.map_congr _ _ (A.map_comp φ ψ) (B.map_comp φ ψ) (C.map_comp φ ψ)

/-- The first projection of the homotopy fibre products, row by row. -/
noncomputable def hoPullbackRows.fst (f : A ⟶ C) (g : B ⟶ C) : hoPullbackRows f g ⟶ A where
  app a := hoPullbackFunctor.fst (f.app a) (g.app a)
  naturality _ _ φ := hoPullbackFunctor.map_fst _ _ _ (f.naturality φ).symm (g.naturality φ).symm

/-- The map of homotopy fibre products, row by row, of a map of cospans. -/
noncomputable def hoPullbackRows.map {f : A ⟶ C} {g : B ⟶ C} {f' : A' ⟶ C'} {g' : B' ⟶ C'}
    (α : A ⟶ A') (β : B ⟶ B') (γ : C ⟶ C') (h₁ : f ≫ γ = α ≫ f') (h₂ : g ≫ γ = β ≫ g') :
    hoPullbackRows f g ⟶ hoPullbackRows f' g' where
  app a := hoPullbackFunctor.map (α.app a) (β.app a) (γ.app a) (congrArg (fun t => t.app a) h₁)
    (congrArg (fun t => t.app a) h₂)
  naturality a a' φ :=
    hoPullbackFunctor.map_comp_eq (f.naturality φ).symm (g.naturality φ).symm
      (congrArg (fun t => t.app a') h₁) (congrArg (fun t => t.app a') h₂)
      (congrArg (fun t => t.app a) h₁) (congrArg (fun t => t.app a) h₂)
      (f'.naturality φ).symm (g'.naturality φ).symm
      (α.naturality φ) (β.naturality φ) (γ.naturality φ)

end Rows

/-- The bisimplicial space of powers of a simplicial space by the vertices of the simplices. -/
abbrev vertexRows (Z : SimplicialObject SSet.{u}) : SimplicialObject (SimplicialObject SSet.{u}) :=
  vertexPower ⋙ (Functor.whiskeringLeft _ _ _).obj Z

/-- The maps of powers induced by a map of simplicial spaces. -/
abbrev vertexRowsMap {Z Z' : SimplicialObject SSet.{u}} (φ : Z ⟶ Z') :
    vertexRows Z ⟶ vertexRows Z' :=
  Functor.whiskerLeft vertexPower ((Functor.whiskeringLeft _ _ _).map φ)

/-- The map into a simplicial space from the constant space on its points of level `0`. -/
noncomputable def pointsMap (Z : SimplicialObject SSet.{u}) :
    discreteSpace ((Z _⦋0⦌) _⦋0⦌) ⟶ Z where
  app b := discreteVertexMap id ≫ Z.map (SimplexCategory.const b.unop ⦋0⦌ 0).op
  naturality b b' ψ := by
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    rw [← Z.map_comp]
    exact congrArg (fun t => discreteVertexMap id ≫ Z.map t)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- The map of constant spaces on the points of level `0` induced by a map of simplicial
spaces. -/
abbrev pointsSpaceMap {Z Z' : SimplicialObject SSet.{u}} (φ : Z ⟶ Z') :
    discreteSpace ((Z _⦋0⦌) _⦋0⦌) ⟶ discreteSpace ((Z' _⦋0⦌) _⦋0⦌) :=
  (Functor.const _).map (discrete.map ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)))

/-- The maps from the points of level `0` are natural. -/
theorem pointsMap_naturality {Z Z' : SimplicialObject SSet.{u}} (φ : Z ⟶ Z') :
    pointsMap Z ≫ φ = pointsSpaceMap φ ≫ pointsMap Z' := by
  refine NatTrans.ext (funext fun b => ?_)
  change (discreteVertexMap id ≫ Z.map _) ≫ φ.app b =
    discrete.map _ ≫ discreteVertexMap id ≫ Z'.map _
  rw [Category.assoc, φ.naturality, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) (NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun s => ?_))
  exact ConcreteCategory.congr_hom
    ((φ.app (op ⦋0⦌)).naturality (SimplexCategory.const Δ.unop ⦋0⦌ 0).op) s

variable {Y Y' Y'' : SimplicialObject (SimplicialObject SSet.{u})}

/-- The vertices of the points of the levels of a bisimplicial space. -/
noncomputable def vertexLeg (Y : SimplicialObject (SimplicialObject SSet.{u})) :
    Y ⟶ vertexRows (Y _⦋0⦌) where
  app a :=
    { app := fun b => vertexPower.lift a fun v =>
        (Y.map (SimplexCategory.const ⦋0⦌ a.unop v).op).app b
      naturality := fun b b' ψ => vertexPower.hom_ext fun v =>
        (Y.map (SimplexCategory.const ⦋0⦌ a.unop v).op).naturality ψ }
  naturality a a' φ := by
    refine NatTrans.ext (funext fun b => vertexPower.hom_ext fun v => ?_)
    change (Y.map φ).app b ≫ (Y.map (SimplexCategory.const ⦋0⦌ a'.unop v).op).app b =
      (Y.map (SimplexCategory.const ⦋0⦌ a.unop (φ.unop.toOrderHom v)).op).app b
    rw [← NatTrans.comp_app, ← Y.map_comp, ← Quiver.Hom.op_unop φ, ← op_comp,
      SimplexCategory.const_comp]
    rfl

/-- The marks of vertices. -/
noncomputable abbrev markLeg (Y : SimplicialObject (SimplicialObject SSet.{u})) :
    vertexRows (discreteSpace (levelPoint Y 0)) ⟶ vertexRows (Y _⦋0⦌) :=
  vertexRowsMap (pointsMap (Y _⦋0⦌))

/-- A bisimplicial space with marks of the vertices and paths to them. -/
noncomputable def pinned (Y : SimplicialObject (SimplicialObject SSet.{u})) :
    SimplicialObject (SimplicialObject SSet.{u}) :=
  hoPullbackRows (vertexLeg Y) (markLeg Y)

/-- The map forgetting marks and paths. -/
noncomputable def pinnedι (Y : SimplicialObject (SimplicialObject SSet.{u})) : pinned Y ⟶ Y :=
  hoPullbackRows.fst _ _

/-- The vertices are natural in the bisimplicial space. -/
theorem vertexLeg_naturality (φ : Y ⟶ Y') :
    vertexLeg Y ≫ vertexRowsMap (φ.app (op ⦋0⦌)) = φ ≫ vertexLeg Y' :=
  NatTrans.ext (funext fun a => NatTrans.ext (funext fun b => vertexPower.hom_ext fun v =>
    congrArg (fun t => t.app b) (φ.naturality (SimplexCategory.const ⦋0⦌ a.unop v).op)))

/-- The marks are natural in the bisimplicial space. -/
theorem markLeg_naturality (φ : Y ⟶ Y') :
    markLeg Y ≫ vertexRowsMap (φ.app (op ⦋0⦌)) =
      vertexRowsMap (pointsSpaceMap (φ.app (op ⦋0⦌))) ≫ markLeg Y' :=
  NatTrans.ext (funext fun a => NatTrans.ext (funext fun b =>
    ((vertexPower.obj a).map_comp _ _).symm.trans ((congrArg (vertexPower.obj a).map
      (congrArg (fun t => t.app b) (pointsMap_naturality (φ.app (op ⦋0⦌))))).trans
        ((vertexPower.obj a).map_comp _ _))))

/-- The map of pinned spaces induced by a map of bisimplicial spaces. -/
noncomputable def pinnedMap (φ : Y ⟶ Y') : pinned Y ⟶ pinned Y' :=
  hoPullbackRows.map φ (vertexRowsMap (pointsSpaceMap (φ.app (op ⦋0⦌))))
    (vertexRowsMap (φ.app (op ⦋0⦌))) (vertexLeg_naturality φ) (markLeg_naturality φ)

variable (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

include hrows in
/-- The rows of the pinned space are Segal spaces. -/
theorem isSegalSpace_pinned_row (a : SimplexCategoryᵒᵖ) : IsSegalSpace ((pinned Y).obj a) :=
  isSegalSpace_hoPullbackFunctor _ _ (hrows a)
    (isSegalSpace_comp_vertexPower_obj (hrows _) a)
    (isSegalSpace_comp_vertexPower_obj (isSegalSpace_discreteSpace _) a)

include hrows hcols in
/-- The columns of the pinned space are Segal spaces. -/
theorem isSegalSpace_pinned_column (b : SimplexCategoryᵒᵖ) :
    IsSegalSpace (pinned Y ⋙ (evaluation _ _).obj b) := by
  have : SSet.KanComplex ((Y _⦋0⦌).obj b) := (hrows (op ⦋0⦌)).kanComplex_obj b
  have : SSet.KanComplex (discrete.obj (levelPoint Y 0)) := discrete_kanComplex _
  exact isSegalSpace_hoPullbackFunctor (Functor.whiskerRight (vertexLeg Y) ((evaluation _ _).obj b))
    (Functor.whiskerRight (markLeg Y) ((evaluation _ _).obj b)) (hcols b)
    (isSegalSpace_vertexPower_flip_obj ((Y _⦋0⦌).obj b))
    (isSegalSpace_vertexPower_flip_obj (discrete.obj (levelPoint Y 0)))

/-- The marks of the points of the row of objects, as a map to a constant discrete space. -/
noncomputable def pinnedMark (Y : SimplicialObject (SimplicialObject SSet.{u})) :
    (pinned Y) _⦋0⦌ ⟶ discreteSpace (levelPoint Y 0) where
  app _ := hoPullback.snd _ _ ≫ vertexPower.π (op ⦋0⦌) _ (0 : Fin 1)
  naturality _ _ ψ := (congrArg (· ≫ vertexPower.π (op ⦋0⦌) _ (0 : Fin 1))
    (hoPullback.map_snd _ _ _ (((vertexLeg Y).app (op ⦋0⦌)).naturality ψ).symm
      (((markLeg Y).app (op ⦋0⦌)).naturality ψ).symm)).trans rfl

include hrows in
/-- The row of objects of the pinned space is levelwise equivalent to the discrete space of
marks. -/
theorem isWeakEquivalence_pinnedMark (b : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((pinnedMark Y).app b) := by
  have : SSet.KanComplex ((Y _⦋0⦌).obj b) := (hrows (op ⦋0⦌)).kanComplex_obj b
  have : SSet.KanComplex (discrete.obj (levelPoint Y 0)) := discrete_kanComplex _
  have := kanComplex_vertexPower (op ⦋0⦌) ((Y _⦋0⦌).obj b)
  have := kanComplex_vertexPower (op ⦋0⦌) (discrete.obj (levelPoint Y 0))
  have : IsIso (((vertexLeg Y).app (op ⦋0⦌)).app b) := by
    refine ⟨vertexPower.π (op ⦋0⦌) _ (0 : Fin 1), ?_, vertexPower.hom_ext fun v => ?_⟩
    · change (Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app b = 𝟙 _
      rw [SimplexCategory.const_eq_id, op_id, Y.map_id]
      rfl
    · obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) _ _
      change vertexPower.π _ _ _ ≫ (Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app b = _
      rw [SimplexCategory.const_eq_id, op_id, Y.map_id]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  refine (isWeakEquivalence_hoPullback_snd_of_isIso _ _).comp ?_
  have : IsIso (vertexPower.π (op ⦋0⦌) ((discreteSpace (levelPoint Y 0)).obj b) (0 : Fin 1)) :=
    ⟨vertexPower.lift _ fun _ => 𝟙 _, vertexPower.hom_ext fun v => by
      obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl, rfl⟩
  exact isWeakEquivalence_of_isIso _

/-- In a Segal space in both directions whose row of objects is levelwise discrete, classes of
arrows of a level are pairs of classes of arrows of two consecutive levels. -/
theorem bijective_mapπ₀_of_discrete {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
    (σ : W _⦋0⦌ ⟶ discreteSpace S) (hσ : ∀ b, IsWeakEquivalence (σ.app b))
    (hr : ∀ a, IsSegalSpace (W.obj a)) (hc : ∀ b, IsSegalSpace (W ⋙ (evaluation _ _).obj b))
    (m n : ℕ) (s t : levelPoint W (m + n)) :
    Function.Bijective fun c =>
      (SSet.mapπ₀ (mapSpace.map (W.map
        (SimplexCategory.subinterval (n := m + n) 0 m (by omega)).op) s t) c,
      SSet.mapπ₀ (mapSpace.map (W.map
        (SimplexCategory.subinterval (n := m + n) m n le_rfl).op) s t) c) :=
  bijective_mapπ₀_pair σ (hr _) (hr _) (hr _) (hr _) hσ (fun b => (hc b).2 m n) s t

end HigherCat.Bridge

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherCat

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

variable {Z Z' : SimplicialObject SSet.{u}} {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}

section Rows

variable {A B C A' B' C' A'' B'' C'' : SimplicialObject (SimplicialObject SSet.{u})}
  {f : A ⟶ C} {g : B ⟶ C} {f' : A' ⟶ C'} {g' : B' ⟶ C'} {f'' : A'' ⟶ C''} {g'' : B'' ⟶ C''}
  {α α₂ : A ⟶ A'} {β β₂ : B ⟶ B'} {γ γ₂ : C ⟶ C'}

/-- Maps of homotopy fibre products compose row by row. -/
theorem hoPullbackRows.map_map (h₁ : f ≫ γ = α ≫ f') (h₂ : g ≫ γ = β ≫ g') {α' : A' ⟶ A''}
    {β' : B' ⟶ B''} {γ' : C' ⟶ C''} (k₁ : f' ≫ γ' = α' ≫ f'') (k₂ : g' ≫ γ' = β' ≫ g'') :
    hoPullbackRows.map α β γ h₁ h₂ ≫ hoPullbackRows.map α' β' γ' k₁ k₂ =
      hoPullbackRows.map (f := f) (g := g) (f' := f'') (g' := g'') (α ≫ α') (β ≫ β') (γ ≫ γ')
        (by rw [← Category.assoc, h₁, Category.assoc, k₁, Category.assoc])
        (by rw [← Category.assoc, h₂, Category.assoc, k₂, Category.assoc]) :=
  NatTrans.ext (funext fun a => NatTrans.ext (funext fun b =>
    hoPullback.map_comp _ _ _ (congrArg (fun t => (t.app a).app b) h₁)
      (congrArg (fun t => (t.app a).app b) h₂) _ _ _ (congrArg (fun t => (t.app a).app b) k₁)
      (congrArg (fun t => (t.app a).app b) k₂)))

/-- Equal maps of cospans give equal maps of homotopy fibre products. -/
theorem hoPullbackRows.map_congr (h₁ : f ≫ γ = α ≫ f') (h₂ : g ≫ γ = β ≫ g')
    (k₁ : f ≫ γ₂ = α₂ ≫ f') (k₂ : g ≫ γ₂ = β₂ ≫ g') (eα : α = α₂) (eβ : β = β₂) (eγ : γ = γ₂) :
    hoPullbackRows.map α β γ h₁ h₂ = hoPullbackRows.map α₂ β₂ γ₂ k₁ k₂ := by
  subst eα eβ eγ
  rfl

end Rows

theorem pinnedMap_comp {Y'' : SimplicialObject (SimplicialObject SSet.{u})} (φ : Y ⟶ Y')
    (ψ : Y' ⟶ Y'') : pinnedMap φ ≫ pinnedMap ψ = pinnedMap (φ ≫ ψ) :=
  (hoPullbackRows.map_map _ _ _ _).trans (hoPullbackRows.map_congr _ _ _ _ rfl rfl rfl)

end HigherCat.Bridge

end FurtherTheory.FusionLoops
