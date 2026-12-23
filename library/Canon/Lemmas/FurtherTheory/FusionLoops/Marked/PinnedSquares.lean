import Canon.Lemmas.CobordismLow.DimensionTwo.InvertibleMorphism
import Canon.Lemmas.FurtherTheory.FusionLoops.Marked.Bicategory
import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.CellMap
import Canon.Lemmas.FusionFieldTheory.FixedPoints.EdgeTransport

/-!
# The cells of pinned squares

* `fibration_pinnedι_app`: Forgetting pins is a Kan fibration.
* `exists_inverse_of_π₀_mk_eq_σ`: an edge over one in the component of a degenerate one has an
  inverse.
* `isInvertible_of_π₀_eq_degenerate`: a pinned edge over one in the component of an idle one is
  invertible.
* `ext'`: Marked arrows are their edges.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

open _root_.HigherCat HigherCat HigherCat.Bridge HomotopicalAlgebra SSet.modelCategoryQuillen

namespace CobordismLow.DimensionTwo.DualPart

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

variable (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

include hrows in
/-- Forgetting pins is a Kan fibration. -/
theorem fibration_pinnedι_app (a b : SimplexCategoryᵒᵖ) :
    Fibration (((pinnedι Y).app a).app b) := by
  have := (hrows (op ⦋0⦌)).kanComplex_obj b
  have := kanComplex_vertexPower a ((Y _⦋0⦌).obj b)
  exact @fibration_hoPullback_fst _ _ _ (((vertexLeg Y).app a).app b) (((markLeg Y).app a).app b)
    (@kanComplex_vertexPower _ _ (discrete_kanComplex (levelPoint Y 0))) this

end CobordismLow.DimensionTwo.DualPart

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherCat
open _root_.CobordismLow

universe u

open CategoryTheory Simplicial Opposite _root_.HigherCat HigherCat HigherCat.Bridge
  SSet.modelCategoryQuillen

namespace CobordismLow.DimensionTwo.DualPart

section Marked

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ}

variable {a b c : MarkedBicat h}

/-- A triangle of edges with degenerate long side gives a one-sided inverse. -/
theorem nonempty_iso_id_of_triangle {f : MarkedArr h a b} {g : MarkedArr h b a}
    (T : levelPoint W 2) (x : levelPoint W 0) (hx : markOf σ x = a.mark)
    (hf : SSet.π₀.mk (edgeOf W T 0 1) = SSet.π₀.mk f.edge)
    (hg : SSet.π₀.mk (edgeOf W T 1 2) = SSet.π₀.mk g.edge)
    (hT : edgeOf W T 0 2 = levelMap (SimplexCategory.σ (0 : Fin 1)) x) :
    Nonempty ((compArr f g).point ≅ (idArr a).point) := by
  have hσ : levelMap (SimplexCategory.σ (0 : Fin 1)) x = edgeOf W x 0 0 :=
    (congrArg (levelMap _) (levelMap_const_self x).symm).trans (levelMap_σ_vertex x 0)
  obtain ⟨i⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := h.isPinned.segal 1)
    (p := ⟨edgeOf W T 0 1⟩) (q := f.point) hf
  obtain ⟨j⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := h.isPinned.segal 1)
    (p := ⟨edgeOf W T 1 2⟩) (q := g.point) hg
  let cf : h.isPinned.Cell (edgeOf W T 0 1) f.edge := i.hom
  let cg : h.isPinned.Cell (edgeOf W T 1 2) g.edge := j.hom
  have : IsIso cf := (inferInstance : IsIso i.hom)
  have : IsIso cg := (inferInstance : IsIso j.hom)
  have := isIso_bracket (hij := (by decide : (0 : Fin 3) ≤ 1))
    (hjk := (by decide : (1 : Fin 3) ≤ 2)) cf cg
  exact ⟨(asIso (bracket (i := 0) (j := 1) (k := 2) _ _ cf cg)).symm ≪≫
    eqToIso (congrArg HoPoint.mk (hT.trans hσ)) ≪≫
    asIso (unitCell x 0 ((congrArg (markOf σ) (levelMap_const_self x)).trans hx))⟩

end Marked

section Pinned

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- The edges of a triangle over a doubly degenerate one lie over the degenerate edge. -/
theorem mapPoint_edgeOf_of_degenerate {y : levelPoint Y 0} {T : levelPoint (pinned Y) 2}
    (hT : mapPoint (pinnedι Y) T = levelMap (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) y) (i j : Fin 3) :
    mapPoint (pinnedι Y) (edgeOf (pinned Y) T i j) =
      levelMap (SimplexCategory.σ (0 : Fin 1)) y :=
  (IsPinned.mapPoint_edgeOf (pinnedι Y) T i j).trans
    ((congrArg (fun w => edgeOf Y w i j) hT).trans
      (IsPinned.levelMap_levelMap (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _) y))

/-- An edge of such a triangle is the edge over the degenerate one between its vertices. -/
theorem edgeOf_eq_of_degenerate {y : levelPoint Y 0} {T : levelPoint (pinned Y) 2}
    (hT : mapPoint (pinnedι Y) T = levelMap (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) y) {i j : Fin 3}
    (hij : i ≤ j) {r : levelPoint (pinned Y) 1}
    (hr : mapPoint (pinnedι Y) r = levelMap (SimplexCategory.σ (0 : Fin 1)) y)
    (h : ∀ v : Fin 2, levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![i, j] v)) T =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) r) :
    edgeOf (pinned Y) T i j = r := by
  refine pinned_point_ext ((mapPoint_edgeOf_of_degenerate hT i j).trans hr.symm) fun v => ?_
  refine
    (IsPinned.levelMap_levelMap (ψ := SimplexCategory.const ⦋0⦌ ⦋2⦌ (![i, j] v)) ?_ T).trans (h v)
  ext q
  fin_cases q
  fin_cases v <;> simp [SimplexCategory.mkOfLe, sup_of_le_right hij]

/-- Both vertices of a degenerate edge are the point. -/
theorem levelMap_const_levelMap_σ {W : SimplicialObject (SimplicialObject SSet.{u})}
    (x : levelPoint W 0) (v : Fin 2) :
    levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (levelMap (SimplexCategory.σ (0 : Fin 1)) x) = x :=
  (IsPinned.levelMap_levelMap (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) x).trans
    (levelMap_const_self x)

variable (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

include hrows hcols in
/-- An edge over one in the component of a degenerate one has an inverse. -/
theorem exists_inverse_of_π₀_mk_eq_σ {a b : MarkedBicat (isMarked_pinned hrows hcols)}
    (f : MarkedArr (isMarked_pinned hrows hcols) a b) (y : levelPoint Y 0)
    (e : SSet.π₀.mk (mapPoint (pinnedι Y) f.edge) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) y)) :
    ∃ g : MarkedArr (isMarked_pinned hrows hcols) b a,
      Nonempty ((compArr f g).point ≅ (idArr a).point) ∧
        Nonempty ((compArr g f).point ≅ (idArr b).point) := by
  have := (hrows (op ⦋1⦌)).1 0
  have : HomotopicalAlgebra.Fibration (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌)) :=
    fibration_pinnedι_app hrows _ _
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ e
  obtain ⟨γ', hγ'₁, hγ'⟩ := FusionFieldTheory.exists_edge_lift
    (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌)) γ.edge f.edge γ.src_eq.symm
  let t : levelPoint (pinned Y) 1 := ((pinned Y _⦋1⦌) _⦋0⦌).δ 0 γ'
  have htf : SSet.π₀.mk t = SSet.π₀.mk f.edge :=
    (SSet.π₀.sound (SSet.Edge.mk γ' hγ'₁ rfl)).symm
  have ht : mapPoint (pinnedι Y) t = levelMap (SimplexCategory.σ (0 : Fin 1)) y :=
    (SSet.δ_naturality_apply _ 0 γ').trans (hγ' ▸ γ.tgt_eq)
  let x : Fin 2 → levelPoint (pinned Y) 0 := fun v =>
    levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) t
  have hxy : ∀ v, mapPoint (pinnedι Y) (x v) = y := fun v =>
    (levelMap_mapPoint (pinnedι Y) _ t).symm.trans ((congrArg (levelMap _) ht).trans
      ((IsPinned.levelMap_levelMap (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) y).trans
        (levelMap_const_self y)))
  have hmark : ∀ v, markOf (pinnedMark Y) (x v) = (![a.mark, b.mark] : Fin 2 → _) v := fun v => by
    refine (IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ htf)).trans ?_
    fin_cases v
    · exact (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => markOf (pinnedMark Y) (levelMap θ f.edge))
        (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2))).trans
          f.start_eq
    · exact (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => markOf (pinnedMark Y) (levelMap θ f.edge))
        (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2))).trans
          f.end_eq
  -- triangles over the doubly degenerate one
  let z₂ : levelPoint Y 2 := levelMap (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) y
  have key : ∀ u : Fin 3 → Fin 2, ∃ T : levelPoint (pinned Y) 2,
      mapPoint (pinnedι Y) T = z₂ ∧
        ∀ i, levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ i) T = x (u i) := fun u =>
    exists_pinned_point z₂ (fun i => x (u i)) fun i => (hxy (u i)).trans
      ((IsPinned.levelMap_levelMap (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) y).trans
        (levelMap_const_self y)).symm
  obtain ⟨T, hT, hTv⟩ := key ![0, 1, 0]
  obtain ⟨T', hT', hTv'⟩ := key ![1, 0, 1]
  have hσ : ∀ v, mapPoint (pinnedι Y) (levelMap (SimplexCategory.σ (0 : Fin 1)) (x v)) =
      levelMap (SimplexCategory.σ (0 : Fin 1)) y := fun v =>
    (levelMap_mapPoint (pinnedι Y) _ (x v)).symm.trans (congrArg (levelMap _) (hxy v))
  obtain ⟨hs, he⟩ := IsPinned.levelMap_edge_vertex T (by decide : (1 : Fin 3) ≤ 2)
  let g := edgeOf (pinned Y) T 1 2
  have hg : ∀ v, levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) g = x ((![1, 0] : Fin 2 → _) v) :=
    fun v => by
    fin_cases v
    · exact (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => levelMap θ g) (by decide :
        SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2))).trans (hs.trans (hTv 1))
    · exact (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => levelMap θ g) (by decide :
        SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2))).trans (he.trans (hTv 2))
  refine ⟨⟨g, (congrArg (markOf _) (hs.trans (hTv 1))).trans (hmark 1),
    (congrArg (markOf _) (he.trans (hTv 2))).trans (hmark 0)⟩, ?_, ?_⟩
  · refine nonempty_iso_id_of_triangle T (x 0) (hmark 0) ((congrArg SSet.π₀.mk
      (edgeOf_eq_of_degenerate hT (i := 0) (j := 1) (by decide) ht fun v => ?_)).trans htf) rfl
      (edgeOf_eq_of_degenerate hT (i := 0) (j := 2) (by decide) (hσ 0) fun v => ?_)
    · fin_cases v
      exacts [hTv 0, hTv 1]
    · refine Eq.trans ?_ (levelMap_const_levelMap_σ (x 0) v).symm
      fin_cases v
      exacts [hTv 0, hTv 2]
  · refine nonempty_iso_id_of_triangle T' (x 1) (hmark 1) (congrArg SSet.π₀.mk
      (edgeOf_eq_of_degenerate hT' (i := 0) (j := 1) (by decide) (r := g)
        (mapPoint_edgeOf_of_degenerate hT 1 2) fun v => ?_))
      ((congrArg SSet.π₀.mk (edgeOf_eq_of_degenerate hT' (i := 1) (j := 2) (by decide) ht
        fun v => ?_)).trans htf)
      (edgeOf_eq_of_degenerate hT' (i := 0) (j := 2) (by decide) (hσ 1) fun v => ?_)
    · refine Eq.trans ?_ (hg v).symm
      fin_cases v
      exacts [hTv' 0, hTv' 1]
    · fin_cases v
      exacts [hTv' 1, hTv' 2]
    · refine Eq.trans ?_ (levelMap_const_levelMap_σ (x 1) v).symm
      fin_cases v
      exacts [hTv' 0, hTv' 2]

end Pinned

end CobordismLow.DimensionTwo.DualPart

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.CobordismLow
open _root_.CobordismLow.DimensionTwo
open _root_.CobordismLow.DimensionTwo.DualPart

universe u

open CategoryTheory Simplicial Opposite _root_.HigherCat HigherCat HigherCat.Bridge
  SSet.modelCategoryQuillen

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}

variable {hrows : ∀ a, IsSegalSpace (Y.obj a)}
  {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}

section Arrows

variable (hrows hcols)

/-- **A pinned edge over one in the component of an idle one is invertible.** -/
theorem isInvertible_of_π₀_eq_degenerate {a b : MarkedBicat (isMarked_pinned hrows hcols)}
    (f : a ⟶ b) (x : levelPoint Y 0)
    (hf : SSet.π₀.mk (mapPoint (pinnedι Y) f.edge) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x)) : IsInvertible f :=
  let ⟨g, ⟨i⟩, ⟨j⟩⟩ := exists_inverse_of_π₀_mk_eq_σ hrows hcols f x hf
  ⟨g, ⟨(isoOfCell i).symm⟩, ⟨isoOfCell j⟩⟩

end Arrows

end CobordismLow.DimensionTwo.DualPart

end

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open CategoryTheory

universe u

open CategoryTheory Simplicial Opposite _root_.HigherCat HigherCat HigherCat.Bridge
  MonoidalCategory CartesianMonoidalCategory

open scoped Bicategory

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} (hC : IsSymmetricMonoidalComplete C)

/-- Marked arrows are their edges. -/
theorem MarkedArr.ext' {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
    {σ : W _⦋0⦌ ⟶ Bridge.discreteSpace S} {h : IsMarked σ} {a b : MarkedBicat h}
    {f f' : MarkedArr h a b} (e : f.edge = f'.edge) : f = f' := by
  cases f
  cases f'
  subst e
  rfl

end CobordismLow.DimensionTwo.DualPart

end

end FurtherTheory.FusionLoops
