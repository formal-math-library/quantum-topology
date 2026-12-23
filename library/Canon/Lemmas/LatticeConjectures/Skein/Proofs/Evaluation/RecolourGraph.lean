/-
Invariants pulled back along a change of colours.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Recolour
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Invariant

/-!
# Recoloured ribbon graphs

A recolouring functor carries ribbon graphs to ribbon graphs with the same points, loose moves to
loose moves and skein relations to skein relations. So it pulls invariants back to invariants.

## Main definitions

* `LatticeConjectures.Skein.mapGraph`: the recoloured graph.

## Main results

* `LatticeConjectures.Skein.IsRegionInvariant.comp_mapGraph`: invariants pulled back are
  invariants.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Exists
open RibbonSkein
open scoped ContDiff Manifold

universe v u v' u'

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V] {F : C ⥤ V}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}

/-- A ribbon graph with the colours carried along. -/
def mapGraph (hF : IsStrictOnObjects F) (T : InManifold C o) : InManifold V o :=
  (exists_mapGraph hF T).choose

/-- The figure of the recoloured graph is the recoloured figure. -/
theorem figure_mapGraph (hF : IsStrictOnObjects F) (T : InManifold C o) :
    (mapGraph hF T).figure = mapFigure F T.figure :=
  (exists_mapGraph hF T).choose_spec.1

/-- The recoloured graph has the same points. -/
theorem support_mapGraph (hF : IsStrictOnObjects F) (T : InManifold C o) :
    (mapGraph hF T).support = T.support :=
  (exists_mapGraph hF T).choose_spec.2

/-- A recoloured loose move is a loose move. -/
theorem IsLooseMove.mapGraph (hF : IsStrictOnObjects F) {U : Set M} {T T' : InManifold C o}
    (h : IsLooseMove U T T') :
    IsLooseMove U (Skein.mapGraph hF T) (Skein.mapGraph hF T') := by
  obtain ⟨ψ, N, G, hψ, hG, h0, h1⟩ := h
  refine ⟨ψ, N, mapFamily hF G, hψ, fun t ht => ?_, ?_, ?_⟩
  · rw [shapeAt_mapFamily, shapePoints_mapShape]
    exact hG t ht
  · rw [figure_mapGraph, h0, mapFigure_image, shapeAt_mapFamily, shapeFigure_mapShape]
  · rw [figure_mapGraph, h1, mapFigure_image, shapeAt_mapFamily, shapeFigure_mapShape]

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V]
  [IsManifold I ∞ M] in
/-- Carrying colours along commutes with taking parts. -/
theorem part_mapFigure (T : ManifoldFigure C I M) (K : Set M) :
    ManifoldFigure.part (mapFigure F T) K = mapFigure F (T.part K) := by
  refine Prod.ext ?_ ?_ <;> ext w <;> constructor
  · rintro ⟨⟨z, hz, rfl⟩, hK⟩
    exact ⟨z, ⟨hz, hK⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hK⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, hK⟩
  · rintro ⟨⟨z, hz, rfl⟩, hK⟩
    exact ⟨z, ⟨hz, hK⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hK⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, hK⟩

variable [BraidedCategory C] [BraidedCategory V] {k : Type*} [CommRing k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V] [F.Braided] [F.Additive] [F.Linear k]
  {θ : 𝟭 C ≅ 𝟭 C} {θV : 𝟭 V ≅ 𝟭 V}

/-- A recoloured instance of the skein relation is an instance. -/
theorem isRelationInstance_mapGraph (hF : IsRecolouring F θ θV) (hθV : TensorCat.IsRibbon θV)
    {n : ℕ} {c : Fin n → k} {T : Fin n → InManifold C o} {β : ℝ × ℝ × ℝ → M}
    {A B : FreeMonoidalCategory (C × Bool)} {D : Fin n → RibbonDiagramB C A B}
    (h : IsRelationInstance θ o c T β D) :
    IsRelationInstance θV o c (fun i => mapGraph hF.toIsStrictOnObjects (T i)) β
      fun i => mapDiagram hF (D i) := by
  obtain ⟨-, hcube, hout, hin, hsum⟩ := h
  refine ⟨hθV, hcube, fun i j => ?_, fun i => ?_, ?_⟩
  · change ManifoldFigure.part (InManifold.figure (mapGraph hF.toIsStrictOnObjects (T i))) _ =
      ManifoldFigure.part (InManifold.figure (mapGraph hF.toIsStrictOnObjects (T j))) _
    rw [figure_mapGraph, figure_mapGraph, part_mapFigure, part_mapFigure]
    exact congrArg (mapFigure F) (hout i j)
  · change ManifoldFigure.part (InManifold.figure (mapGraph hF.toIsStrictOnObjects (T i))) _ = _
    rw [figure_mapGraph, part_mapFigure, figure_mapDiagram, ← mapFigure_image]
    exact congrArg (mapFigure F) (hin i)
  · have e : ∑ i, c i • RibbonDiagramB.eval θV (mapDiagram hF (D i)) =
        eqToHom (hF.obj_mapRow A).symm ≫ F.map (∑ i, c i • RibbonDiagramB.eval θ (D i)) ≫
          eqToHom (hF.obj_mapRow B) := by
      simp only [Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum, Functor.map_smul,
        Linear.smul_comp, Linear.comp_smul, eval_mapDiagram (θ := θ) hF]
    rw [e, hsum, Functor.map_zero, Limits.zero_comp, Limits.comp_zero]

/-- **An invariant pulled back along a recolouring is an invariant.** -/
theorem IsRegionInvariant.comp_mapGraph {X : Type*} [AddCommGroup X] [Module k X]
    {f : InManifold V o → X} {U : Set M} (hf : IsRegionInvariant k θV U f)
    (hF : IsRecolouring F θ θV) (hθV : TensorCat.IsRibbon θV) :
    IsRegionInvariant k θ U fun T => f (Skein.mapGraph hF.toIsStrictOnObjects T) :=
  ⟨fun _ _ h => hf.map_move _ _ (h.mapGraph _), fun n c _ β _ _ _ h hT hβ =>
    hf.map_relation n c _ β _ _ _ (isRelationInstance_mapGraph hF hθV h)
      (fun i => (support_mapGraph _ _).trans_subset (hT i)) hβ⟩

end LatticeConjectures.Skein
