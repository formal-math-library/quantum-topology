import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Flags.Splitting
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.MoveNaturality
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.MatrixStack

/-!
# Strands of a web

The matrices of a strand of a web, or of several strands of one edge, give a map to a web without
vertices.

## Main definitions

* `WebsterWilliamson.Web.toCorner`: the map.
-/

open CategoryTheory Matrix

noncomputable section

namespace WebsterWilliamson.Web

variable {N n : ℕ} (W : Web N) (x : W.Edge) {e : Fin n ↪ Fin N}

/-- A set of indices, in some order, is a union of strands of an edge. -/
def IsUnion (e : Fin n ↪ Fin N) : Prop :=
  ∀ i q, W.edge x (e i) = W.edge x q → q ∈ Set.range e

variable {x} (he : W.IsUnion x e) (V : Web n) [IsEmpty V.Vertex]
  (hV : ∀ y i j, W.edge x (e i) = W.edge x (e j) → V.edge y i = V.edge y j) (k : Type) [CommRing k]

/-- The map to a web without vertices that some strands of an edge define. -/
def toCorner : QuotientStack.Map (W.stack k) (V.stack k) where
  onGroup A _ _ := (V.group A).symm.toMonoidHom.comp ((MonoidHom.pi fun y ↦
    ((blockSubgroup.corner A e he).codRestrict (blockSubgroup (V.edge y) A) fun g i j h ↦
      g.2 _ _ fun h' ↦ h (hV y i j h')).comp (Pi.evalMonoidHom _ x)).comp (W.group A).toMonoidHom)
  onPoints {A} _ _ _ := (V.points A).symm isEmptyElim
  onGroup_mapGroup {_ B} _ _ _ _ _ _ := (V.group B).injective (funext fun _ ↦
    Subtype.ext (Units.ext rfl))
  onPoints_mapPoint {_ B} _ _ _ _ _ _ := (V.points B).injective (funext isEmptyElim)
  onPoints_smul {A} _ _ _ _ := (V.points A).injective (funext isEmptyElim)

theorem isSmooth_toCorner : (W.toCorner he V hV k).IsSmooth := by
  refine QuotientStack.Map.IsSmooth.of_exists_lift (fun A _ _ I hI x y hxy ↦ ?_)
    fun A _ _ I ↦ V.surjective_mapGroup
  choose z hz using fun a ↦ blockSubgroup.surjective_map (W.vertex a) hI (W.points _ x a)
  exact ⟨(W.points A).symm z, (W.points _).injective (funext hz),
    (V.points A).injective (funext isEmptyElim)⟩

variable {W V k}

theorem toCorner_comp_map {W' : Web N} (f : W'.Hom W) (he' : W'.IsUnion (f.edge x) e)
    (hV' : ∀ y i j, W'.edge (f.edge x) (e i) = W'.edge (f.edge x) (e j) → V.edge y i = V.edge y j) :
    (W.toCorner he V hV k).comp (f.map k) = W'.toCorner he' V hV' k :=
  QuotientStack.Map.ext (fun A _ _ _ ↦ (V.group A).injective (funext fun _ ↦
    Subtype.ext (Units.ext rfl))) fun A _ _ _ ↦ (V.points A).injective (funext isEmptyElim)

theorem map_comp_toCorner {V' : Web n} [IsEmpty V'.Vertex] (g : V'.Hom V)
    (hV' : ∀ y i j, W.edge x (e i) = W.edge x (e j) → V'.edge y i = V'.edge y j) :
    (g.map k).comp (W.toCorner he V' hV' k) = W.toCorner he V hV k :=
  QuotientStack.Map.ext (fun A _ _ _ ↦ (V.group A).injective (funext fun _ ↦
    Subtype.ext (Units.ext rfl))) fun A _ _ _ ↦ (V.points A).injective (funext isEmptyElim)

end WebsterWilliamson.Web
