import Canon.Lemmas.LanglandsSpectral.HK.Family.PartLevels

/-!
# Edges of a family on correspondences that are initial over their operation

An edge of a family on correspondences is initial over its chain of one operator when the families
of sections with the same start, parametrised by any simplicial set, are joined to it: sections on
the points over the parts times an interval that are the edge at the start and constant on the
parts at the first level extend from the end and from any part of the parameters.  This is strong
initiality of the edge among the sections with its start, stated without forming them.

## Main definitions

* `LanglandsSpectral.prismEdges`: the marked edges of the points over the parts times an interval.
* `LanglandsSpectral.IsInitialEdge`: the property.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (p : E ⟶ B ⊗ NFin.{w})

/-- The marked edges of the points over the parts of an edge times an interval: the edges of
constant level at a fixed time, and the interval at the parts of the first level. -/
def prismEdges (σ : ComposableArrows O 1) : Set ((partPoints ω σ ⊗ (Δ[1] : SSet.{w})) _⦋1⦌) :=
  {e | (e.1 ∈ levelEdges ω σ ∧ ∃ t, e.2 = (Δ[1] : SSet.{w}).σ 0 t) ∨
    ∃ y, e.1 = (partPoints ω σ).σ 0 y ∧ (partAt ω σ y 0).level = 0}

/-- The part of the points over the parts times an interval where sections with a given start are
prescribed: the start of the interval and the parts with all levels zero. -/
abbrev prismBase (σ : ComposableArrows O 1) : (partPoints ω σ ⊗ (Δ[1] : SSet.{w})).Subcomplex :=
  Λ[1, 0].preimage (snd _ _) ⊔ ((partLevels ω σ).part {0}).preimage (fst _ _)

/-- An edge is initial among the sections with the same start over the same operation. -/
abbrev IsInitialEdge (e : (correspondenceFamily ω β p) _⦋1⦌) : Prop :=
  ExtendsFixing p (fst _ _ ≫ partPoints.base ω β e.1) (prismEdges ω e.1)
    ((prismBase ω e.1).ι ≫ fst _ _ ≫ e.2.1) (prismBase ω e.1 ⊔ Λ[1, 1].preimage (snd _ _)) ⊤

end LanglandsSpectral
