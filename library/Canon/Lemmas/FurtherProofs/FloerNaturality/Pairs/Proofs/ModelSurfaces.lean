/-
Model surfaces with a place for a neck, each with one more handle than the one before.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.GenusOneDiagrams
import Canon.Lemmas.FloerAnalysis.MOV.DiagramsJoined
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Handles.Proofs.StabilisedTorsion
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ExchangeDescent
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SewnReadings
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ShortNeck

/-!
# Model surfaces

Every model surface carries a diagram with one basepoint and a disc off its circles. The diagram of
the next one is the stabilisation at this disc: the surface is sewn to a torus, and the coordinate
circles of the torus are the new handle. Away from the disc the surface after surgery on the handle
is the surface before.

## Main definitions

* `FurtherProofs.FloerNaturality.ModelStage`: a diagram with a place for a neck.
* `FurtherProofs.FloerNaturality.ModelStage.surface`: its surface as a based surface.
* `FurtherProofs.FloerNaturality.ModelStage.next`: the stabilisation.
* `FurtherProofs.FloerNaturality.ModelStage.Handle`: its handle on the based surfaces.
* `FurtherProofs.FloerNaturality.modelStage`: the stages of all positive genera.
* `FurtherProofs.FloerNaturality.modelSurface`, `modelCut`, `modelDual`, `modelBase`: the surfaces
  of all genera, with their handles.
-/

noncomputable section

open FurtherProofs.DInvariant
open Set Metric Canon HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Real

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- A diagram with one basepoint and a place for a neck, with a larger disc around it. -/
structure ModelStage where
  /-- The diagram. -/
  diagram : PointedDiagram
  k_eq_one : diagram.k = 1
  /-- The larger disc. -/
  outer : NeckPlace diagram
  /-- The place for a neck. -/
  place : NeckPlace diagram
  isShrunkCoordinate_place : IsShrunkCoordinate place.coord outer.coord (1 / 512)

namespace ModelStage

variable (S : ModelStage)

/-- The index of the basepoint. -/
def index : Fin S.diagram.k := ⟨0, S.k_eq_one ▸ one_pos⟩

/-- The coordinate of half the disc of the neck. -/
theorem exists_half : ∃ c : BoundaryCoordinates S.diagram.Surface 1,
    IsShrunkCoordinate c S.place.coord (1 / 2) :=
  let ⟨c, hc, _⟩ := exists_isShrunkCoordinate S.place.coord S.place.target (l := 1 / 2)
    (by norm_num) (by norm_num)
  ⟨c, hc⟩

/-- The coordinate of half the disc of the neck. -/
def half : BoundaryCoordinates S.diagram.Surface 1 := S.exists_half.choose

theorem isShrunkCoordinate_half : IsShrunkCoordinate S.half S.place.coord (1 / 2) :=
  S.exists_half.choose_spec

/-- There are places for a neck on every diagram with one basepoint. -/
theorem exists_places {E : PointedDiagram} (hk : E.k = 1) :
    ∃ M N : NeckPlace E, IsShrunkCoordinate N.coord M.coord (1 / 512) := by
  obtain ⟨c, hc, h, -⟩ := FloerTheory.AbsoluteGrading.exists_regionCoordinates E ⟨0, hk ▸ one_pos⟩
  obtain ⟨c', hs, -⟩ := exists_isShrunkCoordinate c hc (l := 1 / 512) (by norm_num) (by norm_num)
  exact ⟨⟨c, hc, h⟩, ⟨c', hs.target, disjoint_source_of_shrunk hs h⟩, hs⟩

/-- The stage of a diagram with one basepoint. -/
def ofDiagram {E : PointedDiagram} (hk : E.k = 1) : ModelStage where
  diagram := E
  k_eq_one := hk
  outer := (exists_places hk).choose
  place := (exists_places hk).choose_spec.choose
  isShrunkCoordinate_place := (exists_places hk).choose_spec.choose_spec

/-- The next stage, with one more handle. -/
def next : ModelStage := ofDiagram (E := S.place.model S.isShrunkCoordinate_half) S.k_eq_one

/-- The surface of a stage can be read on a based surface. -/
theorem exists_isReadOn : ∃ (F : BasedSurface) (d : S.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F),
    F.IsReadOn (S.diagram.w S.index) d := by
  have := S.diagram.isOfType.compactSpace
  have := S.diagram.isOfType.connectedSpace
  exact BasedSurface.exists_isReadOn _

/-- The based surface of a stage. -/
def surface : BasedSurface := S.exists_isReadOn.choose

/-- The surface of the diagram, read on the based surface. -/
def chart : S.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ S.surface := S.exists_isReadOn.choose_spec.choose

theorem isReadOn_chart : S.surface.IsReadOn (S.diagram.w S.index) S.chart :=
  S.exists_isReadOn.choose_spec.choose_spec

/-- The surface can be cut along the first lower circle. -/
theorem nonempty_cut : Nonempty (Cut S.surface) :=
  have := S.diagram.isOfType.compactSpace
  let ⟨K, _⟩ := exists_cut_of_isSystem ((MOV.isSystem_lower (z := ∅) S.k_eq_one fun _ =>
    disjoint_empty _).mono (singleton_subset_iff.2 (.inl (mem_range_self S.index))))
    S.isReadOn_chart.map_point ⟨0, S.diagram.d_pos⟩
  ⟨K⟩

/-- The handle of the next stage, on the based surfaces. -/
structure Handle where
  /-- The lower circle of the handle. -/
  cut : Cut S.next.surface
  /-- The upper circle of the handle. -/
  dual : cut.Dual
  /-- The surface without the handle. -/
  base : Diffeo S.surface cut.base
  range_cut : cut.curve.range = S.next.chart '' (newMap S.half '' range torusLower)
  range_dual : dual.curve.range = S.next.chart '' (newMap S.half '' range torusUpper)
  base_chart : ∀ x ∉ (S.half.coord 0).source,
    base (S.chart x) = cut.cap.toFun (S.next.chart (oldMap S.half x))

/-- The handle exists. -/
theorem nonempty_handle : Nonempty S.Handle := by
  have hc := S.isShrunkCoordinate_half.target
  have hw : S.diagram.w S.index ∉ (S.half.coord 0).source := fun h =>
    disjoint_left.1 (disjoint_source_of_shrunk S.isShrunkCoordinate_half S.place.disjoint) h
      (.inr (mem_range_self _))
  let d' : ModelSurface S.half ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ S.next.surface := S.next.chart
  have hr : S.next.surface.IsReadOn (oldMap S.half (S.diagram.w S.index)) d' :=
    S.next.isReadOn_chart
  obtain ⟨K, hK⟩ := Cut.exists_torusLower hc hw hr
  obtain ⟨e, he⟩ := Cut.exists_dual_torusUpper hc hw hr hK
  obtain ⟨β, hβ⟩ := exists_sewnBase hc hw hr hK S.isReadOn_chart
  exact ⟨⟨K, e, β, hK, he, hβ⟩⟩

/-- The handle of the next stage. -/
def handle : S.Handle := S.nonempty_handle.some

/-- The first stage, of genus one. -/
def first : ModelStage :=
  ofDiagram (E := GenusOneDiagrams.crossDiagram π GenusOneDiagrams.exp_pi_ne_one) rfl

end ModelStage

/-- The stages of all genera. -/
def modelStage : ℕ → ModelStage
  | 0 => .first
  | g + 1 => (modelStage g).next

/-- The surface of the stage `g` has genus `g + 1`. -/
theorem isOfType_modelStage (g : ℕ) : Surface.IsOfType (modelStage g).surface (g + 1) 0 0 := by
  have key : (modelStage g).diagram.genus = g + 1 := by
    induction g with
    | zero => rfl
    | succ g ih => exact congrArg (· + 1) ih
  exact key ▸ (modelStage g).diagram.isOfType.of_homeomorph (modelStage g).chart.toHomeomorph

/-- The model surface of genus `g`. -/
def modelSurface : ℕ → BasedSurface
  | 0 => (modelStage 0).nonempty_cut.some.base
  | g + 1 => (modelStage g).surface

theorem isOfType_modelSurface (g : ℕ) : Surface.IsOfType (modelSurface g) g 0 0 :=
  match g with
  | 0 => Cut.isOfType_of_succ _ (isOfType_modelStage 0)
  | g + 1 => isOfType_modelStage g

/-- The circle of the handle of a model surface. -/
def modelCut : (g : ℕ) → Cut (modelSurface (g + 1))
  | 0 => (modelStage 0).nonempty_cut.some
  | g + 1 => (modelStage g).handle.cut

/-- The dual circle of the handle of a model surface. -/
def modelDual : (g : ℕ) → (modelCut g).Dual
  | 0 => (modelCut 0).nonempty_dual.some
  | g + 1 => (modelStage g).handle.dual

/-- Without the handle a model surface is the one before. -/
def modelBase : (g : ℕ) → Diffeo (modelSurface g) (modelCut g).base
  | 0 => .refl _
  | g + 1 => (modelStage g).handle.base

/-- There are no pairs of handlebodies on the sphere. -/
instance isEmpty_bodyPair : IsEmpty (BodyPair (modelSurface 0)) :=
  ⟨fun P => let ⟨_, _, h⟩ := P.exists_lower
    h.pos.ne' (h.isOfType.genus_unique (isOfType_modelSurface 0))⟩

end FurtherProofs.FloerNaturality

end
