/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.ChangeTracks
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.GaugeSum

/-!
# The matrix of a coloured cobordism does not depend on the tracks

The tracks of the strata of a coloured cobordism give the colours in its state sum.  Other tracks
change the colours by elements of the group and add loops to the paths in front of the strata, and
the sum stays.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.exists_entry_track`
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.ColouredCobordism.Choice

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {T : PointedEilenbergMacLaneOne G X x} {M N : ColouredSurface S T.fundamentalGroupEquiv}
  {P : ColouredCobordism M N} {a : Frame M} {b : Frame N} {hS : IsGCentreConstruction γ S}
  {R : Reps k γ} [Nonempty R.Label]

/-- **The entries do not depend on the tracks.** -/
theorem exists_entry_track (hR : IsStandard hS R) (hP : P.graph.IsTied) (ha : P.source.Fits a)
    (hb : P.target.Fits b) (d : P.Choice a b) (p : P.graph.Stratum → P.Point)
    (τ : ∀ e, P.Track (p e) e) : ∃ d' : P.Choice a b, d'.point = p ∧ (∀ e, d'.track e ≍ τ e) ∧
      d'.strips = d.strips ∧ d'.rises = d.rises ∧ d'.entry hS R = d.entry hS R := by
  obtain ⟨d', u, l, ht, hs, hr, hl, hl', h⟩ :=
    exists_sum_withTracks hR hP ha hb d fun e => ⟨p e, τ e⟩
  have ht := fun e => Sigma.mk.inj (congrFun ht e)
  refine ⟨d', funext fun e => (ht e).1, fun e => (ht e).2, hs, hr, ?_⟩
  ext j i
  refine congrArg (HMul.hMul _) ((h j i).trans ?_)
  rw [← d.toDress_gdress hS]
  exact sum_gauge hR hP ha hb (d.exists_component_mid hS) d hl hl' j i

end FurtherTheory.GraphHQFT.ColouredCobordism.Choice

end
