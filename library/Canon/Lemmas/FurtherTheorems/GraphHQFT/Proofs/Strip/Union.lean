/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Matrix
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Union.CylinderPiece
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Union.Entries

/-!
# The matrices of disjoint unions

The matrix of a disjoint union of coloured cobordisms has the products of the entries of both
matrices as entries.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.DisjointUnion.mat_eq`: the matrix of a disjoint union.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Cylinder.mat_union`: the change of the frames of a
  disjoint union of surfaces.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum RibbonGraphB
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {T : PointedEilenbergMacLaneOne G X x}
  {M N L M' N' L' : ColouredSurface S T.fundamentalGroupEquiv} {hS : IsGCentreConstruction γ S}
  {R : Reps k γ} [Nonempty R.Label] (hR : IsStandard hS R) {a : Frame M} {b : Frame N} {f : Frame L}
  {a' : Frame M'} {b' : Frame N'} {f' : Frame L'}

namespace ColouredCobordism

include hR

/-- The matrix of a coloured cobordism when every isomorphic one has two complementary pieces. -/
theorem mat_eq_mul {D : M.DisjointUnion N L} {D' : M'.DisjointUnion N' L'}
    {P : ColouredCobordism M M'} {P' : ColouredCobordism N N'} {Q : ColouredCobordism L L'}
    (H : ∀ Q', Q.Same Q' → ∃ (A : Q'.Piece D.i D'.i) (B : Q'.Piece D.j D'.j),
      IsCompl (range A.map) (range B.map) ∧ ∀ g, P.Same (A.cob g) ∧ P'.Same (B.cob g))
    (hP : P.graph.IsTied) (hP' : P'.graph.IsTied) (hQ : Q.graph.IsTied)
    (ha : a.IsPart D.i f) (hb : b.IsPart D.j f) (ha' : a'.IsPart D'.i f') (hb' : b'.IsPart D'.j f')
    {s : a.State R} {t : b.State R} {r : f.State R} (hr : Frame.IsPair D s t r)
    {s' : a'.State R} {t' : b'.State R} {r' : f'.State R} (hr' : Frame.IsPair D' s' t' r') :
    Q.mat hS R f f' r' r = P.mat hS R a a' s' s * P'.mat hS R b b' t' t := by
  obtain ⟨F⟩ := Q.nonempty_fitted f f'
  obtain ⟨A, B, h, H⟩ := H F.cob F.same
  let d := F.choice.straight
  rw [mat_eq hR hQ ⟨F.cob, F.same, F.source_fits, F.target_fits, d⟩,
    mat_eq hR hP ⟨A.cob d.map, (H _).1,
      F.source_fits.comap A.isInclusion A.source A.map_source ha,
      F.target_fits.comap A.isInclusion A.target A.map_target ha', A.choice ha ha' d⟩,
    mat_eq hR hP' ⟨B.cob d.map, (H _).2,
      F.source_fits.comap B.isInclusion B.source B.map_source hb,
      F.target_fits.comap B.isInclusion B.target B.map_target hb', B.choice hb hb' d⟩]
  exact A.entry_eq_mul B h ha ha' hb hb' rfl hR (F.same.isTied hQ) F.source_fits F.target_fits
    hr hr'

omit hR [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  [PivotalCategoryB γ.GCentre] in
/-- A disjoint union is tied if both parts are. -/
theorem DisjointUnion.isTied {D₀ : M.DisjointUnion N L} {D₁ : M'.DisjointUnion N' L'}
    {P : ColouredCobordism M M'} {P' : ColouredCobordism N N'} {Q : ColouredCobordism L L'}
    (D : DisjointUnion D₀ D₁ P P' Q) (hP : P.graph.IsTied) (hP' : P'.graph.IsTied) :
    Q.graph.IsTied := fun c => by
  obtain ⟨c | c, rfl⟩ := D.bijective_coupon.2 c
  · obtain ⟨top, h⟩ := hP c
    exact ⟨top, by simpa [D.part₀.isPart.legs_eq] using h⟩
  · obtain ⟨top, h⟩ := hP' c
    exact ⟨top, by simpa [D.part₁.isPart.legs_eq] using h⟩

/-- **The matrix of a disjoint union** has products of entries as entries. -/
theorem DisjointUnion.mat_eq {D₀ : M.DisjointUnion N L} {D₁ : M'.DisjointUnion N' L'}
    {P : ColouredCobordism M M'} {P' : ColouredCobordism N N'} {Q : ColouredCobordism L L'}
    (D : DisjointUnion D₀ D₁ P P' Q) (hP : P.graph.IsTied) (hP' : P'.graph.IsTied)
    (ha : a.IsPart D₀.i f) (hb : b.IsPart D₀.j f) (ha' : a'.IsPart D₁.i f')
    (hb' : b'.IsPart D₁.j f') {s : a.State R} {t : b.State R} {r : f.State R}
    (hr : Frame.IsPair D₀ s t r) {s' : a'.State R} {t' : b'.State R} {r' : f'.State R}
    (hr' : Frame.IsPair D₁ s' t' r') :
    Q.mat hS R f f' r' r = P.mat hS R a a' s' s * P'.mat hS R b b' t' t :=
  mat_eq_mul hR (fun _ h => D.exists_piece h) hP hP' (D.isTied hP hP') ha hb ha' hb' hr hr'

/-- **The change of the frames of a disjoint union.** -/
theorem Cylinder.mat_union (D : M.DisjointUnion N L) {W : ColouredCobordism M M}
    {W' : ColouredCobordism N N} {W'' : ColouredCobordism L L} (h : W.Cylinder) (h' : W'.Cylinder)
    (h'' : W''.Cylinder) {a' : Frame M} {b' : Frame N} {f' : Frame L} (ha : a.IsPart D.i f)
    (hb : b.IsPart D.j f) (ha' : a'.IsPart D.i f') (hb' : b'.IsPart D.j f')
    {s : a.State R} {t : b.State R} {r : f.State R} (hr : Frame.IsPair D s t r)
    {s' : a'.State R} {t' : b'.State R} {r' : f'.State R} (hr' : Frame.IsPair D s' t' r') :
    W''.mat hS R f f' r' r = W.mat hS R a a' s' s * W'.mat hS R b b' t' t := by
  have key : ∀ {M : ColouredSurface S T.fundamentalGroupEquiv} {W : ColouredCobordism M M},
      W.Cylinder → W.graph.IsTied := fun h c => (Fin.cast h.coupons_eq c).elim0
  exact mat_eq_mul hR (fun _ => h.exists_piece D h' h'') (key h) (key h') (key h'') ha hb ha' hb'
    hr hr'

end ColouredCobordism

end FurtherTheory.GraphHQFT

end
