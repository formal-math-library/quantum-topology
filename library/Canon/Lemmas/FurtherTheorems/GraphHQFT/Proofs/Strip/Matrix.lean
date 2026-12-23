/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.BackLoops
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.ConjugateMat
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Fit
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Move
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Same
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.TracksEntry

/-!
# The matrix of a coloured cobordism

The entries of the matrix of a coloured cobordism do not depend on the choices in its state sum.  So
isomorphic coloured cobordisms have the same matrix, and conjugation of closed components does not
change it.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.mat_eq`: the entries by any choice.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Same.mat_eq`: isomorphic coloured cobordisms.
* `FurtherTheory.GraphHQFT.ColouredCobordism.mat_conjugateOn`: conjugated coloured cobordisms.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum TopologicalSpace
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.ColouredCobordism

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {T : PointedEilenbergMacLaneOne G X x} {M N : ColouredSurface S T.fundamentalGroupEquiv}
  {P : ColouredCobordism M N} {a : Frame M} {b : Frame N} {hS : IsGCentreConstruction γ S}
  {R : Reps k γ} [Nonempty R.Label] (hR : IsStandard hS R)

variable (P) in
theorem nonempty_fitted (a : Frame M) (b : Frame N) : Nonempty (P.Fitted a b) := by
  obtain ⟨Q, h, ha, hb⟩ := P.exists_fits a b
  exact (Q.nonempty_choice a b).map fun d => ⟨Q, h, ha, hb, d⟩

include hR

/-- **The entries do not depend on the choices.** -/
theorem Choice.entry_eq_entry (hP : P.graph.IsTied) (ha : P.source.Fits a) (hb : P.target.Fits b)
    (d d' : P.Choice a b) : d'.entry hS R = d.entry hS R := by
  rw [← d.entry_strips hR (d.straight.isRegular_region hP ha hb) d'.strips d'.strips_eq,
    ← entry_rises { d with strips := d'.strips, strips_eq := d'.strips_eq } hR hP ha hb d'.rises]
  obtain ⟨e, hp, ht, hs, hr, he⟩ := exists_entry_track hR hP ha hb
    { d with strips := d'.strips, strips_eq := d'.strips_eq, rises := d'.rises } d'.point d'.track
  refine Eq.trans ?_ he
  exact entry_path hR hP ha hb e d' hp.symm (fun e => (ht e).symm) hs.symm hr.symm

/-- The entries of the matrix are those of any fitted form. -/
theorem mat_eq (hP : P.graph.IsTied) (F : P.Fitted a b) (j i) :
    P.mat hS R a b j i = F.choice.entry hS R j i := by
  have h : Nonempty (P.Fitted a b) := ⟨F⟩
  obtain ⟨d, d', e⟩ := (h.some.same.symm.trans F.same).exists_entry_eq hR (h.some.same.isTied hP)
    h.some.source_fits h.some.target_fits F.source_fits F.target_fits
  rw [mat, dif_pos h, Choice.entry_eq_entry hR (h.some.same.isTied hP) h.some.source_fits
    h.some.target_fits d, ← e, ← Choice.entry_eq_entry hR (F.same.isTied hP) F.source_fits
      F.target_fits d']

/-- **Isomorphic coloured cobordisms have the same matrix.** -/
theorem Same.mat_eq {Q : ColouredCobordism M N} (h : P.Same Q) (hP : P.graph.IsTied) :
    Q.mat hS R a b = P.mat hS R a b := by
  obtain ⟨F⟩ := Q.nonempty_fitted a b
  ext j i
  rw [ColouredCobordism.mat_eq hR (h.isTied hP) F, ColouredCobordism.mat_eq hR hP
    ⟨F.cob, h.trans F.same, F.source_fits, F.target_fits, F.choice⟩]

/-- **The conjugation of closed components does not change the matrix.** -/
theorem mat_conjugateOn (κ : G) {D : Clopens P.space.W}
    (hD : Disjoint (D : Set P.space.W) ((𝓡∂ (2 + 1)).boundary P.space.W)) (hP : P.graph.IsTied) :
    (P.conjugateOn κ hD).mat hS R a b = P.mat hS R a b := by
  obtain ⟨F⟩ := P.nonempty_fitted a b
  obtain ⟨D', hD', h⟩ := F.same.exists_conjugateOn κ hD
  obtain ⟨d, d', e⟩ := exists_entry_conjugateOn κ hD' hR (F.same.isTied hP) F.source_fits
    F.target_fits
  ext j i
  rw [mat_eq (P := P.conjugateOn κ hD) hR hP ⟨_, h, F.source_fits, F.target_fits, d'⟩,
    mat_eq hR hP ⟨F.cob, F.same, F.source_fits, F.target_fits, d⟩, e]

end FurtherTheory.GraphHQFT.ColouredCobordism

end
