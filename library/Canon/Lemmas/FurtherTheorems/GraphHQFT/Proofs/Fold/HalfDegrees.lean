/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.HalfSum

/-!
# Degrees of sides along isotopies and exchanges of triangles

## Main results

* `FurtherTheorems.GraphHQFT.Region.RimIsotopy.isSideDegree`: degrees do not change along an isotopy.
* `FurtherTheorems.GraphHQFT.Region.Fold.isSideDegree_old`: other triangles keep their degrees.
-/

open Function Set DefectTQFT FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface DefectTQFT.TetraSystem
  DefectTQFT.SurgeryHQFT
open scoped unitInterval

universe w' v'

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {i j : P.Index} {m m' : Fin 3} {a a' : G}

/-- A side has one degree. -/
theorem IsSideDegree.eq (h : P.IsSideDegree φ i m a) (hP : P.IsRegular)
    (h' : P.IsSideDegree φ i m a') : a = a' := by
  obtain ⟨S, -⟩ := hP.exists_system φ
  obtain ⟨z, hz⟩ := S.range_place.ge (hP.isProper.face_mem i (sideMiddlePoint m))
  exact (h S z hz).symm.trans (h' S z hz)

/-- A common side has the same degree for both triangles. -/
theorem IsSideDegree.congr (h : P.IsSideDegree φ i m a)
    (e : P.face i (sideMiddlePoint m) = P.face j (sideMiddlePoint m')) :
    P.IsSideDegree φ j m' a := fun S z hz => h S z (hz.trans e.symm)

/-- **Sides keep their degrees along an isotopy.** -/
theorem RimIsotopy.isSideDegree {f : P.Index → C(stdSimplex ℝ (Fin 3), P.around.W)}
    {η : ∀ q, Path (P.map q) x} (h : P.RimIsotopy f η) (hP : P.IsRegular)
    (ha : P.IsSideDegree φ i m a) : (P.withFaces f η).IsSideDegree φ i m a := by
  have hP' := h.isRegular hP
  obtain ⟨a', ha'⟩ := hP'.exists_isSideDegree φ i m
  obtain ⟨S, -⟩ := hP.exists_system φ
  obtain ⟨D⟩ := hP.nonempty_model
  obtain ⟨b, c, p, hp, H⟩ := S.colourDeg_eq_deg hP.isProper i m
  obtain ⟨b', c', p', hp', H'⟩ := (h.system S D).colourDeg_eq_deg hP'.isProper i m
  obtain ⟨z, hz⟩ := S.range_place.ge (hP.isProper.face_mem i (sideMiddlePoint m))
  obtain ⟨z', hz'⟩ := (h.system S D).range_place.ge (hP'.isProper.face_mem i (sideMiddlePoint m))
  have e : a' = a := by
    rw [← ha S z hz, H z hz, ← ha' _ z' hz', H' z' hz']
    refine S.degree.deg_eq_of_apply_eq _ p fun t => S.isEmbedding.injective ?_
    exact (S.place_toModel_symm D _).trans (((h.endPlace_eq_iff D).1 (hp' t)).trans (hp t).symm)
  exact e ▸ ha'

/-- **Sides of other triangles keep their degrees.** -/
theorem Fold.isSideDegree_old {ι : Type} {f : ι → C(stdSimplex ℝ (Fin 3), P.around.W)}
    (h : P.Fold f) (hP : P.IsRegular) (hP' : (P.withTriangles f).IsRegular)
    (hi : i ∉ range h.index) {l : ι} (hl : f l = P.face i) (ha : P.IsSideDegree φ i m a) :
    (P.withTriangles f).IsSideDegree φ l m a := by
  obtain ⟨F⟩ := h.nonempty_filling hP
  obtain ⟨D⟩ := hP.nonempty_model
  refine (F.gluing D φ hP).left.isSideDegree hP ha hP' fun q => ?_
  exact (DFunLike.congr_fun hl q).trans (D.push_eq_self F.depth (F.depth_old i hi q)).symm

end FurtherTheorems.GraphHQFT.Region

end
