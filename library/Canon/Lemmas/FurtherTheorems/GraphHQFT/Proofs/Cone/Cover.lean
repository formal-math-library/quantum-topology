/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.LensSystem
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Star
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Push
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Series.Ring

/-!
# The disc of the triangles at a vertex over the boundary of a region

The disc goes onto the triangles at the vertex, and its interior is embedded.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.Star.place`: the disc on the triangles of the region.
* `FurtherTheorems.GraphHQFT.Region.Star.lensPlace`: the disc on the boundary of a model.

## Main results

* `FurtherTheorems.GraphHQFT.Region.Star.isLensCover`: it covers the boundary off the other triangles.
-/

open Function Set FieldTheoryResults FieldTheoryResults.DeltaSurface FieldTheoryResults.RimSystem
open DefectTQFT DefectTQFT.SurgeryHQFT
open Relation (EqvGen)

universe v'

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region.Star

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {w : P.around.W} {l : Fin 3}
  {ι α β : Type} (K : P.Star w l ι α β) [Fintype ι] {n : ℕ} {e : Fin n ≃ P.Index}
  {positive : Fin n → Bool} {mate : Fin n × Fin 3 → Fin n × Fin 3}
  (h : IsClosedPattern (fun i => P.rimFace (e i)) positive mate)

include h in
theorem exists_place :
    ∃ f : C(K.disc, P.rim), ∀ i q, f (K.discTri i q) = P.rimFace (K.tri i) q := by
  refine exists_map_of_faces K.exists_discTri_eq fun i i' q q' he => ?_
  obtain ⟨rfl, rfl | rfl | ⟨j, hq, he⟩⟩ := K.discTri_eq_cases he
  · exact Subtype.ext ((K.face_vertex i).trans (K.face_vertex i').symm)
  · rfl
  · rcases K.eq_or_eq_across h he with rfl | rfl
    · rfl
    · obtain ⟨y, rfl⟩ := stdSimplex.exists_map_succAbove_eq _ q hq
      have := h.tri_edge (e.symm (K.tri i), l.succAbove j) y
      rw [K.mate_tri h] at this
      simpa using this

/-- **The disc on the triangles of the region.** -/
def place : C(K.disc, P.rim) :=
  (K.exists_place h).choose

theorem place_discTri (i : ι) (q : stdSimplex ℝ (Fin 3)) :
    K.place h (K.discTri i q) = P.rimFace (K.tri i) q :=
  (K.exists_place h).choose_spec i q

include h in
/-- Over a point off the boundary of the disc there are no other triangles. -/
theorem exists_discTri_eq_of_rimFace_eq {i : ι} {q : stdSimplex ℝ (Fin 3)} {t : P.Index}
    {q' : stdSimplex ℝ (Fin 3)} (he : P.rimFace (K.tri i) q = P.rimFace t q') (hq : q l ≠ 0) :
    ∃ i', K.tri i' = t ∧ K.discTri i q = K.discTri i' q' := by
  obtain ⟨i', hi, hg⟩ := K.eqvGen_of_glued h _ (K.discMate_succAbove h) hq
    (z := (e.symm t, q')) (h.glued (e.symm (K.tri i), q) (e.symm t, q')
      (by simpa only [Equiv.apply_symm_apply] using he))
  have hstep : ∀ {y y'}, EqvGen (PinchCollar.EdgeStep (K.discMate h)) y y' →
      K.discTri ((Fintype.equivFin ι).symm y.1) y.2 =
        K.discTri ((Fintype.equivFin ι).symm y'.1) y'.2 := fun {y y'} hy => by
    induction hy with
    | rel y y' hy =>
      obtain ⟨y₁, y₂⟩ := y
      obtain ⟨y₁', y₂'⟩ := y'
      obtain ⟨k, k', z, hm, rfl, rfl⟩ := hy
      obtain ⟨i, j, hi, hi'⟩ := K.exists_of_discMate h hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi'
      simp only [Equiv.symm_apply_apply]
      exact K.discTri_eq (stdSimplex.map_succAbove_apply_self _ _) (K.edge_across h i j)
    | refl y => rfl
    | symm y y' _ ih => exact ih.symm
    | trans y y' y'' _ _ ih ih' => exact ih.trans ih'
  exact ⟨i', e.symm.injective hi, by simpa only [Equiv.symm_apply_apply] using hstep hg⟩

variable {sgn : ι → Bool} (hs : ∀ i j, sgn (K.across h i j) = !sgn i)

theorem moved_discTri (i : ι) (q : stdSimplex ℝ (Fin 3)) :
    (K.pattern h hs).moved (K.discTri i q) = q l := by
  have := (K.pattern h hs).moved_tri (Fintype.equivFin ι i) q
  simp only [pattern, Equiv.symm_apply_apply] at this
  refine this.trans ?_
  simp [PinchCollar.Pattern.cornerValue]

/-- **Off its boundary the disc is embedded.** -/
theorem eq_of_place_eq {z z' : K.disc} (he : K.place h z = K.place h z') :
    z = z' ∨ (K.pattern h hs).moved z = 0 ∧ (K.pattern h hs).moved z' = 0 := by
  obtain ⟨i, q, rfl⟩ := K.exists_discTri_eq z
  obtain ⟨i', q', rfl⟩ := K.exists_discTri_eq z'
  rw [place_discTri, place_discTri] at he
  rw [moved_discTri, moved_discTri]
  have key : ∀ {i i' q q'}, P.rimFace (K.tri i) q = P.rimFace (K.tri i') q' → q l ≠ 0 →
      K.discTri i q = K.discTri i' q' := fun {i i' q q'} he hq => by
    obtain ⟨i'', hi, hz⟩ := K.exists_discTri_eq_of_rimFace_eq h he hq
    rwa [K.injective_tri hi] at hz
  by_cases hq : q l = 0
  · by_cases hq' : q' l = 0
    · exact .inr ⟨hq, hq'⟩
    · exact .inl (key he.symm hq').symm
  · exact .inl (key he hq)

variable (D : P.Model)

/-- The disc on the incoming end of a model. -/
def lensPlace : C(K.disc, (toClosedSurface D.bare.xBase₀).carrier) :=
  (D.endHomeomorph.symm : C(P.rim, _)).comp (K.place h)

theorem place_lensPlace (i : ι) (q : stdSimplex ℝ (Fin 3)) :
    D.place (D.bordism.inEnd (K.lensPlace h D (K.discTri i q))) = P.face (K.tri i) q :=
  (congrArg Subtype.val (D.endHomeomorph.apply_symm_apply _)).trans
    (congrArg Subtype.val (K.place_discTri h i q))

/-- The points of the incoming end on the other triangles. -/
def others : Set (toClosedSurface D.bare.xBase₀).carrier :=
  {y | ∃ i ∉ range K.tri, ∃ q, P.face i q = D.place (D.bordism.inEnd y)}

/-- **The disc covers the boundary** off the other triangles. -/
theorem isLensCover : IsLensCover (fun _ : Unit => K.pattern h hs) (fun _ => K.lensPlace h D)
    (K.others D) where
  isClosed := by
    have : Finite P.Index := .of_equiv _ e
    have e' : K.others D = (fun y => D.place (D.bordism.inEnd y)) ⁻¹'
        ⋃ i : ↥(range K.tri)ᶜ, range (P.face i) := by
      ext y
      simp [others]
    rw [e']
    exact (isClosed_iUnion_of_finite fun i : ↥(range K.tri)ᶜ =>
      (isCompact_range (P.face i).continuous).isClosed).preimage
        (D.place.continuous.comp D.bordism.inEnd.continuous)
  cover y hy := by
    obtain ⟨i, q, hq⟩ := mem_iUnion.1 (D.endHomeomorph y).2
    by_cases hi : i ∈ range K.tri
    · obtain ⟨i, rfl⟩ := hi
      refine ⟨(), K.discTri i q, D.endHomeomorph.injective (Subtype.ext ?_)⟩
      exact (K.place_lensPlace h D i q).trans hq
    · exact (hy ⟨i, hi, q, hq⟩).elim
  moved_eq_zero _ z hz := by
    obtain ⟨i, q, rfl⟩ := K.exists_discTri_eq z
    obtain ⟨t, ht, q', hq'⟩ := hz
    rw [place_lensPlace] at hq'
    rw [moved_discTri]
    by_contra hq
    obtain ⟨i', hi, -⟩ := K.exists_discTri_eq_of_rimFace_eq h (t := t) (Subtype.ext hq'.symm) hq
    exact ht ⟨i', hi⟩
  eq_or_moved _ z _ z' he := by
    refine (K.eq_of_place_eq h hs (D.endHomeomorph.symm.injective he)).imp ?_ id
    rintro rfl
    rfl

end FurtherTheorems.GraphHQFT.Region.Star

end
