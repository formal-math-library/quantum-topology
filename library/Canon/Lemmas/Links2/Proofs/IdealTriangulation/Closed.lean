/-
Ideal triangulations of a marked surface as closed triangles glued along their sides.
-/
import Canon.Lemmas.Links2.Proofs.IdealTriangulation.Punctured
import Canon.Lemmas.Surface.PuncturedTriangulation
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Exceptional

/-!
# Ideal triangulations of a marked surface as glued closed triangles

An ideal triangulation of a marked surface in the sense of the proofs (`Canon.IdealTriangulation`)
presents the whole surface, marked points included, as closed triangles glued along their sides
(`Surface.PuncturedIdealTriangulation`), the corners going to the marked points. Without the corners
this is the triangulation of the punctured surface by ideal triangles.

## Main definitions

* `Published2.Links.IdealTriangulation.toClosed`: the triangulation by closed triangles.

## Main results

* `Published2.Links.IdealTriangulation.toClosed_side`: it has the same labels of the sides.
* `Published2.Links.IdealTriangulation.faceMap_toClosed_toSimplex`: without its corners it is the
  triangulation `toOfficial` of the punctured surface.
-/

open Set

noncomputable section

namespace Published2.Links.IdealTriangulation

open Surface (idealTriangle planeToTriangle toSimplex ofSimplex triangleCorner ClosedSideGlued
  PuncturedIdealTriangulation)

variable {M : Canon.MarkedSurface} (T : Canon.IdealTriangulation M)

/-- A continuous map of the closed triangle that keeps the open sides fixes the corners. -/
theorem apply_vertex_of_mapsTo {h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hc : ContinuousOn h Canon.stdTriangle)
    (hs : ∀ k, MapsTo h (Canon.stdTriangleSide k) (Canon.stdTriangleSide k)) (k : Fin 3) :
    h (Canon.stdTriangleVertex k) = Canon.stdTriangleVertex k := by
  have key : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, planeToTriangle (h (Canon.sidePath k s)) (k + 2) = 0 := by
    intro k
    have h0 : EqOn (fun s => planeToTriangle (h (Canon.sidePath k s)) (k + 2)) (fun _ => 0)
        (Ioo (0 : ℝ) 1) := fun s hs' => by
      obtain ⟨u, hu, e⟩ := (Canon.sidePath_image k).symm.subset
        (hs k (Canon.sidePath_image k ▸ mem_image_of_mem _ hs'))
      beta_reduce
      rw [← e, planeToTriangle_sidePath, Surface.sideAt_add_two]
    exact h0.of_subset_closure (((continuous_apply (k + 2)).comp
      Surface.continuous_planeToTriangle).comp_continuousOn (hc.comp
        (Canon.continuous_sidePath k).continuousOn fun s hs => Canon.sidePath_mem_stdTriangle k hs))
      continuousOn_const Ioo_subset_Icc_self (closure_Ioo zero_ne_one).ge
  have e1 := key k 0 (left_mem_Icc.2 zero_le_one)
  have e2 := key (k + 2) 1 (right_mem_Icc.2 zero_le_one)
  have h0 : Canon.sidePath k 0 = Canon.stdTriangleVertex k := by simp [Canon.sidePath]
  rw [show Canon.sidePath (k + 2) 1 = Canon.stdTriangleVertex k by fin_cases k <;>
    simp [Canon.sidePath], show k + 2 + 2 = k + 1 by fin_cases k <;> rfl] at e2
  rw [h0] at e1
  have hsum := Surface.planeToTriangle_sum (h (Canon.stdTriangleVertex k))
  have e3 : planeToTriangle (h (Canon.stdTriangleVertex k)) k = 1 := by
    fin_cases k <;> simp at e1 e2 hsum ⊢ <;> linarith
  have e : planeToTriangle (h (Canon.stdTriangleVertex k)) = Surface.sideAt k 0 := by
    funext j
    rcases (show ∀ j k : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 by decide) j k with rfl | rfl | rfl
    · rw [e3, Surface.sideAt_self, sub_zero]
    · rw [e2, Surface.sideAt_add_one]
    · rw [e1, Surface.sideAt_add_two]
  rw [← planePoint_planeToTriangle (h _), e, planePoint_sideAt, h0]

/-- **Every ideal triangulation of a marked surface is glued from closed triangles**, with the
marked points as the images of the corners. The sides of each face lie on the same edges, off the
corners the characteristic maps are those of `toOfficial`, and on the closed triangles they differ
from those of the faces by bijections that keep the open triangle and the open sides. -/
theorem exists_closed :
    ∃ U : PuncturedIdealTriangulation M.carrier (M.marked : Set M.carrier) (Fin T.numFaces)
      (Fin T.numEdges), U.side = T.side ∧
        (∀ f (x : idealTriangle), U.faceMap f (toSimplex x) = (toOfficial T).faceMap f x) ∧
        ∀ f, ∃ h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
          ContinuousOn h Canon.stdTriangle ∧ BijOn h Canon.stdTriangle Canon.stdTriangle ∧
          BijOn h Canon.stdTriangleInterior Canon.stdTriangleInterior ∧
          (∀ k, BijOn h (Canon.stdTriangleSide k) (Canon.stdTriangleSide k)) ∧
          ∀ x : stdSimplex ℝ (Fin 3), U.faceMap f x = T.face f (h (planePoint x)) := by
  choose h hc hb hi hk hf using exists_faceMap_toOfficial T
  have hv : ∀ f k, h f (Canon.stdTriangleVertex k) = Canon.stdTriangleVertex k := fun f =>
    apply_vertex_of_mapsTo (hc f) fun k => (hk f k).mapsTo
  let φ : Fin T.numFaces → stdSimplex ℝ (Fin 3) → M.carrier := fun f x =>
    T.face f (h f (planePoint x))
  have hcorner : ∀ f k, φ f (triangleCorner k) = T.face f (Canon.stdTriangleVertex k) := by
    intro f k
    have e : (triangleCorner k : Fin 3 → ℝ) = Surface.sideAt k 0 := by
      funext j
      rw [Surface.triangleCorner_apply]
      rcases (show ∀ j k : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 by decide) j k with
        rfl | rfl | rfl
      · rw [if_pos rfl, Surface.sideAt_self, sub_zero]
      · rw [if_neg (by fin_cases k <;> decide), Surface.sideAt_add_one]
      · rw [if_neg (by fin_cases k <;> decide), Surface.sideAt_add_two]
    change T.face f (h f (planePoint (triangleCorner k : Fin 3 → ℝ))) = _
    rw [e, planePoint_sideAt, show Canon.sidePath k 0 = Canon.stdTriangleVertex k by
      simp [Canon.sidePath], hv]
  have hoff : ∀ f (x : stdSimplex ℝ (Fin 3)) (hx : ¬ ∃ i, (x : Fin 3 → ℝ) i = 1),
      φ f x = (toOfficial T).faceMap f (ofSimplex x hx) := fun f x hx => (hf f (ofSimplex x hx)).symm
  have hcont : ∀ f, Continuous (φ f) := fun f =>
    ((T.face_continuousOn f).comp (hc f) (hb f).mapsTo).comp_continuous
      (continuous_planePoint.comp continuous_subtype_val) fun x => planePoint_mem x.2
  have hmem : ∀ f (x : stdSimplex ℝ (Fin 3)), φ f x ∈ (M.marked : Set M.carrier) ↔
      ∃ i, (x : Fin 3 → ℝ) i = 1 := fun f x => by
    constructor
    · intro hx
      by_contra hne
      rw [hoff f x hne] at hx
      exact ((toOfficial T).faceMap f _).2 hx
    · rintro ⟨i, hi⟩
      rw [Surface.eq_triangleCorner hi, hcorner]
      exact T.face_vertex_mem_marked f i
  -- corners that follow one another around a marked point are glued
  have hnext : ∀ c d : Fin T.numFaces × Fin 3, T.gluing.NextCorner c d →
      ClosedSideGlued T.side ⟨c.1, triangleCorner (c.2 + 1)⟩ ⟨d.1, triangleCorner (d.2 + 1)⟩ := by
    rintro c d ⟨hcd, hne⟩
    refine ⟨c.2, d.2 + 1, fun e => hne e.symm, hcd.symm, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Surface.triangleCorner_apply]
    · exact if_neg (by generalize c.2 = n; revert n; decide)
    · exact if_neg (by generalize d.2 = n; revert n; decide)
    · rw [if_neg (by generalize d.2 = n; revert n; decide),
        if_neg (by generalize c.2 = n; revert n; decide)]
  have hstep : ∀ c d : Fin T.numFaces × Fin 3, Relation.EqvGen T.gluing.NextCorner c d →
      Relation.EqvGen (ClosedSideGlued T.side) ⟨c.1, triangleCorner (c.2 + 1)⟩
        ⟨d.1, triangleCorner (d.2 + 1)⟩ := fun c d hcd => by
    induction hcd with
    | rel c d hcd => exact .rel _ _ (hnext c d hcd)
    | refl => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i₁ i₂ => exact i₁.trans _ _ _ i₂
  have hvert : ∀ f g (k l : Fin 3), (f, k) ≠ (g, l) → T.side f k = T.side g l →
      T.face f (Canon.stdTriangleVertex (k + 1)) = T.face g (Canon.stdTriangleVertex l) := by
    intro f g k l hne hside
    have := T.face_vertex_eq_of_nextCorner (c := (f, k)) (d := (g, l - 1))
      ⟨by rw [sub_add_cancel]; exact hside.symm, by rwa [sub_add_cancel, ne_comm]⟩
    rwa [sub_add_cancel] at this
  have hglue : ∀ p q : (_ : Fin T.numFaces) × stdSimplex ℝ (Fin 3), ClosedSideGlued T.side p q →
      φ p.1 p.2 = φ q.1 q.2 := by
    intro p q hpq
    by_cases hx : ∃ i, (p.2 : Fin 3 → ℝ) i = 1
    · obtain ⟨i, hi⟩ := hx
      obtain ⟨k, l, hne, hside, hp, hq, h1, h2⟩ := hpq
      rcases (show ∀ i k : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 by decide) i k with
        rfl | rfl | rfl
      · rw [Surface.eq_triangleCorner hi, Surface.eq_triangleCorner (h2.trans hi), hcorner, hcorner]
        exact (hvert _ _ _ _ hne.symm hside.symm).symm
      · rw [Surface.eq_triangleCorner hi, Surface.eq_triangleCorner (h1.trans hi), hcorner, hcorner]
        exact hvert _ _ _ _ hne hside
      · exact absurd (hp.symm.trans hi) zero_ne_one
    · have hy := mt hpq.exists_eq_one_iff.2 hx
      rw [hoff _ _ hx, hoff _ _ hy]
      refine congrArg Subtype.val ((toOfficial T).faceMap_eq_faceMap_iff.2 (.inr ?_))
      rw [toOfficial_side]
      exact hpq
  have hinj : ∀ p q : (_ : Fin T.numFaces) × stdSimplex ℝ (Fin 3), φ p.1 p.2 = φ q.1 q.2 →
      Relation.EqvGen (ClosedSideGlued T.side) p q := by
    rintro ⟨f, x⟩ ⟨g, y⟩ (hpq : φ f x = φ g y)
    by_cases hx : ∃ i, (x : Fin 3 → ℝ) i = 1
    · obtain ⟨j, hj⟩ := (hmem g y).1 (hpq ▸ (hmem f x).2 hx)
      obtain ⟨i, hi⟩ := hx
      rw [Surface.eq_triangleCorner hi, Surface.eq_triangleCorner hj, hcorner, hcorner] at hpq
      have := hstep (f, i - 1) (g, j - 1) (T.eqvGen_nextCorner_of_vertex_eq (by
        simpa only [sub_add_cancel] using hpq))
      rw [Surface.eq_triangleCorner hi, Surface.eq_triangleCorner hj]
      simpa only [sub_add_cancel] using this
    · have hy := mt ((hmem f x).1 ∘ (hpq ▸ (hmem g y).2)) hx
      rw [hoff _ _ hx, hoff _ _ hy] at hpq
      rcases (toOfficial T).faceMap_eq_faceMap_iff.1 (Subtype.ext hpq) with ⟨rfl, e⟩ | e
      · rw [show x = y from congrArg toSimplex e]
        exact .refl _
      · rw [toOfficial_side] at e
        exact .rel _ _ e
  refine ⟨PuncturedIdealTriangulation.ofFaceMaps T.side
    (toOfficial_side T ▸ (toOfficial T).side_surjective)
    (toOfficial_side T ▸ (toOfficial T).side_le_two) φ hcont (fun s => ?_) hglue hinj ?_, rfl,
    fun f x => (hf f x).symm, fun f => ⟨h f, hc f, hb f, hi f, hk f, fun _ => rfl⟩⟩
  · by_cases hs : s ∈ M.marked
    · obtain ⟨c, hc⟩ := T.exists_corner_of_mem_marked hs
      exact ⟨c.1, triangleCorner (c.2 + 1), (hcorner _ _).trans hc⟩
    · obtain ⟨f, x, hx⟩ := (toOfficial T).exists_faceMap_eq ⟨s, hs⟩
      exact ⟨f, toSimplex x, (hf f x).symm.trans (congrArg Subtype.val hx)⟩
  · ext s
    constructor
    · rintro ⟨c, rfl⟩
      exact (hmem _ _).2 ⟨c.2, by rw [Surface.triangleCorner_apply, if_pos rfl]⟩
    · intro hs
      obtain ⟨c, hc⟩ := T.exists_corner_of_mem_marked hs
      exact ⟨(c.1, c.2 + 1), (hcorner _ _).trans hc⟩

/-- The closed triangles, glued along their sides, of an ideal triangulation of a marked surface. -/
def toClosed : PuncturedIdealTriangulation M.carrier (M.marked : Set M.carrier) (Fin T.numFaces)
    (Fin T.numEdges) :=
  (exists_closed T).choose

/-- The sides of the faces of the two triangulations lie on the same edges. -/
theorem toClosed_side : (toClosed T).side = T.side :=
  (exists_closed T).choose_spec.1

/-- Without the corners of its triangles `toClosed` is the triangulation `toOfficial` of the
punctured surface. -/
theorem faceMap_toClosed_toSimplex (f : Fin T.numFaces) (x : idealTriangle) :
    (toClosed T).faceMap f (toSimplex x) = (toOfficial T).faceMap f x :=
  (exists_closed T).choose_spec.2.1 f x

/-- The characteristic maps of the closed triangles differ from those of the faces by bijections of
the closed triangle that keep the open triangle and the open sides. -/
theorem exists_faceMap_toClosed (f : Fin T.numFaces) :
    ∃ h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ContinuousOn h Canon.stdTriangle ∧ BijOn h Canon.stdTriangle Canon.stdTriangle ∧
      BijOn h Canon.stdTriangleInterior Canon.stdTriangleInterior ∧
      (∀ k, BijOn h (Canon.stdTriangleSide k) (Canon.stdTriangleSide k)) ∧
      ∀ x : stdSimplex ℝ (Fin 3), (toClosed T).faceMap f x = T.face f (h (planePoint x)) :=
  (exists_closed T).choose_spec.2.2 f

end Published2.Links.IdealTriangulation
