import Canon.Lemmas.FurtherTheory.PointDefects.Stars
import Canon.Lemmas.FurtherTheory.PointDefects.SubdividedInsertions

/-!
# Stars of points in fine subdivisions

In a subdivision in which the vertices around a point lie in the open star of the point below, the
star of every point is the ball around a point, and it can be cut out.

* `FurtherTheory.exists_point_eq_single`, `FurtherTheory.exists_vertex_over`: the points of a
  subdivided complex.
* `FurtherTheory.IsSubdivision.exists_star`: their stars.
-/

open Finset CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex
  FurtherTheory.RTDefect FurtherTheory.PointDefects
open DefectTQFT.DefectBordism (IsInsertion)

noncomputable section

universe u

namespace FurtherTheory

section Points

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {A P : StratifiedComplex L c}
  {g : ℕ → ℕ → ℝ} {h : A.Space ≃ₜ P.Space}

/-- A vertex in a stratum of dimension zero sits at a vertex of the same sign. -/
theorem exists_point_eq_single (H : IsLinearChart A P g h) {x : Σ i, L i} (hx : (x.1 : ℕ) = c)
    {a : ℕ} (ha : A.label {a} = some x) :
    ∃ u, P.label {u} = some x ∧ P.orient {u} = A.orient {a} ∧ g a = Pi.single u 1 := by
  have hl := H.label_imageSimplex ha
  have hc := P.card_le hl
  obtain ⟨u, hu⟩ := card_eq_one.1 (le_antisymm (show (imageSimplex P g {a}).card ≤ 1 by omega)
    (nonempty_of_mem_faces (mem_faces.2 (by rw [hl]; rfl))).card_pos)
  have haA : ({a} : Finset ℕ) ∈ A.faces := mem_faces.2 (by rw [ha]; rfl)
  have h0 : ∀ l, l ≠ u → g a l = 0 := fun l hl =>
    H.apply_eq_zero haA (mem_singleton_self a) (hu ▸ fun h => hl (mem_singleton.1 h))
  rw [hu] at hl
  have hga : g a = Pi.single u 1 := by
    funext l
    rcases eq_or_ne l u with rfl | hlu
    · have hp := H.mem_points (i := a) haA
      rw [Pi.single_eq_same, ← hp.2.2.2, sum_eq_single_of_mem l
        (subset_vertexFinset (mem_faces.2 (by rw [hl]; rfl)) (mem_singleton_self l))
        fun b _ hb => h0 b hb]
    · rw [h0 l hlu, Pi.single_eq_of_ne hlu]
  refine ⟨u, hl, ?_, hga⟩
  have hd : frameDet {u} (card_singleton u)
      (fun j => g (({a} : Finset ℕ).orderEmbOfFin (card_singleton a) j)) = 1 := by
    simp [frameDet, hga]
  have key := H.orient_pos {a} {u} 1 (card_singleton a) (card_singleton u)
    ⟨x, ha, by simp [hx, add_comm]⟩ ⟨x, hl, by simp [hx, add_comm]⟩
    (fun j l hl => by simpa using h0 l (by simpa using hl)) (by rw [hd]; exact one_ne_zero)
  rw [hd] at key
  rcases Int.units_eq_one_or (A.orient {a}) with e1 | e1 <;>
    rcases Int.units_eq_one_or (P.orient {u}) with e2 | e2 <;>
    simp_all <;> linarith

/-- Over a vertex of index zero there is one. -/
theorem exists_vertex_over (H : IsLinearChart A P g h) {x : Σ i, L i} (hx : (x.1 : ℕ) = c) {u : ℕ}
    (hu : P.label {u} = some x) : ∃ a, A.label {a} = some x ∧ g a = Pi.single u 1 := by
  obtain ⟨r, hr, hrc, hru⟩ := H.exists_imageSimplex_eq hu
  obtain ⟨a, rfl⟩ := card_eq_one.1 (hrc.trans (card_singleton u))
  obtain ⟨u', -, -, hu'⟩ := exists_point_eq_single H hx hr
  refine ⟨a, hr, ?_⟩
  have : u' ∈ imageSimplex P g {a} := by
    by_contra h0
    have := H.apply_eq_zero (mem_faces.2 (by rw [hr]; rfl)) (mem_singleton_self a) h0
    rw [hu', Pi.single_eq_same] at this
    exact one_ne_zero this
  rw [hru, mem_singleton] at this
  rw [hu', this]

/-- A vertex that is seen from the vertex `u` belongs to the simplices it spans. -/
theorem mem_imageSimplex (H : IsLinearChart A P g h) {s : Finset ℕ} (hs : s ∈ A.faces) {v u : ℕ}
    (hv : v ∈ s) (hu : g v u ≠ 0) : u ∈ imageSimplex P g s := by
  by_contra h0
  exact hu (H.apply_eq_zero hs hv h0)

/-- The closed star of a vertex is a cone if its vertices lie in the open star of the vertex
below. -/
theorem label_erase (H : IsLinearChart A P g h) {p u : ℕ} (hp : g p = Pi.single u 1)
    {s : Finset ℕ} (hs : s ∈ A.faces) (hpos : ∀ v ∈ s, 0 < g v u) (hps : p ∈ s) (hne : s ≠ {p}) :
    A.label (s.erase p) = A.label s := by
  have hn : (s.erase p).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, erase_eq_empty_iff, not_or]
    exact ⟨(nonempty_of_mem_faces hs).ne_empty, hne⟩
  have ht := A.isSome_of_subset hs (erase_subset p s) hn
  have him : imageSimplex P g (s.erase p) = imageSimplex P g s := by
    refine subset_antisymm (biUnion_subset_biUnion_of_subset_left _ (erase_subset p s))
      fun l hl => ?_
    obtain ⟨i, hi, hil⟩ := mem_biUnion.1 hl
    rcases eq_or_ne i p with rfl | hip
    · obtain rfl : l = u := by
        by_contra hlu
        exact (mem_support.1 hil).2 (by rw [hp, Pi.single_eq_of_ne hlu])
      obtain ⟨v, hv⟩ := hn
      exact mem_imageSimplex H ht hv (hpos v (mem_of_mem_erase hv)).ne'
    · exact mem_biUnion.2 ⟨i, mem_erase.2 ⟨hip, hi⟩, hil⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ht
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hs
  rw [hy, hz, ← H.label_imageSimplex hy, ← H.label_imageSimplex hz, him]

end Points

variable {n : ℕ} {E : DefectTQFT.DefectData.{u} (n + 1)} {M M' N N' S S' L : DefectObj E}

/-- No vertex of an object is a point. -/
theorem label_ne_point (S : DefectObj E) (t : Finset ℕ) (x : E.Label 0) :
    S.complex.label t ≠ some ⟨0, x⟩ := fun h => by
  have h1 := S.complex.card_le h
  have h2 := (nonempty_of_mem_faces (mem_faces.2 (by rw [h]; rfl) : t ∈ S.complex.faces)).card_pos
  rw [show ((⟨0, x⟩ : Σ i, E.Label i).1 : ℕ) = 0 from rfl] at h1
  omega

/-- The vertices of a subdivided end do not see the vertices outside that end. -/
theorem apply_eq_zero_of_isAlong {P A : StratifiedComplex E.Label 0} {C : Iso A P}
    {g : ℕ → ℕ → ℝ} (H : IsLinearChart A P g C.toHomeomorph) {m m' : ℕ → ℕ}
    (hm' : Marks M'.complex A m') {f : M'.complex.Space → M.complex.Space}
    (h : IsAlong C m' m f) {u : ℕ} (hu : u ∉ m '' M.complex.vertices) {v : ℕ}
    (hv : v ∈ M'.complex.vertices) : g (m' v) u = 0 := by
  obtain ⟨z, hz⟩ := exists_support_eq (P := M'.complex) (s := {v}) hv
  obtain ⟨y, hy⟩ := hm'.exists_point z
  have hmv : {m' v} ∈ A.faces := image_singleton m' v ▸ hm'.image_mem {v} hv
  have hys : A.support y.1 ⊆ {m' v} := fun i hi => by
    rw [← ne_zero_iff_mem_support, hy, markPoint] at hi
    obtain ⟨w, hw, hw0⟩ := exists_ne_zero_of_sum_ne_zero hi
    have := (ne_zero_iff_mem_support z w).1 hw0
    rw [hz, mem_singleton] at this
    rw [mem_singleton, ← this, (mem_filter.1 hw).2]
  have h1 := sum_eq_one A y (subset_vertexFinset hmv) hys
  have h2 := congrFun ((H.eval y).symm.trans (h z y hy)) u
  rw [evalAt_eq_sum A g y (subset_vertexFinset hmv) hys, sum_singleton] at h2
  rw [sum_singleton] at h1
  rw [h1, one_smul] at h2
  rw [h2, markPoint, sum_eq_zero]
  intro w hw
  obtain ⟨hwM, rfl⟩ := mem_filter.1 hw
  exact absurd ⟨w, mem_vertexFinset.1 hwM, rfl⟩ hu

/-- The stars of the points of a fine subdivision. -/
theorem IsSubdivision.exists_star {P' : DefectBordism M' N'} {P : DefectBordism M N}
    {A : StratifiedComplex E.Label 0} {C : Iso A P.complex} {g : ℕ → ℕ → ℝ}
    {a : Iso M'.complex M.complex} {b : Iso N'.complex N.complex}
    (hP : IsSubdivision P' P C g a b)
    (hg : ∀ s ∈ A.faces, ∀ a ∈ s, ∀ u, g a = Pi.single u 1 → ∀ v ∈ s, 0 < g v u) {p : ℕ}
    {x : E.Label 0} (hp : A.label {p} = some ⟨0, x⟩) :
    ∃ (L : DefectObj E) (T : DefectBordism (DefectObj.empty E) L) (R : _),
      IsPointBall T x (A.orient {p}) ∧ IsInsertion P' T id R ∧ IsStar T A p ∧
      ∀ (S : DefectObj E) (B : DefectBordism (DefectObj.empty E) S), Sub B.complex A →
        T.complex.faces ⊆ B.complex.faces →
        Disjoint T.complex.vertices (B.outMap '' S.complex.vertices) →
        ∃ R, IsInsertion B T id R := by
  obtain ⟨u, hu, -, hpu⟩ := exists_point_eq_single hP.isLinearChart rfl hp
  obtain rfl := hP.complex_eq
  obtain ⟨L, T, hT, hstar, hins⟩ := FurtherTheory.exists_star P' hp fun s hs hps hne =>
    label_erase hP.isLinearChart hpu hs (hg s hs p hps u hpu) hps hne
  have hpos : ∀ v ∈ T.complex.vertices, 0 < g v u := fun v hv => by
    have h := ((hstar.mem_faces_iff _).1 hv).2
    exact hg _ h p (mem_insert_self _ _) u hpu v (mem_insert_of_mem (mem_singleton_self v))
  obtain ⟨R, hR⟩ := hins P' (Sub.refl _) (fun s hs => ((hstar.mem_faces_iff s).1 hs).1)
    (Set.disjoint_left.2 fun v hv ⟨w, hw, hwv⟩ => (hpos v hv).ne' (hwv ▸
      apply_eq_zero_of_isAlong hP.isLinearChart (marks_in P'.hasEnds) hP.isAlong_in
        (fun ⟨t, ht, htu⟩ => label_ne_point M {t} x
          (by rw [← P.label_in _ ht, image_singleton, htu, hu])) hw))
    (Set.disjoint_left.2 fun v hv ⟨w, hw, hwv⟩ => (hpos v hv).ne' (hwv ▸
      apply_eq_zero_of_isAlong hP.isLinearChart (marks_out P'.hasEnds) hP.isAlong_out
        (fun ⟨t, ht, htu⟩ => label_ne_point N {t} x
          (by rw [← P.label_out _ ht, image_singleton, htu, hu])) hw))
  refine ⟨L, T, R, hT, hR, hstar, fun S B hB hTB hd => hins B hB hTB ?_ hd⟩
  exact Set.disjoint_left.2 fun _ _ ⟨_, hw, _⟩ => nomatch (show false = true from hw)

end FurtherTheory
