/-
The closure by discs of a triangulated surface with the opposite orientation.
-/
import Canon.Lemmas.Checks.Triangulation.TopDimension
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.ShortProofs.TuraevViro.Bridge.ClosureUnique
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.PositivePermutation
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.SumOfTriangulation
import Canon.Lemmas.StringNet.Mirror
import Canon.TuraevViro.Extended.TriangulatedBordism

/-!
# The opposite orientation of a triangulated extended surface

A triangulation of an oriented surface with marked boundary circles is one of the surface with the
opposite orientation: the increasing orderings of the triangles that were positive are negative, and
the closure by discs is the mirror image, in which the darts at a vertex follow each other in the
opposite order.

## Main definitions

* `FurtherNotions.MirrorSurface.mirrorClosure`: the mirror image of a closure by discs.
* `FurtherNotions.MirrorSurface.mirrorTriangulation`: the triangulation of the surface with the opposite
  orientation.

## Main results

* `FurtherNotions.MirrorSurface.isPositiveOrdering_neg_iff`: an ordering of a triangle is positive for
  one of the two orientations.
-/

open PreAbstractSimplicialComplex TuraevViro
open scoped Manifold

noncomputable section

namespace FurtherNotions.MirrorSurface

variable {n : ℕ} {ι : Type}

section Closure

variable {K : PreAbstractSimplicialComplex (Fin n)} {P P' : Set (Fin 3 → Fin n)} {v : ι → Fin n}

/-- The sides of a triangle in the opposite direction are the other darts of its sides. -/
theorem swap_side (t : K.OrdTriangle) (b : Bool) (i : Fin 3) :
    (t.side b i).swap = t.side (!b) (1 - i) := by
  cases b <;> fin_cases i <;> rfl

open Classical in
/-- The direction of the sides of a triangle is opposite for two opposite sets of positive
triangles. -/
theorem decide_mem (t : K.OrdTriangle)
    (hP : ∀ t : K.OrdTriangle, ![t.1.1, t.1.2.1, t.1.2.2] ∈ P' ↔ ![t.1.1, t.1.2.1, t.1.2.2] ∉ P) :
    decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P') = !decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P) := by
  rw [decide_eq_decide.2 (hP t), decide_not]

/-- The 2-cell to the right of the next dart at a vertex is the one to the left of the dart. -/
theorem mirror_face_rot (S : DiscClosure K P v) (d : K.Dart) :
    S.face (S.rot d).swap = S.face d :=
  (S.face_eq_iff _ _).2 ⟨1, S.rot.symm_apply_apply d⟩

open Classical in
/-- The mirror image of a closure by discs, for the triangles that are not in `P`: the darts at a
vertex follow each other in the opposite order, and the 2-cell to the left of a dart is the one that
was to its right. -/
def mirrorClosure (S : DiscClosure K P v)
    (hP : ∀ t : K.OrdTriangle, ![t.1.1, t.1.2.1, t.1.2.2] ∈ P' ↔ ![t.1.1, t.1.2.1, t.1.2.2] ∉ P) :
    DiscClosure K P' v where
  rot := S.rot⁻¹
  face d := S.face d.swap
  discBase j := S.rot (S.discBase j)
  vert_surjective := S.vert_surjective
  card_le_three := S.card_le_three
  vert_eq_iff := S.toMap.mirror.vert_eq_iff
  face_eq_iff := S.toMap.mirror.face_eq_iff
  face_side t := by
    rw [decide_mem t hP, ← sub_self (1 : Fin 3), ← swap_side, Dart.swap_swap]
    exact ShortProofs.TuraevViro.face_triangle_side S t 1
  next_side t i := by
    rw [decide_mem t hP]
    have h := S.next_side t (-i)
    set b := decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)
    have h0 : t.side (!b) i = (t.side b (-i + 1)).swap := by
      rw [swap_side, sub_add_cancel_right, neg_neg]
    have h1 : t.side (!b) (i + 1) = (t.side b (-i)).swap := by
      rw [swap_side, sub_neg_eq_add, add_comm]
    rw [h0, h1, ← h]
    exact S.rot.apply_symm_apply _
  face_discBase j := (mirror_face_rot S _).trans (S.face_discBase j)
  vert_discBase j := ((S.vert_eq_iff _ _).2 ⟨1, rfl⟩).symm.trans (S.vert_discBase j)
  disc_vertex_inj d d' j j' hd hd' h := by
    have key : ∀ e : K.Dart, S.face (S.rot⁻¹ e) = S.face e.swap ∧ (S.rot⁻¹ e).1.1 = e.1.1 :=
      fun e => ⟨((S.face_eq_iff e.swap (S.rot⁻¹ e)).2 ⟨1, rfl⟩).symm,
        (S.vert_eq_iff _ _).2 ⟨1, by simp⟩⟩
    exact S.rot⁻¹.injective (S.disc_vertex_inj _ _ j j' ((key d).1.trans hd)
      ((key d').1.trans hd') ((key d).2.trans (h.trans (key d').2.symm)))
  disc_opposite d j hd := S.disc_opposite d.swap j hd

end Closure

section Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {T : TriangulationB M} {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- An ordering is not positive for both orientations: the parametrisation of the open simplex is
determined by the triangulation. -/
theorem not_isPositiveOrdering_neg {s : Fin (d + 1) → Fin T.numVertices}
    (h : T.IsPositiveOrdering o s) : ¬ T.IsPositiveOrdering (-o) s := by
  rintro ⟨_, _, F', hF', hp'⟩
  obtain ⟨_, _, F, hF, hp⟩ := h
  obtain rfl : F = F' := funext fun t => (hF t).trans (hF' t).symm
  obtain ⟨t⟩ := Checks.openSimplex_nonempty d
  exact (hp t).not_neg (hp' t)

/-- **An ordering of a simplex of top dimension is positive for exactly one orientation.** -/
theorem isPositiveOrdering_neg_iff (hT : T.IsSmoothlyOrientable o id d)
    {s : Fin (d + 1) → Fin T.numVertices} (hs : Function.Injective s)
    (hface : Finset.univ.image s ∈ T.faces) :
    T.IsPositiveOrdering (-o) s ↔ ¬ T.IsPositiveOrdering o s := by
  refine ⟨fun h h' => not_isPositiveOrdering_neg h' h, fun h => ?_⟩
  obtain ⟨u, hu, hup⟩ := (hT _ hface).2 (by
    rw [Finset.card_image_of_injective _ hs, Finset.card_univ, Fintype.card_fin])
  obtain ⟨τ, rfl⟩ : ∃ τ : Equiv.Perm (Fin (d + 1)), s = u ∘ τ := by
    have h : ∀ i, ∃ j, u j = s i := fun i => by
      simpa [← hu] using Finset.mem_image_of_mem s (Finset.mem_univ i)
    choose τ hτ using h
    exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.1 fun i j e =>
      hs (by rw [← hτ i, ← hτ j, e])), funext fun i => (hτ i).symm⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1
  exacts [absurd ((hup.comp_perm τ).1 h1) h, (hup.comp_perm τ).2 h1]

/-- A triangulation compatible with an oriented manifold is so for the opposite orientation. -/
theorem isSmoothlyOrientable_neg (hT : T.IsSmoothlyOrientable o id d) :
    T.IsSmoothlyOrientable (-o) id d := fun s hs => ⟨(hT s hs).1, fun hc => by
  obtain ⟨u, hu, hup⟩ := (hT s hs).2 hc
  have h01 : (0 : Fin (d + 1)) ≠ Fin.last d := Fin.last_pos'.ne
  refine ⟨u ∘ Equiv.swap 0 (Fin.last d), ?_, (hup.comp_perm _).2 (Equiv.Perm.sign_swap h01)⟩
  rw [← Finset.image_image, Finset.image_univ_equiv, hu]⟩

end Orientation

section Surface

variable {N : BordismB.ClosedOrientedManifold 1} {reversed : Bool}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N} {p : ι → N.carrier}

/-- The orientation of a surface for the other value of the switch is the opposite one. -/
theorem orientBy_not (reversed : Bool) :
    orientBy (!reversed) S.orientation = -orientBy reversed S.orientation := by
  cases reversed
  · rfl
  · exact (Manifold.Orientation.neg_neg _).symm

/-- The marked vertices and the closure by discs are determined by the triangulation. -/
theorem surfaceTriangulation_ext {T T' : SurfaceTriangulation reversed S p}
    (h : T.triangulation = T'.triangulation) : T = T' := by
  obtain ⟨t, hs, m, hm, c⟩ := T
  obtain ⟨t', hs', m', hm', c'⟩ := T'
  obtain rfl : t = t' := h
  obtain rfl : m = m' := funext fun j =>
    ShortProofs.TuraevViro.vertex_eq_of_simplex_singleton (hm j) (hm' j)
  have := ShortProofs.TuraevViro.subsingleton_discClosure
    (K := t.complex.toPreAbstractSimplicialComplex)
    (P := {s | t.IsPositiveOrdering (orientBy reversed S.orientation) s}) (v := m)
  rw [Subsingleton.elim c c']

/-- An increasing ordering of a triangle is positive for exactly one of the two orientations. -/
theorem mem_positive_iff (T : SurfaceTriangulation reversed S p)
    (t : T.triangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    ![t.1.1, t.1.2.1, t.1.2.2] ∈ {s : Fin 3 → Fin T.triangulation.numVertices |
        T.triangulation.IsPositiveOrdering (orientBy (!reversed) S.orientation) s} ↔
      ![t.1.1, t.1.2.1, t.1.2.2] ∉ {s : Fin 3 → Fin T.triangulation.numVertices |
        T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) s} := by
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, orientBy_not]
  refine isPositiveOrdering_neg_iff T.smooth
    (Fin.strictMono_iff_lt_succ.2 (Fin.forall_fin_two.2 ⟨t.2.1, t.2.2.1⟩)).injective ?_
  convert t.2.2.2 using 1
  ext x
  simp [Fin.exists_fin_succ, eq_comm]

/-- **A triangulation of a surface is one of the surface with the opposite orientation**, closed by
the mirror image of the closure. -/
def mirrorTriangulation (T : SurfaceTriangulation reversed S p) :
    SurfaceTriangulation (!reversed) S p where
  triangulation := T.triangulation
  smooth := by
    rw [orientBy_not]
    exact isSmoothlyOrientable_neg T.smooth
  marked := T.marked
  simplex_marked := T.simplex_marked
  closure := mirrorClosure T.closure (mem_positive_iff T)

end Surface

end FurtherNotions.MirrorSurface
