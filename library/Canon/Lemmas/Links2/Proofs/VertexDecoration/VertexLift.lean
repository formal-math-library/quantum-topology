/-
Lifts of the vertices of a developed triangulation and decorations by vectors.
-/
import Canon.Lemmas.Links2.VertexDecoration.ShapeParameter
import Canon.Lemmas.NormalSurface.Gluing.CoordinateVectors
import Canon.Lemmas.SpineCalculus.OneLoop.VertexLift
import Canon.Published2.VertexDecoration

/-!
# Lifts of vertices and decorations by vectors

The proofs about the one-loop invariant use lifts of the ideal vertices of a developed
triangulation to `ℂ²`, `SpineCalculus.OneLoop.VertexLift`.  They are the official decorations of
the gluing by vectors, `Published2.VertexDecoration`, in which the two matrices of every face,
one for each direction, are inverse to each other.  The two matrices of a face in any decoration
are inverse up to sign, so this is a choice of signs only.  The lifts and the decorations have the
same shapes.

## Main results

* `Published2.Links.VertexDecoration.vertexLiftEquiv`: lifts are decorations with inverse matrices.
* `Published2.Links.VertexDecoration.transition_partner`: in any decoration the two matrices of a
  face are inverse up to sign.
* `Published2.Links.VertexDecoration.hasShape_iff`: the shapes agree.
-/

open Matrix TuraevViro SpineCalculus SpineCalculus.OneLoop
open scoped MatrixGroups

namespace Published2.Links.VertexDecoration

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {g : TetrahedralGluing T.Tet}

/-- The determinant of two vectors in the proofs is that of the matrix with these rows. -/
theorem det_eq_brk (u v : Fin 2 → ℂ) : (of ![u, v]).det = brk u v := by
  rw [det_fin_two, brk]
  rfl

/-- A side of a tetrahedron has the same neighbour and the same map of the vertices in both. -/
theorem partner_eq (h : T.HasSamePairings g) (s : T.Tet × Fin 4) :
    g.partner s = T.neighbourSide s.1 s.2 ∧ g.vertexMap s = T.gluingPerm s.1 s.2 := by
  obtain ⟨⟨f, _ | _⟩, rfl⟩ := T.side.surjective s
  · rw [T.neighbourSide_side_false, T.gluingPerm_side_false]
    exact h f
  · rw [T.neighbourSide_side_true, T.gluingPerm_side_true, ← (h f).1, g.partner_partner,
      g.vertexMap_partner, (h f).2]
    exact ⟨rfl, rfl⟩

/-- Lifts with the same vectors and the same matrices are equal. -/
theorem vertexLift_ext {V V' : VertexLift T} (hv : V.vec = V'.vec) (hm : V.mat = V'.mat) :
    V = V' := by
  cases V
  cases V'
  cases hv
  cases hm
  rfl

/-- Decorations with the same vectors and the same matrices are equal. -/
theorem decoration_ext {d d' : VertexDecoration g} (hv : d.vector = d'.vector)
    (hm : d.transition = d'.transition) : d = d' := by
  cases d
  cases d'
  cases hv
  cases hm
  rfl

/-- The official decoration of a lift of the vertices. -/
def toDecoration (h : T.HasSamePairings g) (V : VertexLift T) : VertexDecoration g where
  vector := V.vec
  transition s := V.sideMat s.1 s.2
  transition_mulVec s i hi := by
    rw [(partner_eq h s).1, (partner_eq h s).2]
    exact (V.sideMat_vec hi).imp Eq.symm fun e => by rw [e, neg_neg]
  det_ne_zero t i j hij := by
    rw [det_eq_brk]
    exact V.brk_ne_zero t i j hij

/-- **Lifts of the vertices** are the official decorations in which the two matrices of every face
are inverse to each other: a lift lists the matrix of each face for one of the directions. -/
def vertexLiftEquiv (h : T.HasSamePairings g) : VertexLift T ≃
    {d : VertexDecoration g // ∀ s, d.transition (g.partner s) = (d.transition s)⁻¹} where
  toFun V := ⟨toDecoration h V, fun s => by
    obtain ⟨⟨f, _ | _⟩, rfl⟩ := T.side.surjective s
    · rw [(h f).1]
      exact (V.sideMat_side_true f).trans (congrArg _ (V.sideMat_side_false f).symm)
    · rw [← (h f).1, g.partner_partner, (h f).1]
      exact (V.sideMat_side_false f).trans
        ((inv_inv _).symm.trans (congrArg _ (V.sideMat_side_true f).symm))⟩
  invFun d :=
    { vec := d.1.vector
      mat f := d.1.transition (T.side (f, false))
      brk_ne_zero t a b hab := by
        rw [← det_eq_brk]
        exact d.1.det_ne_zero t a b hab
      mat_vec f b hb := by
        have := d.1.transition_mulVec (T.side (f, false)) b hb
        rwa [(h f).1, (h f).2] at this }
  left_inv V := vertexLift_ext rfl (funext V.sideMat_side_false)
  right_inv d := Subtype.ext (decoration_ext rfl (funext fun s => by
    obtain ⟨⟨f, _ | _⟩, rfl⟩ := T.side.surjective s
    · exact VertexLift.sideMat_side_false _ f
    · refine (VertexLift.sideMat_side_true _ f).trans ?_
      rw [← (h f).1]
      exact (d.2 _).symm))

/-- **The two matrices of a face** in any decoration are inverse to each other up to sign. -/
theorem transition_partner {τ : Type*} {g : TetrahedralGluing τ} (d : VertexDecoration g)
    (s : τ × Fin 4) : d.transition (g.partner s) = (d.transition s)⁻¹ ∨
      d.transition (g.partner s) = -(d.transition s)⁻¹ := by
  have hg : ((d.transition s)⁻¹ : SL(2, ℂ)).1 * (d.transition s).1 = 1 :=
    congrArg Subtype.val (inv_mul_cancel (d.transition s))
  have hinv (v : Fin 2 → ℂ) : (d.transition s)⁻¹.1 *ᵥ ((d.transition s).1 *ᵥ v) = v := by
    rw [mulVec_mulVec, hg, one_mulVec]
  have key (i : Fin 4) (hi : i ≠ s.2) :
      (d.transition (g.partner s)).1 *ᵥ d.vector (g.partner s).1 (g.vertexMap s i) =
          (d.transition s)⁻¹.1 *ᵥ d.vector (g.partner s).1 (g.vertexMap s i) ∨
        (d.transition (g.partner s)).1 *ᵥ d.vector (g.partner s).1 (g.vertexMap s i) =
          -((d.transition s)⁻¹.1 *ᵥ d.vector (g.partner s).1 (g.vertexMap s i)) := by
    have h1 := d.transition_mulVec (g.partner s) (g.vertexMap s i) fun h =>
      hi ((g.vertexMap s).injective (h.trans (g.vertexMap_self s).symm))
    rw [g.partner_partner, g.vertexMap_partner,
      show (g.vertexMap s)⁻¹ (g.vertexMap s i) = i from (g.vertexMap s).symm_apply_apply i] at h1
    have h2 : (d.transition s)⁻¹.1 *ᵥ d.vector (g.partner s).1 (g.vertexMap s i) =
        d.vector s.1 i ∨ (d.transition s)⁻¹.1 *ᵥ d.vector (g.partner s).1 (g.vertexMap s i) =
          -d.vector s.1 i := by
      rcases d.transition_mulVec s i hi with h | h
      · exact .inl (by rw [← h, hinv])
      · exact .inr (by rw [← neg_eq_iff_eq_neg.2 h, mulVec_neg, hinv])
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2]
    · exact .inl rfl
    · exact .inr (neg_neg _).symm
    · exact .inr rfl
    · exact .inl rfl
  obtain ⟨i, j, hij, hi, hj⟩ : ∃ i j : Fin 4, i ≠ j ∧ i ≠ s.2 ∧ j ≠ s.2 := by
    generalize s.2 = k
    revert k
    decide
  exact Published2.VertexDecoration.eq_or_eq_neg_of_mulVec (key i hi) (key j hj)
    (d.det_ne_zero _ _ _ ((g.vertexMap s).injective.ne hij))

/-- **The shapes** of a lift of the vertices are those of its official decoration. -/
theorem hasShape_iff (h : T.HasSamePairings g) (V : VertexLift T) (z : T.Tet → ℂ) :
    V.HasShape z ↔ (vertexLiftEquiv h V).1.HasShapes z := by
  refine forall_congr' fun t => ?_
  have hd := fun i j hij => V.brk_ne_zero t i j hij
  have hp : brk (V.vec t 0) (V.vec t 1) * brk (V.vec t 2) (V.vec t 3) -
      brk (V.vec t 0) (V.vec t 2) * brk (V.vec t 1) (V.vec t 3) +
      brk (V.vec t 0) (V.vec t 3) * brk (V.vec t 1) (V.vec t 2) = 0 := by
    simp only [brk]
    ring
  have hs : Hyperbolic.shapeParameter ((vertexLiftEquiv h V).1.point t) =
      brk (V.vec t 0) (V.vec t 2) * brk (V.vec t 1) (V.vec t 3) /
        (brk (V.vec t 0) (V.vec t 3) * brk (V.vec t 1) (V.vec t 2)) := by
    simp only [← det_eq_brk]
    exact Published2.VertexDecoration.shapeParameter_eq_div _
      ((vertexLiftEquiv h V).1.vector_ne_zero t)
  rw [hs, div_eq_iff (mul_ne_zero (hd 0 3 (by decide)) (hd 1 2 (by decide)))]
  have h1 : V.pairProd t 1 = -(brk (V.vec t 0) (V.vec t 2) * brk (V.vec t 1) (V.vec t 3)) := by
    rw [← mul_neg, ← brk_swap]
    rfl
  constructor
  · intro hz
    have h2 : brk (V.vec t 0) (V.vec t 3) * brk (V.vec t 1) (V.vec t 2) * (1 - z t) =
      brk (V.vec t 0) (V.vec t 1) * brk (V.vec t 2) (V.vec t 3) * -1 := hz 2
    linear_combination h2 - hp
  · intro hz
    refine Fin.cons rfl (Fin.cons ?_ (Fin.cons ?_ fun i => i.elim0))
    · change V.pairProd t 1 * (1 - z t) =
        brk (V.vec t 0) (V.vec t 1) * brk (V.vec t 2) (V.vec t 3) * z t
      rw [h1]
      linear_combination -z t * hp - hz
    · change brk (V.vec t 0) (V.vec t 3) * brk (V.vec t 1) (V.vec t 2) * (1 - z t) =
        brk (V.vec t 0) (V.vec t 1) * brk (V.vec t 2) (V.vec t 3) * -1
      linear_combination hp + hz

end Published2.Links.VertexDecoration
