/-
The integral over the triangulated Fermat surface as a signed sum over the triangles.
-/
import Canon.Lemmas.CassonGordon.CyclicSurface.Degree
import Canon.Lemmas.SingularHomology.AffineRelative

/-!
# The integral over the Fermat surface as a value on a cycle

Every triangle of the surface is a singular simplex, affine in the order of the colours. The value
of a cocycle of degree two at a triangle is the number of the triangle in the data that define the
integral (`Knot.CassonGordon.CyclicSurface.totalDegree`), up to numbers on its edges, which cancel
in the signed sum.

## Main definitions

* `Published3.Links.CyclicSurface.affineIn`: the affine singular simplices of a triangle.

## Main results

* `Published3.Links.CyclicSurface.apply_triangleSimplex`: the value of a cocycle at a triangle.
* `Published3.Links.CyclicSurface.exists_sum_eq_signedSum`: the signed sum of the numbers of a class
  is that of the values of a cocycle of the class at the triangles.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set
open Knot.CassonGordon Knot.CassonGordon.CyclicSurface

noncomputable section

namespace Published3.Links.CyclicSurface

variable {N : ℕ}

/-- The parametrisation of a triangle, as a continuous map. -/
def pointMap (t : Triangle N) : C(stdSimplex ℝ (Fin 3), CyclicSurface N) where
  toFun := point t
  continuous_toFun := continuous_point.comp continuous_sigmaMk

/-- **The affine singular simplex** with the vertices `w` in the triangle `t`. -/
def affineIn (t : Triangle N) {n : ℕ} (w : Fin (n + 1) → stdSimplex ℝ (Fin 3)) :
    (TopCat.toSSet.obj (TopCat.of (CyclicSurface N))) _⦋n⦌ :=
  SingularSimplex.ofMap ((pointMap t).comp (affineSimplex (convex_stdSimplex ℝ (Fin 3)) w))

/-- The faces of an affine singular simplex. -/
theorem δ_affineIn (t : Triangle N) {n : ℕ} (w : Fin (n + 2) → stdSimplex ℝ (Fin 3))
    (i : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of (CyclicSurface N))).δ i (affineIn t w) =
      affineIn t (w ∘ i.succAbove) := by
  rw [affineIn, affineIn, SingularSimplex.δ_ofMap, ContinuousMap.comp_assoc,
    ← affineSimplex_comp_stdFace]
  rfl

/-- The points of an affine singular simplex. -/
theorem toMap_affineIn (t : Triangle N) {n : ℕ} (w : Fin (n + 1) → stdSimplex ℝ (Fin 3))
    (l : stdSimplex ℝ (Fin (n + 1))) :
    SingularSimplex.toMap (affineIn t w) l =
      point t (affineSimplex (convex_stdSimplex ℝ (Fin 3)) w l) := by
  rw [affineIn, SingularSimplex.toMap_ofMap]
  rfl

/-- An affine simplex lies in the star of a vertex when its vertices do. -/
theorem toMap_affineIn_mem_star {t : Triangle N} {n : ℕ} {w : Fin (n + 1) → stdSimplex ℝ (Fin 3)}
    {k : Fin 3} (hw : ∀ i, 0 < (w i).1 k) (l : stdSimplex ℝ (Fin (n + 1))) :
    SingularSimplex.toMap (affineIn t w) l ∈ star k (t.vertex k) := by
  rw [toMap_affineIn, point_mem_star]
  exact ⟨rfl, affineSimplex_mem_of_convex (convex_stdSimplex ℝ (Fin 3)) w
    (convex_halfSpace_gt (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).isLinear 0) hw l⟩

/-- An affine simplex with vertices on one face depends on the vertices of this face only. -/
theorem affineIn_congr {t t' : Triangle N} {K : Finset (Fin 3)}
    (h : ∀ k ∈ K, t.vertex k = t'.vertex k) {n : ℕ} {w : Fin (n + 1) → stdSimplex ℝ (Fin 3)}
    (hw : ∀ i, ∀ k ∉ K, (w i).1 k = 0) : affineIn t w = affineIn t' w := by
  refine SingularSimplex.ext_toMap fun l => ?_
  rw [toMap_affineIn, toMap_affineIn]
  refine Subtype.ext (funext fun k => funext fun x => ?_)
  rw [point_apply, point_apply]
  by_cases hk : k ∈ K
  · rw [h k hk]
  · have h0 : (affineSimplex (convex_stdSimplex ℝ (Fin 3)) w l).1 k = 0 := by
      rw [affineSimplex_apply_coe]
      simp [hw _ k hk]
    simp [h0]

/-- The centre of the face of the standard triangle on the colours `K`. -/
def centre (K : Finset (Fin 3)) (hK : K.Nonempty) : stdSimplex ℝ (Fin 3) :=
  ⟨fun k => if k ∈ K then (K.card : ℝ)⁻¹ else 0,
    fun k => by simp only; split_ifs <;> positivity,
    by simp [Finset.sum_ite_mem, hK.card_ne_zero]⟩

/-- The centre of a face has positive weights on its colours. -/
theorem centre_pos {K : Finset (Fin 3)} (hK : K.Nonempty) {k : Fin 3} (hk : k ∈ K) :
    0 < (centre K hK).1 k := by
  have := hK.card_pos
  simp only [centre, hk, if_true]
  positivity

/-- The centre of a face has no weight on the other colours. -/
theorem centre_eq_zero {K : Finset (Fin 3)} (hK : K.Nonempty) {k : Fin 3} (hk : k ∉ K) :
    (centre K hK).1 k = 0 := by
  simp [centre, hk]

/-- The coboundary of a cochain of degree zero on a segment of a triangle. -/
theorem coboundary_zero_affineIn (t : Triangle N) (h : singularCochain (CyclicSurface N) ℚ 0)
    (p q : stdSimplex ℝ (Fin 3)) :
    singularCoboundary ℚ (CyclicSurface N) ℚ 0 h (affineIn t ![p, q]) =
      h (affineIn t ![q]) - h (affineIn t ![p]) := by
  have h0 : ![p, q] ∘ Fin.succAbove 0 = ![q] := funext fun i => by fin_cases i; rfl
  have h1 : ![p, q] ∘ Fin.succAbove 1 = ![p] := funext fun i => by fin_cases i; rfl
  rw [singularCoboundary_zero_apply, δ_affineIn, δ_affineIn, h0, h1]

/-- The coboundary of a cochain of degree one on an affine triangle. -/
theorem coboundary_one_affineIn (t : Triangle N) (f : singularCochain (CyclicSurface N) ℚ 1)
    (p q r : stdSimplex ℝ (Fin 3)) :
    singularCoboundary ℚ (CyclicSurface N) ℚ 1 f (affineIn t ![p, q, r]) =
      f (affineIn t ![q, r]) - f (affineIn t ![p, r]) + f (affineIn t ![p, q]) := by
  have h0 : ![p, q, r] ∘ Fin.succAbove 0 = ![q, r] := funext fun i => by fin_cases i <;> rfl
  have h1 : ![p, q, r] ∘ Fin.succAbove 1 = ![p, r] := funext fun i => by fin_cases i <;> rfl
  have h2 : ![p, q, r] ∘ Fin.succAbove 2 = ![p, q] := funext fun i => by fin_cases i <;> rfl
  rw [singularCoboundary_one_apply, δ_affineIn, δ_affineIn, δ_affineIn, h0, h1, h2]

/-- The coboundary of a cochain of degree two on an affine tetrahedron. -/
theorem coboundary_two_affineIn (t : Triangle N) (φ : singularCochain (CyclicSurface N) ℚ 2)
    (p q r s : stdSimplex ℝ (Fin 3)) :
    singularCoboundary ℚ (CyclicSurface N) ℚ 2 φ (affineIn t ![p, q, r, s]) =
      φ (affineIn t ![q, r, s]) - φ (affineIn t ![p, r, s]) + φ (affineIn t ![p, q, s]) -
        φ (affineIn t ![p, q, r]) := by
  have h0 : ![p, q, r, s] ∘ Fin.succAbove 0 = ![q, r, s] := funext fun i => by fin_cases i <;> rfl
  have h1 : ![p, q, r, s] ∘ Fin.succAbove 1 = ![p, r, s] := funext fun i => by fin_cases i <;> rfl
  have h2 : ![p, q, r, s] ∘ Fin.succAbove 2 = ![p, q, s] := funext fun i => by fin_cases i <;> rfl
  have h3 : ![p, q, r, s] ∘ Fin.succAbove 3 = ![p, q, r] := funext fun i => by fin_cases i <;> rfl
  rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_four, δ_affineIn, δ_affineIn, δ_affineIn,
    δ_affineIn, h0, h1, h2, h3]
  simp
  ring

/-- The vertex of the standard triangle of the colour `k`. -/
abbrev corner (k : Fin 3) : stdSimplex ℝ (Fin 3) := centre {k} (Finset.singleton_nonempty k)

/-- The midpoint of the edge of the standard triangle of kind `k`. -/
abbrev edgeCentre (k : Fin 3) : stdSimplex ℝ (Fin 3) :=
  centre {fstColour k, sndColour k} (Finset.insert_nonempty _ _)

/-- The barycentre of the standard triangle. -/
abbrev barycentre : stdSimplex ℝ (Fin 3) := centre Finset.univ Finset.univ_nonempty

/-- A triangle of the surface as a singular simplex, in the order of the colours. -/
abbrev triangleSimplex (t : Triangle N) : (TopCat.toSSet.obj (TopCat.of (CyclicSurface N))) _⦋2⦌ :=
  affineIn t ![corner 0, corner 1, corner 2]

/-- The contribution of the edge of kind `k` to the value of a cocycle at a triangle. -/
def edgePart (φ : singularCochain (CyclicSurface N) ℚ 2)
    (f : Fin 3 → singularCochain (CyclicSurface N) ℚ 1)
    (h : Fin 3 → singularCochain (CyclicSurface N) ℚ 0) (k : Fin 3) (t : Triangle N) : ℚ :=
  f (fstColour k) (affineIn t ![corner (fstColour k), edgeCentre k]) +
    f (sndColour k) (affineIn t ![edgeCentre k, corner (sndColour k)]) -
    φ (affineIn t ![corner (fstColour k), edgeCentre k, corner (sndColour k)]) -
    h k (affineIn t ![edgeCentre k])

/-- The contribution of an edge depends on its vertices only. -/
theorem edgePart_congr (φ : singularCochain (CyclicSurface N) ℚ 2)
    (f : Fin 3 → singularCochain (CyclicSurface N) ℚ 1)
    (h : Fin 3 → singularCochain (CyclicSurface N) ℚ 0) {k : Fin 3} {t t' : Triangle N}
    (h₁ : t.vertex (fstColour k) = t'.vertex (fstColour k))
    (h₂ : t.vertex (sndColour k) = t'.vertex (sndColour k)) :
    edgePart φ f h k t = edgePart φ f h k t' := by
  have hK : ∀ i ∈ ({fstColour k, sndColour k} : Finset (Fin 3)), t.vertex i = t'.vertex i := by
    simp [h₁, h₂]
  have hp : ∀ i ∉ ({fstColour k, sndColour k} : Finset (Fin 3)),
      (corner (fstColour k)).1 i = 0 ∧ (edgeCentre k).1 i = 0 ∧ (corner (sndColour k)).1 i = 0 :=
    fun i hi => ⟨centre_eq_zero _ fun h => hi (by simp_all), centre_eq_zero _ hi,
      centre_eq_zero _ fun h => hi (by simp_all)⟩
  rw [edgePart, edgePart, affineIn_congr hK (w := ![corner (fstColour k), edgeCentre k]),
    affineIn_congr hK (w := ![edgeCentre k, corner (sndColour k)]),
    affineIn_congr hK (w := ![corner (fstColour k), edgeCentre k, corner (sndColour k)]),
    affineIn_congr hK (w := ![edgeCentre k])]
  all_goals
    intro j i hi
    obtain ⟨a, b, c⟩ := hp i hi
    fin_cases j <;> assumption

variable [NeZero N] [Fact (1 < N)]

/-- **The value of a cocycle at a triangle** is the number of the triangle, up to the contributions
of its edges. -/
theorem apply_triangleSimplex {φ : singularCochain (CyclicSurface N) ℚ 2}
    {f : Fin 3 → singularCochain (CyclicSurface N) ℚ 1}
    {h : Fin 3 → singularCochain (CyclicSurface N) ℚ 0} {τ : Triangle N → ℚ}
    (hφ : singularCoboundary ℚ (CyclicSurface N) ℚ 2 φ = 0)
    (h1 : ∀ k, IsVanishingOn (φ - singularCoboundary ℚ (CyclicSurface N) ℚ 1 (f k)) (colourSet k))
    (h2 : ∀ k, IsVanishingOn (f (fstColour k) - f (sndColour k) -
      singularCoboundary ℚ (CyclicSurface N) ℚ 0 (h k)) (edgeSet k))
    (h3 : IsVanishingOn (h 0 + h 1 - h 2 - triangleCochain τ) tripleSet) (t : Triangle N) :
    φ (triangleSimplex t) =
      τ t + (edgePart φ f h 0 t + edgePart φ f h 1 t - edgePart φ f h 2 t) := by
  have hcoc : ∀ p q r s, φ (affineIn t ![q, r, s]) - φ (affineIn t ![p, r, s]) +
      φ (affineIn t ![p, q, s]) - φ (affineIn t ![p, q, r]) = 0 := fun p q r s => by
    rw [← coboundary_two_affineIn, hφ, Pi.zero_apply]
  -- the primitives on the stars of the colours
  have hf : ∀ k {p q r : stdSimplex ℝ (Fin 3)}, 0 < p.1 k → 0 < q.1 k → 0 < r.1 k →
      φ (affineIn t ![p, q, r]) = f k (affineIn t ![q, r]) - f k (affineIn t ![p, r]) +
        f k (affineIn t ![p, q]) := fun k p q r hp hq hr => by
    rw [← coboundary_one_affineIn]
    refine sub_eq_zero.1 (h1 k _ fun l => mem_iUnion.2 ⟨_, toMap_affineIn_mem_star (fun i => ?_) l⟩)
    fin_cases i <;> assumption
  -- their differences on the stars of the edges
  have hh : ∀ k {p q : stdSimplex ℝ (Fin 3)}, 0 < p.1 (fstColour k) → 0 < p.1 (sndColour k) →
      0 < q.1 (fstColour k) → 0 < q.1 (sndColour k) →
      f (fstColour k) (affineIn t ![p, q]) - f (sndColour k) (affineIn t ![p, q]) =
        h k (affineIn t ![q]) - h k (affineIn t ![p]) := fun k p q hp hp' hq hq' => by
    rw [← coboundary_zero_affineIn]
    refine sub_eq_zero.1 (h2 k _ fun l =>
      ⟨mem_iUnion.2 ⟨_, toMap_affineIn_mem_star (fun i => ?_) l⟩,
        mem_iUnion.2 ⟨_, toMap_affineIn_mem_star (fun i => ?_) l⟩⟩)
    all_goals fin_cases i <;> assumption
  have hb : ∀ k, 0 < barycentre.1 k := fun k => centre_pos _ (Finset.mem_univ k)
  have he : ∀ k, φ (affineIn t ![barycentre, corner (fstColour k), corner (sndColour k)]) =
      edgePart φ f h k t + f (fstColour k) (affineIn t ![barycentre, corner (fstColour k)]) -
        f (sndColour k) (affineIn t ![barycentre, corner (sndColour k)]) +
          h k (affineIn t ![barycentre]) := fun k => by
    have hm₁ : 0 < (edgeCentre k).1 (fstColour k) := centre_pos _ (by simp)
    have hm₂ : 0 < (edgeCentre k).1 (sndColour k) := centre_pos _ (by simp)
    have hc : ∀ i, 0 < (corner i).1 i := fun i => centre_pos _ (by simp)
    rw [edgePart]
    linarith [hcoc barycentre (corner (fstColour k)) (edgeCentre k) (corner (sndColour k)),
      hf (fstColour k) (hb _) (hc _) hm₁, hf (sndColour k) (hb _) hm₂ (hc _),
      hh k (hb _) (hb _) hm₁ hm₂]
  have hτ : h 0 (affineIn t ![barycentre]) + h 1 (affineIn t ![barycentre]) -
      h 2 (affineIn t ![barycentre]) = τ t := by
    have hs : ∀ k l, SingularSimplex.toMap (affineIn t ![barycentre]) l ∈ star k (t.vertex k) :=
      fun k => toMap_affineIn_mem_star fun i => by fin_cases i; exact hb k
    have hv : affineIn t ![barycentre] =
        SingularSimplex.vertexAt (SingularSimplex.toMap (affineIn t ![barycentre]) default) :=
      SingularSimplex.ext_toMap fun l => by
        rw [SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap, Subsingleton.elim l default]
        rfl
    have h3' := h3 (affineIn t ![barycentre]) fun l =>
      ⟨⟨mem_iUnion.2 ⟨_, hs 0 l⟩, mem_iUnion.2 ⟨_, hs 1 l⟩⟩, mem_iUnion.2 ⟨_, hs 2 l⟩⟩
    rw [Pi.sub_apply, sub_eq_zero] at h3'
    refine h3'.trans ?_
    rw [hv, triangleCochain]
    exact pieceCochain_apply pairwise_disjoint_triangleStar τ
      (mem_iInter₂.2 fun k _ => hs k default)
  have h0 := he 0
  have h1' := he 1
  have h2' := he 2
  simp only [fstColour, sndColour, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h0 h1' h2'
  linarith [hcoc barycentre (corner 0) (corner 1) (corner 2)]

/-- **The integral is a signed sum over the triangles**: a class of degree two with given numbers on
the triangles has a cocycle whose values at the triangles have the same signed sum. -/
theorem exists_sum_eq_signedSum {x : singularCohomologyB ℚ (CyclicSurface N) ℚ 2}
    {τ : Triangle N → ℚ} (hx : HasTriangleData x τ) :
    ∃ φ : singularCocyclesB ℚ (CyclicSurface N) ℚ 2, Submodule.Quotient.mk φ = x ∧
      ∑ t, triangleSign t * φ.1 (triangleSimplex t) = signedSum τ := by
  obtain ⟨φ, f, h, hx, h1, h2, h3⟩ := hx
  refine ⟨φ, hx, ?_⟩
  choose s hs₁ hs₂ using exists_vertex_eq (N := N)
  let E : EdgeData N := fun k a b => edgePart φ.1 f h k (s k (a, b))
  have hE : ∀ k t, edgePart φ.1 f h k t = E k (t.vertex (fstColour k)) (t.vertex (sndColour k)) :=
    fun k t => edgePart_congr φ.1 f h (hs₁ k (_, _)).symm (hs₂ k (_, _)).symm
  have hv : (fun t => φ.1 (triangleSimplex t)) = τ + fromEdges E := funext fun t => by
    rw [apply_triangleSimplex (mem_singularCocycles_iff.1 φ.2) h1 h2 h3, hE, hE, hE]
    rfl
  calc ∑ t, triangleSign t * φ.1 (triangleSimplex t)
      = signedSum fun t => φ.1 (triangleSimplex t) := rfl
    _ = signedSum τ := by rw [hv, map_add, signedSum_fromEdges, add_zero]

end Published3.Links.CyclicSurface
