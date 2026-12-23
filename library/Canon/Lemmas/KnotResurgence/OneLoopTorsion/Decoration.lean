/-
Parallel spinor decorations of ideal triangulations.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Spinor
import Canon.Lemmas.ThreeDIndex.CuspKernel
import Canon.Lemmas.ThreeDIndex.SideFlux

/-!
# Parallel decorations

A decoration gives every vertex of every tetrahedron a spinor in the frame of the tetrahedron,
and every side a transition of `SL(2, ℂ)` to the frame of the neighbour that carries the spinors
at the side, up to sign, to those of the glued vertices.  In the coordinates of the spinors the
truncation triangle at a vertex becomes a Euclidean triangle: its side vectors form a complex
1-cycle on the cusps.

## Main results

* `TuraevViro.GluedTetrahedra.Decoration.sideVec_glue`,
  `TuraevViro.GluedTetrahedra.Decoration.sum_sideVec`: the side vectors form a cycle.
* `TuraevViro.GluedTetrahedra.Decoration.sum_edgeFlux`: the sums over the triangles of the flux
  of edge weights are the scaled gluing row times the relation of the four spinors.
-/

noncomputable section

open Finset Matrix Equiv Hyperbolic Hyperbolic.Spinor
open scoped MatrixGroups

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- Spinors at the vertices of the tetrahedra, in frames of the tetrahedra, and transitions
across the sides under which their squares are parallel. -/
structure Decoration where
  /-- The spinor at a vertex of a tetrahedron. -/
  v : T.Tet → Fin 4 → Fin 2 → ℂ
  /-- The transition from a tetrahedron to its neighbour across a side. -/
  trans : T.Tet → Fin 4 → SL(2, ℂ)
  omega_ne : ∀ t a b, a ≠ b → omega (v t a) (v t b) ≠ 0
  parallel : ∀ t b a, a ≠ b → adjointMatrixHom (trans t b) *ᵥ sqVec (v t a) =
    sqVec (v (T.neighbourSide t b).1 (T.gluingPerm t b a))

namespace Decoration

variable {T} (D : T.Decoration)

/-- The edge of two vertices does not depend on their order. -/
theorem joinEdge_symm (t : T.Tet) (a b : Fin 4) : T.joinEdge t a b = T.joinEdge t b a := by
  rw [joinEdge, joinEdge, TetEdge.join_comm]

/-- The area of the spinors at two vertices of a tetrahedron. -/
def w (t : T.Tet) (a b : Fin 4) : ℂ :=
  omega (D.v t a) (D.v t b)

/-- The vector from the corner on `{a, c}` to that on `{a, b}` of the truncation triangle at
`a`. -/
def sideLen (t : T.Tet) (a b c : Fin 4) : ℂ :=
  D.w t b c / (D.w t a b * D.w t a c)

/-- The side of the truncation triangle at `a` opposite to `b`, as a complex number. -/
def sideVec (t : T.Tet) (a b : Fin 4) : ℂ :=
  ∑ π : Perm (Fin 4) with Perm.sign π = 1 ∧ π 0 = a ∧ π 1 = b, D.sideLen t a (π 3) (π 2)

/-- The products of the areas at the three pairs of opposite edges. -/
def pairProd (t : T.Tet) : Fin 3 → ℂ :=
  ![D.w t 0 1 * D.w t 2 3, D.w t 0 2 * D.w t 3 1, D.w t 0 3 * D.w t 1 2]

/-- The coefficients of the relation of the four nilpotent vectors of a tetrahedron. -/
def relCoeff (t : T.Tet) (a : Fin 4) : ℂ :=
  (∏ b ∈ univ.erase a, D.w t a b)⁻¹

/-- A row of exponents, scaled by the products of areas. -/
def scaledRow (n : T.Tet → Fin 3 → ℂ) (t : T.Tet) : ℂ :=
  ∑ j, n t j * D.pairProd t j

/-- The flux through the sides of the cusps of weights on the edges. -/
def edgeFlux (k : T.Edge → ℂ) (t : T.Tet) (a b : Fin 4) : ℂ :=
  ∑ π : Perm (Fin 4) with Perm.sign π = 1 ∧ π 0 = a ∧ π 1 = b,
    D.sideLen t a (π 3) (π 2) *
      (k (T.joinEdge t a (π 2)) + k (T.joinEdge t a (π 3)) - k (T.joinEdge t (π 2) (π 3)))

theorem w_ne (t : T.Tet) {a b : Fin 4} (h : a ≠ b) : D.w t a b ≠ 0 :=
  D.omega_ne t a b h

theorem w_swap (t : T.Tet) (a b : Fin 4) : D.w t b a = -D.w t a b :=
  omega_swap _ _

theorem sideLen_swap (t : T.Tet) (a b c : Fin 4) : D.sideLen t a c b = -D.sideLen t a b c := by
  rw [sideLen, sideLen, D.w_swap t b c, mul_comm (D.w t a c), neg_div]

/-- The side vectors of a triangle in the potential of one of its corners. -/
theorem sideLen_add (t : T.Tet) {a b c d : Fin 4} (hb : a ≠ b) (hc : a ≠ c) (hd : a ≠ d) :
    D.sideLen t a b c + D.sideLen t a c d = D.sideLen t a b d := by
  have h := omega_plucker (D.v t a) (D.v t b) (D.v t c) (D.v t d)
  have e := omega_swap (D.v t b) (D.v t d)
  have := D.w_ne t hb
  have := D.w_ne t hc
  have := D.w_ne t hd
  simp only [sideLen, w] at *
  rw [e] at h
  field_simp
  linear_combination h

/-- Spinors glued to each other are images of each other up to sign. -/
theorem exists_sign (t : T.Tet) {a b : Fin 4} (h : a ≠ b) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ D.v (T.neighbourSide t b).1 (T.gluingPerm t b a) =
      s • ((D.trans t b : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ D.v t a) := by
  have := D.parallel t b a h
  rw [adjoint_sqVec] at this
  rcases eq_or_eq_neg_of_sqVec_eq this with e | e
  · exact ⟨1, Or.inl rfl, by rw [e, one_smul]⟩
  · exact ⟨-1, Or.inr rfl, by rw [e, neg_one_smul, neg_neg]⟩

/-- The squares of the areas agree across a side. -/
theorem w_glue_sq (t : T.Tet) {a c b : Fin 4} (ha : a ≠ b) (hc : c ≠ b) :
    D.w (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.gluingPerm t b c) ^ 2 =
      D.w t a c ^ 2 := by
  obtain ⟨s, hs, e⟩ := D.exists_sign t ha
  obtain ⟨s', hs', e'⟩ := D.exists_sign t hc
  have key : D.w (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.gluingPerm t b c) =
      s * s' * D.w t a c := by
    rw [w, w, e, e', ← omega_mulVec (D.trans t b) (D.v t a)]
    simp only [omega, Pi.smul_apply, smul_eq_mul]
    ring
  rw [key]
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> ring

/-- The side vectors agree across a side. -/
theorem sideLen_glue (t : T.Tet) {a c d b : Fin 4} (ha : a ≠ b) (hc : c ≠ b) (hd : d ≠ b) :
    D.sideLen (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.gluingPerm t b c)
        (T.gluingPerm t b d) = D.sideLen t a c d := by
  obtain ⟨s, hs, e⟩ := D.exists_sign t ha
  obtain ⟨s', hs', e'⟩ := D.exists_sign t hc
  obtain ⟨s'', hs'', e''⟩ := D.exists_sign t hd
  have hsmul : ∀ (x y : ℂ) u u', omega (x • u) (y • u') = x * y * omega u u' := fun x y u u' => by
    simp only [omega, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [sideLen, w, e, e', e'', hsmul, omega_mulVec]
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> rcases hs'' with rfl | rfl <;>
    simp [neg_div, div_neg]

/-- Across a side the semisimple vectors are parallel. -/
theorem parallel_hVec (t : T.Tet) {a c b : Fin 4} (ha : a ≠ b) (hc : c ≠ b) :
    adjointMatrixHom (D.trans t b) *ᵥ hVec (D.v t a) (D.v t c) =
      hVec (D.v (T.neighbourSide t b).1 (T.gluingPerm t b a))
        (D.v (T.neighbourSide t b).1 (T.gluingPerm t b c)) := by
  obtain ⟨s, hs, e⟩ := D.exists_sign t ha
  obtain ⟨s', hs', e'⟩ := D.exists_sign t hc
  rw [adjoint_hVec, e, e']
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;>
    simp [hVec_neg_left, hVec_neg_right]

theorem filter_even (π : Perm (Fin 4)) (hπ : Perm.sign π = 1) :
    ({σ | Perm.sign σ = 1 ∧ σ 0 = π 0 ∧ σ 1 = π 1} : Finset (Perm (Fin 4))) = {π} := by
  ext σ
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  refine ⟨fun h => eq_of_sign_eq_one σ π h.1 hπ h.2.1 h.2.2, ?_⟩
  rintro rfl
  exact ⟨hπ, rfl, rfl⟩

/-- The side vector at the beginning of an even ordering. -/
theorem sideVec_of_even (t : T.Tet) {π : Perm (Fin 4)} (hπ : Perm.sign π = 1) :
    D.sideVec t (π 0) (π 1) = D.sideLen t (π 0) (π 3) (π 2) := by
  rw [sideVec, filter_even π hπ, sum_singleton]

/-- The flux of edge weights at the beginning of an even ordering. -/
theorem edgeFlux_of_even (k : T.Edge → ℂ) (t : T.Tet) {π : Perm (Fin 4)}
    (hπ : Perm.sign π = 1) :
    D.edgeFlux k t (π 0) (π 1) = D.sideLen t (π 0) (π 3) (π 2) *
      (k (T.joinEdge t (π 0) (π 2)) + k (T.joinEdge t (π 0) (π 3)) -
        k (T.joinEdge t (π 2) (π 3))) := by
  rw [edgeFlux, filter_even π hπ, sum_singleton]

theorem filter_self (a : Fin 4) :
    ({σ | Perm.sign σ = 1 ∧ σ 0 = a ∧ σ 1 = a} : Finset (Perm (Fin 4))) = ∅ := by
  refine filter_eq_empty_iff.2 fun σ _ h => ?_
  exact absurd (σ.injective (h.2.1.trans h.2.2.symm)) (by decide)

theorem sideVec_self (t : T.Tet) (a : Fin 4) : D.sideVec t a a = 0 := by
  rw [sideVec, filter_self, sum_empty]

theorem edgeFlux_self (k : T.Edge → ℂ) (t : T.Tet) (a : Fin 4) : D.edgeFlux k t a a = 0 := by
  rw [edgeFlux, filter_self, sum_empty]

/-- The three even orderings that begin with one vertex. -/
theorem sum_eq_cyclic {R : Type*} [AddCommMonoid R] (π : Perm (Fin 4)) (f : Fin 4 → R)
    (h0 : f (π 0) = 0) : ∑ b, f b = f (π 1) + f (π 2) + f (π 3) := by
  rw [← Equiv.sum_comp π f, Fin.sum_univ_four, h0, zero_add]

theorem even_cycle (π : Perm (Fin 4)) (hπ : Perm.sign π = 1) :
    Perm.sign (π * (swap 1 2 * swap 2 3)) = 1 ∧
      Perm.sign (π * (swap 2 3 * swap 1 2)) = 1 := by
  constructor <;> rw [Perm.sign_mul, hπ, Perm.sign_mul, Perm.sign_swap (by decide),
    Perm.sign_swap (by decide)] <;> rfl

/-- The side vectors of a triangle add up to zero. -/
theorem sum_sideVec (t : T.Tet) (a : Fin 4) : ∑ b, D.sideVec t a b = 0 := by
  obtain ⟨π, hπ, rfl, -⟩ := exists_even_ordering a (a + 1) (by revert a; decide)
  rw [sum_eq_cyclic π _ (D.sideVec_self t _), D.sideVec_of_even t hπ]
  have h1 := D.sideVec_of_even t (even_cycle π hπ).1
  have h2 := D.sideVec_of_even t (even_cycle π hπ).2
  simp only [Perm.mul_apply, show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 0 = 0 by decide,
    show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 1 = 2 by decide,
    show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 2 = 3 by decide,
    show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 3 = 1 by decide,
    show (swap 2 3 * swap 1 2 : Perm (Fin 4)) 0 = 0 by decide,
    show (swap 2 3 * swap 1 2 : Perm (Fin 4)) 1 = 3 by decide,
    show (swap 2 3 * swap 1 2 : Perm (Fin 4)) 2 = 1 by decide,
    show (swap 2 3 * swap 1 2 : Perm (Fin 4)) 3 = 2 by decide] at h1 h2
  have hne : ∀ {i : Fin 4}, (0 : Fin 4) ≠ i → π 0 ≠ π i := fun h => π.injective.ne h
  rw [h1, h2]
  have e1 := D.sideLen_add t (hne (i := 3) (by decide)) (hne (i := 2) (by decide))
    (hne (i := 1) (by decide))
  have e2 := D.sideLen_swap t (π 0) (π 1) (π 3)
  linear_combination e1 + e2

/-- The relation of the nilpotent vectors of a tetrahedron. -/
theorem sum_relCoeff_smul (t : T.Tet) : ∑ a, D.relCoeff t a • sqVec (D.v t a) = 0 := by
  have h := sum_relation (D.omega_ne t 0 1 (by decide)) (D.omega_ne t 0 2 (by decide))
    (D.omega_ne t 0 3 (by decide)) (D.omega_ne t 1 2 (by decide)) (D.omega_ne t 1 3 (by decide))
    (D.omega_ne t 2 3 (by decide))
  rw [Fin.sum_univ_four, ← h]
  simp only [relCoeff, w,
    show (univ.erase (0 : Fin 4)) = {1, 2, 3} by decide,
    show (univ.erase (1 : Fin 4)) = {0, 2, 3} by decide,
    show (univ.erase (2 : Fin 4)) = {0, 1, 3} by decide,
    show (univ.erase (3 : Fin 4)) = {0, 1, 2} by decide]
  simp [mul_assoc]

/-- **The sums of the flux of edge weights** over the triangles are the scaled gluing row times
the relation of the tetrahedron. -/
theorem sum_edgeFlux (k : T.Edge → ℂ) (t : T.Tet) (a : Fin 4) :
    ∑ b, D.edgeFlux k t a b = D.relCoeff t a * D.scaledRow (T.pairWeight k) t := by
  have key : ∀ π : Perm (Fin 4), Perm.sign π = 1 →
      ∑ b, D.edgeFlux k t (π 0) b = (D.w t (π 0) (π 1) * D.w t (π 0) (π 2) *
        D.w t (π 0) (π 3))⁻¹ *
      ((k (T.joinEdge t (π 0) (π 1)) + k (T.joinEdge t (π 2) (π 3))) *
          (D.w t (π 0) (π 1) * D.w t (π 2) (π 3)) +
        (k (T.joinEdge t (π 0) (π 2)) + k (T.joinEdge t (π 3) (π 1))) *
          (D.w t (π 0) (π 2) * D.w t (π 3) (π 1)) +
        (k (T.joinEdge t (π 0) (π 3)) + k (T.joinEdge t (π 1) (π 2))) *
          (D.w t (π 0) (π 3) * D.w t (π 1) (π 2))) := by
    intro π hπ
    rw [sum_eq_cyclic π _ (D.edgeFlux_self k t _), D.edgeFlux_of_even k t hπ]
    have h1 := D.edgeFlux_of_even k t (even_cycle π hπ).1
    have h2 := D.edgeFlux_of_even k t (even_cycle π hπ).2
    simp only [Perm.mul_apply, show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 0 = 0 by decide,
      show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 1 = 2 by decide,
      show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 2 = 3 by decide,
      show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 3 = 1 by decide,
      show (swap 2 3 * swap 1 2 : Perm (Fin 4)) 0 = 0 by decide,
      show (swap 2 3 * swap 1 2 : Perm (Fin 4)) 1 = 3 by decide,
      show (swap 2 3 * swap 1 2 : Perm (Fin 4)) 2 = 1 by decide,
      show (swap 2 3 * swap 1 2 : Perm (Fin 4)) 3 = 2 by decide] at h1 h2
    rw [h1, h2]
    have hne : ∀ {i : Fin 4}, (0 : Fin 4) ≠ i → π 0 ≠ π i := fun h => π.injective.ne h
    have := D.w_ne t (hne (i := 1) (by decide))
    have := D.w_ne t (hne (i := 2) (by decide))
    have := D.w_ne t (hne (i := 3) (by decide))
    have h := omega_plucker (D.v t (π 0)) (D.v t (π 1)) (D.v t (π 2)) (D.v t (π 3))
    simp only [sideLen, D.w_swap t (π 2) (π 3), D.w_swap t (π 1) (π 3), D.w_swap t (π 1) (π 2)]
    simp only [w] at *
    rw [omega_swap (D.v t (π 1)) (D.v t (π 3))] at h
    rw [joinEdge_symm t (π 3) (π 1)]
    field_simp
    linear_combination -(k (T.joinEdge t (π 0) (π 1)) + k (T.joinEdge t (π 0) (π 2)) +
      k (T.joinEdge t (π 0) (π 3))) * h
  fin_cases a
  · have := key 1 (by decide)
    simp [scaledRow, pairProd, pairWeight, relCoeff, Fin.sum_univ_three,
      show (univ.erase (0 : Fin 4)) = {1, 2, 3} by decide] at this ⊢
    rw [this, joinEdge_symm t 3 1]
    ring
  · have := key (swap 0 1 * swap 2 3) (by decide)
    simp [scaledRow, pairProd, pairWeight, relCoeff, Fin.sum_univ_three, Perm.mul_apply,
      swap_apply_def, show (univ.erase (1 : Fin 4)) = {0, 2, 3} by decide] at this ⊢
    rw [this]
    simp only [joinEdge_symm t 1 0, joinEdge_symm t 3 2, joinEdge_symm t 2 0,
      D.w_swap t 0 1, D.w_swap t 2 3, D.w_swap t 0 2, D.w_swap t 1 3]
    ring
  · have := key (swap 0 2 * swap 1 3) (by decide)
    simp [scaledRow, pairProd, pairWeight, relCoeff, Fin.sum_univ_three, Perm.mul_apply,
      swap_apply_def, show (univ.erase (2 : Fin 4)) = {0, 1, 3} by decide] at this ⊢
    rw [this]
    simp only [joinEdge_symm t 2 0,
      joinEdge_symm t 2 1, joinEdge_symm t 3 0,
      D.w_swap t 0 2, D.w_swap t 1 3, D.w_swap t 1 2,
      D.w_swap t 0 3]
    ring
  · have := key (swap 0 3 * swap 1 2) (by decide)
    simp [scaledRow, pairProd, pairWeight, relCoeff, Fin.sum_univ_three, Perm.mul_apply,
      swap_apply_def, show (univ.erase (3 : Fin 4)) = {0, 1, 2} by decide] at this ⊢
    rw [this]
    simp only [joinEdge_symm t 1 0, joinEdge_symm t 3 2,
      joinEdge_symm t 3 1, joinEdge_symm t 2 1, joinEdge_symm t 3 0,
      D.w_swap t 0 1, D.w_swap t 2 3, D.w_swap t 1 3, D.w_swap t 1 2,
      D.w_swap t 0 3]
    ring

/-- The side vector on the other side of a glued side is the opposite one. -/
theorem sideVec_glue (h : T.IsOrientedIdeal) (t : T.Tet) {a b : Fin 4} (hab : a ≠ b) :
    D.sideVec (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.neighbourSide t b).2 =
      -D.sideVec t a b := by
  obtain ⟨π, hπ, rfl, rfl⟩ := exists_even_ordering a b hab
  have hσ : Perm.sign (T.gluingPerm t (π 1) * π * swap 2 3) = 1 := by
    rw [Perm.sign_mul, Perm.sign_mul, hπ, h.sign_gluingPerm, Perm.sign_swap (by decide)]
    rfl
  have h1 := D.sideVec_of_even (T.neighbourSide t (π 1)).1 hσ
  simp only [Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide,
    show swap (2 : Fin 4) 3 1 = 1 by decide, swap_apply_left, swap_apply_right,
    gluingPerm_apply_self] at h1
  rw [h1, D.sideVec_of_even t hπ, D.sideLen_glue t (π.injective.ne (by decide))
    (π.injective.ne (by decide)) (π.injective.ne (by decide))]
  exact D.sideLen_swap t _ _ _

end Decoration

end TuraevViro.GluedTetrahedra

end
