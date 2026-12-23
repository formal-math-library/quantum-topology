import Canon.Cluster.MTriangulationQuiver
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Involution.Layers
import Mathlib.Algebra.Module.Pi

/-!
# The points of a triangle by row and place

The rows of the run of the involution are the vertices with a fixed weight of the corner `1` of
a face, ordered by the weight of the corner `0`.  A function on the vertices gives values at the
places `(a, p)`, the weights `a` and `p` of these two corners, with zero at the corners of the
triangle; the form of a seed along the run becomes a biadditive map of such functions.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.Involution.placeValue`: the value at a place.
* `GarsideBaxter.DonaldsonThomas.Involution.formAt`: the form at given heights, on functions.
* `GarsideBaxter.DonaldsonThomas.Involution.reflectVertex`: the relabelling of the involution.
-/

open Cluster

namespace GarsideBaxter.DonaldsonThomas.Involution

variable {m : ℕ} {G : Type*} [AddCommGroup G]

/-- The value of a function of the vertices at the place `(a, p)`, zero off the triangle and at
its corners. -/
def placeValue (f : TriangleVertex m → G) (a p : ℕ) : G :=
  if h : a + p ≤ m ∧ a < m ∧ p < m ∧ 0 < a + p then
    f (.of a (m - a - p) p ⟨by omega, h.2.1, by omega, h.2.2.1⟩)
  else 0

/-- The value at the place of a vertex is the value at the vertex. -/
theorem placeValue_vertex (f : TriangleVertex m → G) (v : TriangleVertex m) :
    placeValue f v.x v.z = f v := by
  have h := v.sum_eq
  have := v.valid
  rw [placeValue, dif_pos (by omega)]
  exact congrArg f (TriangleVertex.ext rfl (by show m - v.x - v.z = v.y; omega) rfl)

/-- The value at a place in the triangle. -/
theorem placeValue_of (f : TriangleVertex m → G) {a p : ℕ}
    (h : a + p ≤ m ∧ a < m ∧ p < m ∧ 0 < a + p) :
    placeValue f a p = f (.of a (m - a - p) p ⟨by omega, h.2.1, by omega, h.2.2.1⟩) :=
  dif_pos h

/-- The values at the places vanish at the corners. -/
theorem isCornerFree_placeValue (f : TriangleVertex m → G) :
    IsCornerFree m (placeValue f) :=
  ⟨dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)⟩

/-- The values at the places are additive. -/
theorem placeValue_add (f g : TriangleVertex m → G) :
    placeValue (f + g) = fun a p => placeValue f a p + placeValue g a p := by
  funext a p
  simp only [placeValue]
  split_ifs <;> simp

/-- The places carrying the values of two functions. -/
def pairValue (f g : TriangleVertex m → ℤ) (a p : ℕ) : ℤ × ℤ :=
  (placeValue f a p, placeValue g a p)

/-- The pairs of values vanish at the corners. -/
theorem isCornerFree_pairValue (f g : TriangleVertex m → ℤ) :
    IsCornerFree m (pairValue f g) :=
  ⟨Prod.ext (isCornerFree_placeValue f).zero_zero (isCornerFree_placeValue g).zero_zero,
    Prod.ext (isCornerFree_placeValue f).zero_top (isCornerFree_placeValue g).zero_top,
    Prod.ext (isCornerFree_placeValue f).right_zero (isCornerFree_placeValue g).right_zero⟩

/-- The form of a seed is additive in the first values. -/
theorem stateForm_add_left (m : ℕ) (ℓ : ℕ → ℕ) (φ φ' ψ : ℕ → ℕ → ℤ) :
    stateForm m ℓ (fun a p => (φ a p + φ' a p, ψ a p)) =
      stateForm m ℓ (fun a p => (φ a p, ψ a p)) + stateForm m ℓ fun a p => (φ' a p, ψ a p) := by
  simp only [stateForm, topTerm, strip, wedge, rowValue_pair, rowValue_add, mul_add,
    Finset.mul_sum]
  simp only [Finset.sum_add_distrib, add_mul, mul_add, Finset.sum_sub_distrib, mul_sub]
  ring

/-- The form of a seed is additive in the second values. -/
theorem stateForm_add_right (m : ℕ) (ℓ : ℕ → ℕ) (φ ψ ψ' : ℕ → ℕ → ℤ) :
    stateForm m ℓ (fun a p => (φ a p, ψ a p + ψ' a p)) =
      stateForm m ℓ (fun a p => (φ a p, ψ a p)) + stateForm m ℓ fun a p => (φ a p, ψ' a p) := by
  simp only [stateForm, topTerm, strip, wedge, rowValue_pair, rowValue_add, mul_add,
    Finset.mul_sum]
  simp only [Finset.sum_add_distrib, add_mul, mul_add, Finset.sum_sub_distrib, mul_sub]
  ring

/-- The form at the heights `ℓ`, on functions of the vertices. -/
def formAt (m : ℕ) (ℓ : ℕ → ℕ) :
    (TriangleVertex m → ℤ) →+ (TriangleVertex m → ℤ) →+ ℤ :=
  AddMonoidHom.mk'
    (fun f => AddMonoidHom.mk' (fun g => stateForm m ℓ (pairValue f g)) fun g g' => by
      unfold pairValue
      rw [placeValue_add]
      exact stateForm_add_right m ℓ _ _ _)
    fun f f' => AddMonoidHom.ext fun g => by
      change stateForm m ℓ (pairValue (f + f') g) = _
      unfold pairValue
      rw [placeValue_add]
      exact stateForm_add_left m ℓ _ _ _

/-- The form at given heights, written out. -/
theorem formAt_apply (m : ℕ) (ℓ : ℕ → ℕ) (f g : TriangleVertex m → ℤ) :
    formAt m ℓ f g = stateForm m ℓ (pairValue f g) :=
  rfl

/-- The relabelling of the involution: inside a face it exchanges the weights of the corners `0`
and `2`, and on each side it exchanges the weights of the two ends. -/
def reflectVertex : Equiv.Perm (TriangleVertex m) :=
  Function.Involutive.toPerm
    (fun v =>
      if h₁ : v.z = 0 then .of v.y v.x 0 (by have := v.valid; omega)
      else if h₂ : v.x = 0 then .of 0 v.z v.y (by have := v.valid; omega)
      else if h₃ : v.y = 0 then .of v.z 0 v.x (by have := v.valid; omega)
      else .of v.y v.x v.z (by have := v.valid; omega))
    fun v => by
      obtain ⟨x, y, z, h⟩ := v
      by_cases h₁ : z = 0 <;> by_cases h₂ : x = 0 <;> by_cases h₃ : y = 0 <;>
        first | omega | simp [h₁, h₂, h₃]

/-- The weights of a reflected vertex on a side: the ends are exchanged. -/
theorem faceWeight_reflectVertex {p : TriangleVertex m} {k : Fin 3}
    (hk : faceWeight p (k + 2) = 0) :
    faceWeight (reflectVertex p) (k + 2) = 0 ∧
      faceWeight (reflectVertex p) k = faceWeight p (k + 1) ∧
      faceWeight (reflectVertex p) (k + 1) = faceWeight p k := by
  obtain ⟨x, y, z, h⟩ := p
  fin_cases k <;> simp [faceWeight] at hk <;> subst hk <;>
    simp [reflectVertex, faceWeight, Function.Involutive.toPerm] <;> split_ifs <;>
    first | omega | simp

/-- Reflection is an involution. -/
theorem reflectVertex_reflectVertex (p : TriangleVertex m) :
    reflectVertex (reflectVertex p) = p :=
  Equiv.symm_apply_apply reflectVertex p

end GarsideBaxter.DonaldsonThomas.Involution
