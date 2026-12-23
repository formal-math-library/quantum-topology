/-
The planar algebra of one edge whose ends have different weights.
-/
import Canon.PlanarAlgebra.Shaded.PrincipalGraph

/-!
# The planar algebra of one edge whose ends have different weights

Every space is `ℂ`. A tangle multiplies the arguments in its discs, and every local minimum or
maximum contributes the factor `2` if the region outside it is unshaded and `1 / 2` if that region
is shaded. This is the planar algebra of the graph with one edge, whose ends have the weights `1`
and `4`.

## Main definitions

* `Published.PlanarAlgebra.dipole`: two vertices joined by some edges.
* `Published.PlanarAlgebra.weightedOperations`: the operations.
-/

noncomputable section

open ShadedPlanar
open scoped ComplexConjugate

namespace Published.PlanarAlgebra

/-- Two vertices, one on each side, joined by `m` edges. -/
def dipole (m : ℕ) : BipartiteMultigraph Bool where
  adj a b := if a = b then 0 else m
  adj_comm a b := by cases a <;> cases b <;> rfl
  side a := a
  side_ne _ _ h hab := h (if_pos hab)

variable {ι : Type}

/-- The product of the factors of the minima and maxima of a list of slices whose far-left region
has the shading `s`. -/
def extremaWeight (s : Bool) : List (Slice ι) → ℂ
  | [] => 1
  | Slice.min p :: w => (if shade s p then 2⁻¹ else 2) * extremaWeight s w
  | Slice.max p :: w => (if shade s p then 2⁻¹ else 2) * extremaWeight s w
  | Slice.disc _ _ :: w => extremaWeight s w

/-- The operations of the planar algebra of one edge whose ends have the weights `1` and `4`. -/
def weightedOperations : Operations fun _ : Colour => ℂ where
  act {_ _ Y} T x := ((discs T.word).map x).prod * extremaWeight Y.1 T.word
  star z := conj z

theorem extremaWeight_append (s : Bool) (w w' : List (Slice ι)) :
    extremaWeight s (w ++ w') = extremaWeight s w * extremaWeight s w' := by
  induction w with
  | nil => simp [extremaWeight]
  | cons g w ih => cases g <;> simp [extremaWeight, ih, mul_assoc]

/-- Of nested maxima every second one cancels the next one. -/
theorem extremaWeight_maxes (s : Bool) (p n : ℕ) :
    extremaWeight s (maxes p n : List (Slice ι)) =
      if n.bodd then (if shade s p then 2⁻¹ else 2) else 1 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have hs : shade s (p + 1) = !shade s p := by
      rw [shade_add]
      simp [shade]
    rw [maxes_succ, extremaWeight_append, ih, hs, Nat.bodd_succ]
    show _ * ((if shade s p then 2⁻¹ else 2) * 1) = _
    cases n.bodd <;> cases shade s p <;> norm_num

/-- The scalar of an element without points is the element. -/
theorem weightedOperations_scalar (s : Bool) (z : ℂ) : weightedOperations.scalar s z = z := by
  have he : weightedOperations.empty s = 1 := mul_one 1
  have h : ∃! c : ℂ, c • weightedOperations.empty s = z :=
    ⟨z, (congrArg (z * ·) he).trans (mul_one z), fun c hc => by
      rw [← hc, he, smul_eq_mul, mul_one]⟩
  rw [Operations.scalar, dif_pos h]
  exact h.unique h.exists.choose_spec (by rw [he, smul_eq_mul, mul_one])

/-- The trace of an element. -/
theorem weightedOperations_rightTrace (n : ℕ) (z : ℂ) :
    weightedOperations.rightTrace (s := false) (n := n) z = z * if n.bodd then 2 else 1 := by
  rw [Operations.rightTrace, weightedOperations_scalar]
  show ((discs (Slice.disc 0 () :: maxes 0 n)).map fun _ => z).prod *
    extremaWeight false (maxes 0 n) = _
  rw [extremaWeight_maxes]
  simp [discs_cons, discs_maxes, Slice.name?, shade]

/-- The product of two elements. -/
theorem weightedOperations_mul (n : ℕ) (z z' : ℂ) :
    weightedOperations.mul (s := false) (n := n) z z' = z * z' * if n.bodd then 2⁻¹ else 1 := by
  show ((discs (Slice.disc 0 false :: Slice.disc (2 * n) true :: maxes n n)).map
    fun b => bif b then z' else z).prod * extremaWeight false (maxes n n) = _
  rw [extremaWeight_maxes]
  simp [discs_cons, discs_maxes, Slice.name?, shade]
  cases n.bodd <;> simp

/-- A further strand. -/
theorem weightedOperations_incl (n : ℕ) (z : ℂ) :
    weightedOperations.incl (s := false) (n := n) z = z * if n.bodd then 2⁻¹ else 2 := by
  show ((discs [Slice.disc 0 (), Slice.min n]).map fun _ => z).prod *
    extremaWeight false [Slice.disc 0 (), Slice.min n] = _
  simp [discs_cons, discs_nil, Slice.name?, extremaWeight, shade]

/-- The minimal projection on `n` strands. -/
theorem weightedOperations_isMinimalProjection (n : ℕ) (z : ℂ) :
    weightedOperations.IsMinimalProjection (s := false) (n := n) z ↔
      z = if n.bodd then 2 else 1 := by
  have key : ∀ q : ℂ, weightedOperations.mul (s := false) (n := n) q q = q →
      q = 0 ∨ q = if n.bodd then 2 else 1 := by
    intro q hq
    rw [weightedOperations_mul] at hq
    refine or_iff_not_imp_left.2 fun h0 => ?_
    have h1 : q * (if n.bodd then 2⁻¹ else 1) = 1 :=
      mul_left_cancel₀ h0 (by rw [← mul_assoc, hq, mul_one])
    cases h : n.bodd
    · simpa [h] using h1
    · simp only [h, if_true] at h1 ⊢
      exact (mul_inv_eq_one₀ two_ne_zero).1 h1
  constructor
  · rintro ⟨⟨-, hmul⟩, hne, -⟩
    exact (key z hmul).resolve_left hne
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, ?_, fun q hq _ => key q hq.2⟩
    · show conj _ = _
      split_ifs
      · exact map_ofNat (starRingEnd ℂ) 2
      · exact map_one _
    · rw [weightedOperations_mul]
      cases n.bodd <;> norm_num
    · split_ifs <;> norm_num

end Published.PlanarAlgebra
