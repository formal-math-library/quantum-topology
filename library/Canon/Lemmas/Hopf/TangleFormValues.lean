/-
Values and laws of the linear form of a tangle diagram in the modules of a Hopf algebra.
-/
import Canon.Hopf.TangleForm
import Canon.Lemmas.Hopf.TwistElement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Values and laws of the form of a tangle diagram

The state sum `Hopf.tangleForm` is unfolded row by row, and computed on small diagrams.

* Values: the empty diagram, the caps in their four directions, the circle, two arcs that cross
  once, two arcs that clasp, the arc with a kink that turns either way.
* Laws: the zig-zag identities for an element `κ` with inverse `S κ`, the second Reidemeister move
  for a two-tensor `R` with inverse `Ring.inverse R`, below any diagram, and the first
  Reidemeister move of framed links for a ribbon Hopf algebra: the two kinks have the same form.
-/

namespace Hopf

open TensorProduct Diagram

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {n : ℕ}

/-! ### Plumbing: unfolding the state sums -/

/-- A sum over the lists of states of no strand has the single term of the empty list. -/
private theorem sum_ofFn_zero {α : Type*} [Fintype α] (F : List α → k) :
    ∑ u : Fin 0 → α, F (List.ofFn u) = F [] := by
  simp

/-- A sum over the lists of states of `m + 1` strands is a sum over the state of the first strand
and over the states of the other `m` strands. -/
private theorem sum_ofFn_succ {α : Type*} [Fintype α] (m : ℕ) (F : List α → k) :
    ∑ u : Fin (m + 1) → α, F (List.ofFn u) = ∑ x : α, ∑ u : Fin m → α, F (x :: List.ofFn u) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.consEquiv fun _ => α).symm _ _ fun u => ?_
  simp only [List.ofFn_succ, Fin.consEquiv]
  rfl

/-- A sum over the lists of states of four strands, as an iterated sum. -/
private theorem sum_ofFn_four {α : Type*} [Fintype α] (F : List α → k) :
    ∑ u : Fin 4 → α, F (List.ofFn u) = ∑ a, ∑ b, ∑ c, ∑ d, F [a, b, c, d] := by
  rw [sum_ofFn_succ 3 F]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_ofFn_succ 2 fun u => F (a :: u)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_ofFn_succ 1 fun u => F (a :: b :: u)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sum_ofFn_succ 0 fun u => F (a :: b :: c :: u)]
  refine Finset.sum_congr rfl fun d _ => ?_
  exact sum_ofFn_zero fun u => F (a :: b :: c :: d :: u)

/-- Two double sums may be exchanged. -/
private theorem sum_sum_sum_sum_comm {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (F : α → β → γ → δ → k) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d
      = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, F a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d :=
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- A triple sum may be read in the opposite order. -/
private theorem sum_sum_sum_comm {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (F : α → β → γ → k) : ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ b, ∑ a, F a b c := by
  calc ∑ a, ∑ b, ∑ c, F a b c
      = ∑ a, ∑ c, ∑ b, F a b c := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, F a b c := Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, F a b c := Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- The empty diagram has the value `1` on the empty list of states and `0` elsewhere. -/
theorem tangleForm_nil (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (l : List (Bool × Fin n)) : tangleForm ρ R κ [] l = if l = [] then 1 else 0 :=
  rfl

/-- Adding a row `s` with `m` upper ends below a diagram `w` composes the forms: the value at the
states `l` of the lower ends of `s` is the sum over the states `u` of the `m` strands between `w`
and `s` of the entry of the row times the value of `w`. -/
theorem tangleForm_concat (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (w : List (List Elementary)) (s : List Elementary) (m : ℕ) (hm : simpleEnds s true = m)
    (l : List (Bool × Fin n)) :
    tangleForm ρ R κ (w ++ [s]) l =
      ∑ u : Fin m → Bool × Fin n, rowWeight ρ R κ s l (List.ofFn u) *
        tangleForm ρ R κ w (List.ofFn u) := by
  subst hm
  simp [tangleForm, List.foldl_append]

/-- The weight of the unit on a strand is `1` when the states at its two ends agree and `0`
otherwise: a vertical strand is the identity. -/
theorem strandWeight_one (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (x y : Bool × Fin n) :
    strandWeight ρ x y 1 = if x = y then 1 else 0 := by
  obtain ⟨b, i⟩ := x
  obtain ⟨c, j⟩ := y
  cases b <;> cases c <;>
    simp [strandWeight, HopfAlgebra.antipode_one, Matrix.one_apply, eq_comm]

/-- A row without upper ends below a diagram: the value is the entry of the row times the value of
the diagram at the empty list of states. -/
theorem tangleForm_concat_zero (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (w : List (List Elementary)) (s : List Elementary) (hm : simpleEnds s true = 0)
    (l : List (Bool × Fin n)) :
    tangleForm ρ R κ (w ++ [s]) l = rowWeight ρ R κ s l [] * tangleForm ρ R κ w [] := by
  rw [tangleForm_concat ρ R κ w s 0 hm]
  exact sum_ofFn_zero fun u => rowWeight ρ R κ s l u * tangleForm ρ R κ w u

/-- A diagram with a single row: the value is the entry of the row. -/
theorem tangleForm_singleton (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (s : List Elementary) (hm : simpleEnds s true = 0) (l : List (Bool × Fin n)) :
    tangleForm ρ R κ [s] l = rowWeight ρ R κ s l [] := by
  rw [show [s] = [] ++ [s] from rfl, tangleForm_concat_zero ρ R κ [] s hm, tangleForm_nil]
  simp

/-- A row with two upper ends below a diagram: a sum over the states of the two strands between
them. -/
theorem tangleForm_concat_two (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (w : List (List Elementary)) (s : List Elementary) (hm : simpleEnds s true = 2)
    (l : List (Bool × Fin n)) :
    tangleForm ρ R κ (w ++ [s]) l =
      ∑ x, ∑ y, rowWeight ρ R κ s l [x, y] * tangleForm ρ R κ w [x, y] := by
  rw [tangleForm_concat ρ R κ w s 2 hm,
    sum_ofFn_succ 1 fun u => rowWeight ρ R κ s l u * tangleForm ρ R κ w u]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_ofFn_succ 0 fun u => rowWeight ρ R κ s l (x :: u) * tangleForm ρ R κ w (x :: u)]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact sum_ofFn_zero fun u => rowWeight ρ R κ s l (x :: y :: u) * tangleForm ρ R κ w (x :: y :: u)

/-- A row with four upper ends below a diagram: a sum over the states of the four strands between
them. -/
theorem tangleForm_concat_four (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (w : List (List Elementary)) (s : List Elementary) (hm : simpleEnds s true = 4)
    (l : List (Bool × Fin n)) :
    tangleForm ρ R κ (w ++ [s]) l =
      ∑ a, ∑ b, ∑ c, ∑ d, rowWeight ρ R κ s l [a, b, c, d] * tangleForm ρ R κ w [a, b, c, d] := by
  rw [tangleForm_concat ρ R κ w s 4 hm]
  exact sum_ofFn_four fun u => rowWeight ρ R κ s l u * tangleForm ρ R κ w u

/-- The entry of a vertical strand is `1` when the states at its two ends agree and `0`
otherwise. -/
theorem pieceWeight_id (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (x y : Bool × Fin n) :
    pieceWeight ρ R κ .id [x] [y] = if x = y then 1 else 0 := by
  simp [pieceWeight, strandWeight_one]

/-- The pairing of two linear forms with a pure tensor. -/
theorem legPair_tmul (φ ψ : A →ₗ[k] k) (a b : A) : legPair φ ψ (a ⊗ₜ[k] b) = φ a * ψ b := by
  simp [legPair]

/-- The pairing of two linear forms with a two-tensor is additive in the tensor. -/
theorem legPair_add (φ ψ : A →ₗ[k] k) (T T' : A ⊗[k] A) :
    legPair φ ψ (T + T') = legPair φ ψ T + legPair φ ψ T' := by
  simp [legPair]

/-- The pairing of the zero form and a linear form with a two-tensor vanishes. -/
theorem legPair_zero_left (ψ : A →ₗ[k] k) (T : A ⊗[k] A) : legPair 0 ψ T = 0 := by
  simp [legPair]

/-- The pairing of a linear form and the zero form with a two-tensor vanishes. -/
theorem legPair_zero_right (φ : A →ₗ[k] k) (T : A ⊗[k] A) : legPair φ 0 T = 0 := by
  simp [legPair]

/-- The pairing of two linear forms with a sum of pure tensors. -/
theorem legPair_sum_tmul {ι : Type*} [Fintype ι] (φ ψ : A →ₗ[k] k) (x y : ι → A) :
    legPair φ ψ (∑ i, x i ⊗ₜ[k] y i) = ∑ i, φ (x i) * ψ (y i) := by
  simp [legPair, map_sum]

/-- The entry of a positive crossing: the strand from the lower left to the upper right end is
paired with the first leg of `R` and the other strand with the second leg. -/
theorem pieceWeight_crossPos (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (x₀ x₁ y₀ y₁ : Bool × Fin n) :
    pieceWeight ρ R κ .crossPos [x₀, x₁] [y₀, y₁] =
      legPair (strandWeight ρ x₀ y₁) (strandWeight ρ x₁ y₀) R := by
  simp [pieceWeight]

/-! ### Caps, the circle and the vertical strand -/

/-- The value of the cap on two strands: `ρ κ` when the left end is directed upwards and the
right one downwards. -/
theorem tangleForm_max_up_down (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (a b : Fin n) :
    tangleForm ρ R κ [[.max]] [(true, a), (false, b)] = ρ κ b a := by
  rw [show [[Elementary.max]] = [] ++ [[.max]] from rfl,
    tangleForm_concat_zero ρ R κ [] [.max] rfl, tangleForm_nil]
  simp [rowWeight, pieceWeight, Elementary.ends]

/-- The value of the cap on two strands: the Kronecker delta when the left end is directed
downwards and the right one upwards. -/
theorem tangleForm_max_down_up (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (a b : Fin n) :
    tangleForm ρ R κ [[.max]] [(false, a), (true, b)] = if a = b then 1 else 0 := by
  rw [show [[Elementary.max]] = [] ++ [[.max]] from rfl,
    tangleForm_concat_zero ρ R κ [] [.max] rfl, tangleForm_nil]
  simp [rowWeight, pieceWeight, Elementary.ends]

/-- The cap vanishes on two strands with the same direction. -/
theorem tangleForm_max_same_direction (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A)
    (κ : A) (d : Bool) (a b : Fin n) :
    tangleForm ρ R κ [[.max]] [(d, a), (d, b)] = 0 := by
  rw [show [[Elementary.max]] = [] ++ [[.max]] from rfl,
    tangleForm_concat_zero ρ R κ [] [.max] rfl, tangleForm_nil]
  cases d <;> simp [rowWeight, pieceWeight, Elementary.ends]

/-- The circle, a cup below a cap, has the value `tr ρ(κ) + tr ρ(S κ)`: the sum over the two
directions of the circle of the quantum dimensions of the module and of its dual. -/
theorem tangleForm_circle (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A) :
    tangleForm ρ R κ [[.max], [.min]] [] =
      Matrix.trace (ρ κ) + Matrix.trace (ρ (HopfAlgebra.antipode k κ)) := by
  rw [show [[Elementary.max], [.min]] = [[.max]] ++ [[.min]] from rfl,
    tangleForm_concat_two ρ R κ _ _ rfl]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [rowWeight, pieceWeight, Elementary.ends, tangleForm_max_up_down, tangleForm_max_down_up,
    tangleForm_max_same_direction, Matrix.trace]

/-! ### Zig-zag identities -/

/-- A cup followed by a cap on its right strand is a vertical strand, when `κ * S κ = 1`. -/
theorem sum_min_mul_max (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (hκ : κ * HopfAlgebra.antipode k κ = 1) (u y : Bool × Fin n) :
    ∑ v, pieceWeight ρ R κ .min [] [u, v] * pieceWeight ρ R κ .max [v, y] [] =
      if u = y then 1 else 0 := by
  obtain ⟨c, i⟩ := u
  obtain ⟨d, j⟩ := y
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) k => M j i) (congrArg ρ hκ)
  simp only [map_mul, map_one, Matrix.mul_apply, Matrix.one_apply] at h
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  cases c <;> cases d <;> simp [pieceWeight, h, mul_comm, eq_comm]

/-- A cap followed by a cup on its right strand is a vertical strand, when `S κ * κ = 1`. -/
theorem sum_max_mul_min (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (hκ : HopfAlgebra.antipode k κ * κ = 1) (x u : Bool × Fin n) :
    ∑ v, pieceWeight ρ R κ .max [x, v] [] * pieceWeight ρ R κ .min [] [v, u] =
      if x = u then 1 else 0 := by
  obtain ⟨c, i⟩ := x
  obtain ⟨d, j⟩ := u
  have h : ∑ v, ρ κ v i * ρ (HopfAlgebra.antipode k κ) j v = if i = j then 1 else 0 := by
    calc ∑ v, ρ κ v i * ρ (HopfAlgebra.antipode k κ) j v
        = (ρ (HopfAlgebra.antipode k κ) * ρ κ) j i := by
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun v _ => mul_comm _ _
      _ = if i = j then 1 else 0 := by
          rw [← map_mul, hκ, map_one, Matrix.one_apply]
          simp [eq_comm]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  cases c <;> cases d <;> simp [pieceWeight, h]

/-- A zig-zag on the right strand, below any diagram with two lower ends, does not change the
form, when `κ * S κ = 1`. -/
theorem tangleForm_zigzag_right (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (hκ : κ * HopfAlgebra.antipode k κ = 1) (w : List (List Elementary)) (x y : Bool × Fin n) :
    tangleForm ρ R κ (w ++ [[.id, .id, .max], [.id, .min, .id]]) [x, y] =
      tangleForm ρ R κ w [x, y] := by
  rw [show w ++ [[.id, .id, .max], [.id, .min, .id]] =
      (w ++ [[.id, .id, .max]]) ++ [[.id, .min, .id]] by simp,
    tangleForm_concat_four ρ R κ _ _ rfl]
  simp only [tangleForm_concat_two ρ R κ w [.id, .id, .max] rfl]
  simp only [rowWeight, Elementary.ends, List.take, List.drop, pieceWeight_id]
  simp only [ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, and_self, if_true,
    Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [← mul_assoc, ← Finset.sum_mul, sum_min_mul_max ρ R κ hκ]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- A zig-zag on the left strand, below any diagram with two lower ends, does not change the
form, when `S κ * κ = 1`. -/
theorem tangleForm_zigzag_left (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (hκ : HopfAlgebra.antipode k κ * κ = 1) (w : List (List Elementary)) (x y : Bool × Fin n) :
    tangleForm ρ R κ (w ++ [[.max, .id, .id], [.id, .min, .id]]) [x, y] =
      tangleForm ρ R κ w [x, y] := by
  rw [show w ++ [[.max, .id, .id], [.id, .min, .id]] =
      (w ++ [[.max, .id, .id]]) ++ [[.id, .min, .id]] by simp,
    tangleForm_concat_four ρ R κ _ _ rfl]
  simp only [tangleForm_concat_two ρ R κ w [.max, .id, .id] rfl]
  simp only [rowWeight, Elementary.ends, List.take, List.drop, pieceWeight_id]
  simp only [ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, and_self, if_true,
    Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_comm]
  have h : ∀ v, ∑ u, pieceWeight ρ R κ .min [] [u, v] *
      (pieceWeight ρ R κ .max [x, u] [] * tangleForm ρ R κ w [v, y]) =
      (if x = v then 1 else 0) * tangleForm ρ R κ w [v, y] := by
    intro v
    rw [← sum_max_mul_min ρ R κ hκ x v, Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ => by ring
  simp only [h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-! ### Crossings -/

/-- Strand weights compose: summing over the state in the middle of a strand that carries `a` on
its lower part and `b` on its upper part gives the weight of `b * a`. -/
theorem sum_strandWeight_mul (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (x y : Bool × Fin n)
    (a b : A) :
    ∑ u, strandWeight ρ x u a * strandWeight ρ u y b = strandWeight ρ x y (b * a) := by
  obtain ⟨c, i⟩ := x
  obtain ⟨d, j⟩ := y
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  cases c <;> cases d <;>
    simp [strandWeight, HopfAlgebra.antipode_mul_antidistrib, Matrix.mul_apply, mul_comm]

/-- Two crossings stacked on two strands: summing over the states between them, the legs carried
by each strand multiply, the upper one on the left. -/
theorem sum_legPair_mul_legPair (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (p q p' q' : Bool × Fin n)
    (T T' : A ⊗[k] A) :
    ∑ u, ∑ v, legPair (strandWeight ρ p u) (strandWeight ρ q v) T *
        legPair (strandWeight ρ u p') (strandWeight ρ v q') T' =
      legPair (strandWeight ρ p p') (strandWeight ρ q q') (T' * T) := by
  induction T using TensorProduct.induction_on with
  | zero => simp [legPair]
  | tmul a b =>
    induction T' using TensorProduct.induction_on with
    | zero => simp [legPair]
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, legPair_tmul, ← sum_strandWeight_mul ρ p p' a c,
        ← sum_strandWeight_mul ρ q q' b d, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [legPair_tmul, legPair_tmul]
      ring
    | add T₁ T₂ h₁ h₂ =>
      rw [add_mul, legPair_add, ← h₁, ← h₂, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [legPair_add]
      ring
  | add T₁ T₂ h₁ h₂ =>
    rw [mul_add, legPair_add, ← h₁, ← h₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [legPair_add]
    ring

/-- Reidemeister II: a negative crossing below a positive crossing, below any diagram with two
lower ends, does not change the form, when `R * R⁻¹ = 1`. -/
theorem tangleForm_reidemeister_two (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (hR : R * Ring.inverse R = 1) (w : List (List Elementary)) (x y : Bool × Fin n) :
    tangleForm ρ R κ (w ++ [[.crossPos], [.crossNeg]]) [x, y] =
      tangleForm ρ R κ w [x, y] := by
  rw [show w ++ [[.crossPos], [.crossNeg]] =
      (w ++ [[.crossPos]]) ++ [[.crossNeg]] by simp,
    tangleForm_concat_two ρ R κ _ _ rfl]
  simp only [tangleForm_concat_two ρ R κ w [.crossPos] rfl]
  simp only [rowWeight, Elementary.ends, List.take, List.drop, pieceWeight, and_self, if_true,
    mul_one, Finset.mul_sum]
  rw [sum_sum_sum_sum_comm]
  have h : ∀ s t, ∑ u, ∑ v, legPair (strandWeight ρ y u) (strandWeight ρ x v) (Ring.inverse R) *
      (legPair (strandWeight ρ u t) (strandWeight ρ v s) R * tangleForm ρ R κ w [s, t]) =
      (if x = s then 1 else 0) * ((if y = t then 1 else 0) * tangleForm ρ R κ w [s, t]) := by
    intro s t
    have h0 := sum_legPair_mul_legPair ρ y x t s (Ring.inverse R) R
    rw [hR, Algebra.TensorProduct.one_def, legPair_tmul, strandWeight_one, strandWeight_one] at h0
    calc ∑ u, ∑ v, legPair (strandWeight ρ y u) (strandWeight ρ x v) (Ring.inverse R) *
          (legPair (strandWeight ρ u t) (strandWeight ρ v s) R * tangleForm ρ R κ w [s, t])
        = (∑ u, ∑ v, legPair (strandWeight ρ y u) (strandWeight ρ x v) (Ring.inverse R) *
          legPair (strandWeight ρ u t) (strandWeight ρ v s) R) * tangleForm ρ R κ w [s, t] := by
          simp only [Finset.sum_mul, mul_assoc]
      _ = _ := by
          rw [h0]
          ring
  simp only [h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- Two arcs that cross once, for `R = ∑ x i ⊗ y i`: the arc from the first to the third end passes
under and carries the second legs `y i`, the arc from the second to the fourth end passes over and
carries the first legs `x i`; each arc carries `κ` at its cap. -/
theorem tangleForm_crossed_caps_sum {ι : Type*} [Fintype ι]
    (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (x y : ι → A) (κ : A) (a d c f : Fin n) :
    tangleForm ρ (∑ i, x i ⊗ₜ[k] y i) κ [[.max, .max], [.id, .crossPos, .id]]
      [(true, a), (true, d), (false, c), (false, f)] =
      ∑ i, ρ (HopfAlgebra.antipode k (y i) * κ) c a * ρ (κ * x i) f d := by
  rw [show [[Elementary.max, .max], [.id, .crossPos, .id]] =
      [[.max, .max]] ++ [[.id, .crossPos, .id]] from rfl,
    tangleForm_concat_four ρ _ κ _ _ rfl]
  simp only [tangleForm_singleton ρ _ κ [.max, .max] rfl]
  simp only [rowWeight, Elementary.ends, List.take, List.drop, pieceWeight_id,
    pieceWeight_crossPos]
  simp only [ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, and_self, if_true,
    Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [strandWeight, and_self, ↓reduceIte, Bool.false_eq_true, and_true,
    Bool.true_eq_false, and_false, mul_zero, pieceWeight, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add, legPair_zero_left, legPair_zero_right]
  simp only [legPair_sum_tmul, LinearMap.coe_comp, AlgHom.coe_toLinearMap, Function.comp_apply,
    Matrix.entryLinearMap_apply, map_mul, Matrix.mul_apply, Finset.sum_mul]
  rw [sum_sum_sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i' _ => by ring

/-- Two arcs that cross once, for `R = x ⊗ y`: the arc from the first to the third end passes
under and carries `y`, the arc from the second to the fourth end passes over and carries `x`;
each arc carries `κ` at its cap. -/
theorem tangleForm_crossed_caps_tmul (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (x y κ : A)
    (a d c f : Fin n) :
    tangleForm ρ (x ⊗ₜ[k] y) κ [[.max, .max], [.id, .crossPos, .id]]
      [(true, a), (true, d), (false, c), (false, f)] =
      ρ (HopfAlgebra.antipode k y * κ) c a * ρ (κ * x) f d := by
  simpa using tangleForm_crossed_caps_sum ρ (fun _ : Unit => x) (fun _ => y) κ a d c f

/-- Two arcs that clasp, for `R = ∑ x i ⊗ y i`: the second arc passes over the first one and then
under it.  The first arc carries the elements `y j * x i` and the second arc carries the elements
`x j * y i`, the two legs of `R₂₁ R`. -/
theorem tangleForm_clasp_sum {ι : Type*} [Fintype ι] (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k)
    (x y : ι → A) (κ : A) (a₀ b₀ a₁ b₁ : Fin n) :
    tangleForm ρ (∑ i, x i ⊗ₜ[k] y i) κ
      [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id]]
      [(false, a₀), (true, b₀), (false, a₁), (true, b₁)] =
      ∑ i, ∑ j, ρ (y j * x i) a₀ b₀ * ρ (HopfAlgebra.antipode k (x j * y i)) a₁ b₁ := by
  rw [show [[Elementary.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id]] =
      ([[.max, .max]] ++ [[.id, .crossPos, .id]]) ++ [[.id, .crossPos, .id]] from rfl,
    tangleForm_concat_four ρ _ κ _ _ rfl]
  simp only [tangleForm_concat_four ρ _ κ [[.max, .max]] [.id, .crossPos, .id] rfl,
    tangleForm_singleton ρ _ κ [.max, .max] rfl]
  simp only [rowWeight, Elementary.ends, List.take, List.drop, pieceWeight_id,
    pieceWeight_crossPos]
  simp only [ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, and_self, if_true,
    Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [pieceWeight, Bool.true_eq_false, and_false, ↓reduceIte, and_true, strandWeight,
    and_self, Bool.false_eq_true, mul_zero, Finset.sum_const_zero, mul_ite, mul_one, ite_self,
    add_zero, zero_add, legPair_zero_left, legPair_zero_right]
  simp only [legPair_sum_tmul, LinearMap.coe_comp, AlgHom.coe_toLinearMap, Function.comp_apply,
    Matrix.entryLinearMap_apply, map_mul, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
    HopfAlgebra.antipode_mul_antidistrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  rw [sum_sum_sum_sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

/-- Two arcs that clasp, for any two-tensor `R = ∑ R' ⊗ R''`: the second arc passes over the first
one and then under it.  The form pairs the two legs of `R₂₁ R`: the first one with the matrix
coefficient of the module at the ends of the first arc, the second one with the matrix coefficient
of the dual module at the ends of the second arc. -/
theorem tangleForm_clasp (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (a₀ b₀ a₁ b₁ : Fin n) :
    tangleForm ρ R κ [[.max, .max], [.id, .crossPos, .id], [.id, .crossPos, .id]]
      [(false, a₀), (true, b₀), (false, a₁), (true, b₁)] =
      legPair (Matrix.entryLinearMap k k a₀ b₀ ∘ₗ ρ.toLinearMap) (dualCoeff ρ a₁ b₁)
        (TensorProduct.comm k A A R * R) := by
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset R
  rw [← Finset.sum_coe_sort s fun p => p.1 ⊗ₜ[k] p.2,
    tangleForm_clasp_sum ρ (fun i : s => i.1.1) (fun i : s => i.1.2)]
  simp only [map_sum, TensorProduct.comm_tmul, Finset.sum_mul, Finset.mul_sum,
    Algebra.TensorProduct.tmul_mul_tmul, legPair, LinearMap.mul'_apply, TensorProduct.map_tmul,
    dualCoeff, LinearMap.coe_comp, AlgHom.coe_toLinearMap, Function.comp_apply,
    Matrix.entryLinearMap_apply]

/-- A cap with a positive kink, for `R = ∑ x i ⊗ y i`: the form on the module and its dual is the
matrix of `∑ y i * κ * x i`, the action of the element `∑ R'' κ R'`. -/
theorem tangleForm_kink_sum {ι : Type*} [Fintype ι] (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k)
    (x y : ι → A) (κ : A) (a b : Fin n) :
    tangleForm ρ (∑ i, x i ⊗ₜ[k] y i) κ [[.max, .max], [.id, .crossPos, .id], [.id, .id, .min]]
      [(false, a), (true, b)] = ρ (∑ i, y i * κ * x i) a b := by
  rw [show [[Elementary.max, .max], [.id, .crossPos, .id], [.id, .id, .min]] =
      ([[.max, .max]] ++ [[.id, .crossPos, .id]]) ++ [[.id, .id, .min]] from rfl,
    tangleForm_concat_four ρ _ κ _ _ rfl]
  simp only [tangleForm_concat_four ρ _ κ [[.max, .max]] [.id, .crossPos, .id] rfl,
    tangleForm_singleton ρ _ κ [.max, .max] rfl]
  simp only [rowWeight, Elementary.ends, List.take, List.drop, pieceWeight_id,
    pieceWeight_crossPos]
  simp only [ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, and_self, if_true,
    Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [pieceWeight, Bool.true_eq_false, and_false, ↓reduceIte, and_true, strandWeight,
    and_self, Bool.false_eq_true, mul_zero, Finset.sum_const_zero,
    zero_mul, mul_ite, mul_one, ite_self, add_zero, ite_mul, one_mul,
    Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, zero_add, legPair_zero_left,
    legPair_zero_right]
  simp only [legPair_sum_tmul, LinearMap.coe_comp, AlgHom.coe_toLinearMap, Function.comp_apply,
    Matrix.entryLinearMap_apply, map_sum, map_mul, Matrix.sum_apply, Matrix.mul_apply,
    Finset.sum_mul]
  rw [sum_sum_sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => by ring

/-- A cap with a positive kink, for any two-tensor `R = ∑ R' ⊗ R''`: the form on the module and
its dual is the matrix of the element `∑ R'' κ R'`. -/
theorem tangleForm_kink (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (a b : Fin n) :
    tangleForm ρ R κ [[.max, .max], [.id, .crossPos, .id], [.id, .id, .min]]
      [(false, a), (true, b)] =
      ρ (LinearMap.mul' k A (TensorProduct.comm k A A R * κ ⊗ₜ[k] (1 : A))) a b := by
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset R
  rw [← Finset.sum_coe_sort s fun p => p.1 ⊗ₜ[k] p.2,
    tangleForm_kink_sum ρ (fun i : s => i.1.1) (fun i : s => i.1.2)]
  simp [map_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.mul'_apply]

/-- A cap with a positive kink that turns the other way, for any two-tensor `R = ∑ R' ⊗ R''`: the
form on the module and its dual is the matrix of the element `∑ R' S(κ) R''`. -/
theorem tangleForm_kink_right (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (a b : Fin n) :
    tangleForm ρ R κ [[.max], [.id, .max, .id], [.id, .id, .crossPos], [.id, .min, .id]]
      [(false, a), (true, b)] =
      ρ (LinearMap.mul' k A (R * HopfAlgebra.antipode k κ ⊗ₜ[k] (1 : A))) a b := by
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset R
  rw [← Finset.sum_coe_sort s fun p => p.1 ⊗ₜ[k] p.2,
    show [[Elementary.max], [.id, .max, .id], [.id, .id, .crossPos], [.id, .min, .id]] =
      (([[.max]] ++ [[.id, .max, .id]]) ++ [[.id, .id, .crossPos]]) ++ [[.id, .min, .id]]
      from rfl, tangleForm_concat_four ρ _ κ _ _ rfl]
  simp only [tangleForm_concat_four ρ _ κ ([[.max]] ++ [[.id, .max, .id]])
      [.id, .id, .crossPos] rfl,
    tangleForm_concat_two ρ _ κ [[.max]] [.id, .max, .id] rfl,
    tangleForm_singleton ρ _ κ [.max] rfl]
  simp only [rowWeight, Elementary.ends, List.take, List.drop, pieceWeight_id,
    pieceWeight_crossPos]
  simp only [ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, and_self, if_true,
    Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [pieceWeight, Bool.true_eq_false, and_false, ↓reduceIte, and_true, strandWeight,
    and_self, Bool.false_eq_true, mul_zero, Finset.sum_const_zero, zero_mul, mul_ite, mul_one,
    ite_self, add_zero, Finset.sum_ite_eq, Finset.mem_univ, zero_add, legPair_zero_left,
    legPair_zero_right]
  simp only [legPair_sum_tmul, LinearMap.coe_comp, AlgHom.coe_toLinearMap, Function.comp_apply,
    Matrix.entryLinearMap_apply, map_sum, map_mul, Matrix.sum_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.mul'_apply,
    mul_one]
  rw [sum_sum_sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by ring

/-- The first Reidemeister move of framed links.  In a ribbon Hopf algebra `(A, R, κ)`, where `R`
is a universal R-matrix, `κ` is pivotal and `κ² = u S(u)⁻¹`, the two caps with a positive kink,
which turn in opposite ways, have the same form: the matrix of the twist
`ν = ∑ R'' κ R' = ∑ R' κ⁻¹ R''`. -/
theorem tangleForm_kink_right_eq_kink {R : A ⊗[k] A} {κ : A} (hR : IsUniversalRMatrix k R)
    (hκ : IsPivotalElem k κ)
    (hsq : κ * κ * HopfAlgebra.antipode k (drinfeldElement k R) = drinfeldElement k R)
    (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (a b : Fin n) :
    tangleForm ρ R κ [[.max], [.id, .max, .id], [.id, .id, .crossPos], [.id, .min, .id]]
        [(false, a), (true, b)] =
      tangleForm ρ R κ [[.max, .max], [.id, .crossPos, .id], [.id, .id, .min]]
        [(false, a), (true, b)] := by
  rw [tangleForm_kink_right, tangleForm_kink, (hR.mul'_comm_mul_tmul_one_eq hκ hsq).2.1]

end Hopf
