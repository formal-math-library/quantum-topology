/-
The third Reidemeister move for the linear form of a tangle diagram.
-/
import Canon.Lemmas.Hopf.RMatrix
import Canon.Lemmas.Hopf.TangleFormValues

/-!
# The third Reidemeister move for the form of a tangle diagram

For a universal R-matrix `R` the state sum `Hopf.tangleForm` does not change under the third
Reidemeister move, on three strands that are directed in any way and below any diagram.  Three
positive crossings on three strands pair the three strands with a product of the three-tensors
`R₁₂`, `R₁₃`, `R₂₃`, and the two sides of the move give the two sides of the quantum Yang–Baxter
equation `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂`.

* `Hopf.legTriple φ ψ χ`: the value of three linear forms on a three-tensor.
* `Hopf.sum_legTriple_mul_legTriple`: on three stacked strands the three-tensors multiply.
* `Hopf.tangleForm_reidemeister_three`: the move on the three left strands of four.
-/

namespace Hopf

open TensorProduct Diagram

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {n : ℕ}

/-! ### Three linear forms on a three-tensor -/

/-- The value `(φ ⊗ ψ ⊗ χ)(X) = ∑ φ (X') ψ (X'') χ (X''')` of three linear forms on a
three-tensor `X = ∑ X' ⊗ X'' ⊗ X'''`, as a linear form in `X`. -/
def legTriple (φ ψ χ : A →ₗ[k] k) : (A ⊗[k] A) ⊗[k] A →ₗ[k] k :=
  LinearMap.mul' k k ∘ₗ TensorProduct.map (LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ) χ

/-- Three linear forms on a pure three-tensor. -/
theorem legTriple_tmul (φ ψ χ : A →ₗ[k] k) (a b c : A) :
    legTriple φ ψ χ ((a ⊗ₜ[k] b) ⊗ₜ[k] c) = φ a * ψ b * χ c := by
  simp [legTriple]

/-- Three linear forms on `X₁₂`: the first two are paired with `X` and the third with `1`. -/
theorem legTriple_leg12 (φ ψ χ : A →ₗ[k] k) (X : A ⊗[k] A) :
    legTriple φ ψ χ (leg12 k X) = legPair φ ψ X * χ 1 := by
  simp [legTriple, leg12_apply, legPair]

/-- Three linear forms on `X₁₃`: the outer two are paired with `X` and the middle one
with `1`. -/
theorem legTriple_leg13 (φ ψ χ : A →ₗ[k] k) (X : A ⊗[k] A) :
    legTriple φ ψ χ (leg13 k X) = ψ 1 * legPair φ χ X := by
  induction X using TensorProduct.induction_on with
  | zero => simp [legPair]
  | tmul a b => rw [leg13_tmul, legTriple_tmul, legPair_tmul]; ring
  | add x y hx hy => rw [map_add, map_add, hx, hy, legPair_add, mul_add]

/-- Three linear forms on `X₂₃`: the last two are paired with `X` and the first with `1`. -/
theorem legTriple_leg23 (φ ψ χ : A →ₗ[k] k) (X : A ⊗[k] A) :
    legTriple φ ψ χ (leg23 k X) = φ 1 * legPair ψ χ X := by
  induction X using TensorProduct.induction_on with
  | zero => simp [legPair]
  | tmul a b => rw [leg23_tmul, legTriple_tmul, legPair_tmul]; ring
  | add x y hx hy => rw [map_add, map_add, hx, hy, legPair_add, mul_add]

/-- Three stacked strands: summing over the states in the middle of three strands that carry the
legs of `X` on their lower parts and the legs of `Y` on their upper parts gives the legs of
`Y * X`. -/
theorem sum_legTriple_mul_legTriple (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k)
    (p₀ p₁ p₂ q₀ q₁ q₂ : Bool × Fin n) (X Y : (A ⊗[k] A) ⊗[k] A) :
    ∑ a, ∑ b, ∑ c,
        legTriple (strandWeight ρ p₀ a) (strandWeight ρ p₁ b) (strandWeight ρ p₂ c) X *
          legTriple (strandWeight ρ a q₀) (strandWeight ρ b q₁) (strandWeight ρ c q₂) Y =
      legTriple (strandWeight ρ p₀ q₀) (strandWeight ρ p₁ q₁) (strandWeight ρ p₂ q₂) (Y * X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X₁ X₂ h₁ h₂ => simp only [mul_add, map_add, add_mul, Finset.sum_add_distrib, h₁, h₂]
  | tmul x c =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x₁ x₂ h₁ h₂ =>
      simp only [TensorProduct.add_tmul, mul_add, map_add, add_mul, Finset.sum_add_distrib, h₁, h₂]
    | tmul a b =>
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | add Y₁ Y₂ h₁ h₂ => simp only [mul_add, map_add, add_mul, Finset.sum_add_distrib, h₁, h₂]
      | tmul y c' =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add y₁ y₂ h₁ h₂ =>
          simp only [TensorProduct.add_tmul, mul_add, map_add, add_mul, Finset.sum_add_distrib,
            h₁, h₂]
        | tmul a' b' =>
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            legTriple_tmul, ← sum_strandWeight_mul ρ p₀ q₀ a a',
            ← sum_strandWeight_mul ρ p₁ q₁ b b', ← sum_strandWeight_mul ρ p₂ q₂ c c']
          rw [Finset.sum_mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [legTriple_tmul, legTriple_tmul]
          ring

/-! ### Rows with a crossing on three strands -/

/-- The entry of a positive crossing on the first two of three strands, for the states `l` of the
lower ends and `u` of the upper ends. -/
private noncomputable def crossLeft (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A)
    (l u : (Bool × Fin n) × (Bool × Fin n) × (Bool × Fin n)) : k :=
  legPair (strandWeight ρ l.1 u.2.1) (strandWeight ρ l.2.1 u.1) R * strandWeight ρ l.2.2 u.2.2 1

/-- The entry of a positive crossing on the last two of three strands, for the states `l` of the
lower ends and `u` of the upper ends. -/
private noncomputable def crossRight (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A)
    (l u : (Bool × Fin n) × (Bool × Fin n) × (Bool × Fin n)) : k :=
  strandWeight ρ l.1 u.1 1 * legPair (strandWeight ρ l.2.1 u.2.2) (strandWeight ρ l.2.2 u.2.1) R

/-- The weight of the row with a positive crossing on the first two of four strands is `crossLeft`
of the states of the first three strands, times `1` if the two states of the fourth strand agree and
`0` otherwise. -/
private theorem rowWeight_crossPos_id_id (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A)
    (κ : A) (l₀ l₁ l₂ l₃ u₀ u₁ u₂ u₃ : Bool × Fin n) :
    rowWeight ρ R κ [.crossPos, .id, .id] [l₀, l₁, l₂, l₃] [u₀, u₁, u₂, u₃] =
      crossLeft ρ R (l₀, l₁, l₂) (u₀, u₁, u₂) * if l₃ = u₃ then 1 else 0 := by
  simp [rowWeight, Elementary.ends, pieceWeight, crossLeft, strandWeight_one]

/-- The weight of the row with a positive crossing on the second and the third of four strands is
`crossRight` of the states of the first three strands, times `1` if the two states of the fourth
strand agree and `0` otherwise. -/
private theorem rowWeight_id_crossPos_id (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A)
    (κ : A) (l₀ l₁ l₂ l₃ u₀ u₁ u₂ u₃ : Bool × Fin n) :
    rowWeight ρ R κ [.id, .crossPos, .id] [l₀, l₁, l₂, l₃] [u₀, u₁, u₂, u₃] =
      crossRight ρ R (l₀, l₁, l₂) (u₀, u₁, u₂) * if l₃ = u₃ then 1 else 0 := by
  simp [rowWeight, Elementary.ends, pieceWeight, crossRight, strandWeight_one]

/-- A sum over triples, as an iterated sum. -/
private theorem sum_triple {α : Type*} [Fintype α] (F : α × α × α → k) :
    ∑ u, F u = ∑ a, ∑ b, ∑ c, F (a, b, c) := by
  simp only [Fintype.sum_prod_type]

/-- Two triple sums may be exchanged. -/
private theorem sum_triple_comm {α : Type*} [Fintype α] (F : α → α → α → α → α → α → k) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F a b c d e f =
      ∑ d, ∑ e, ∑ f, ∑ a, ∑ b, ∑ c, F a b c d e f := by
  have h := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (u v : α × α × α) => F u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2)
  simpa only [sum_triple] using h

/-- A triple sum may be read with its last variable first. -/
private theorem sum_rotate {α : Type*} [Fintype α] (F : α → α → α → k) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c := by
  calc ∑ a, ∑ b, ∑ c, F a b c
      = ∑ a, ∑ c, ∑ b, F a b c := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, F a b c := Finset.sum_comm

/-- The crossings `σ₁ σ₂ σ₁` on three strands, read from the bottom: the strands from the first,
second and third lower end are paired with the legs of `R₂₃ R₁₃ R₁₂`. -/
private theorem sum_crossLeft_crossRight_crossLeft (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k)
    (R : A ⊗[k] A) (x t : (Bool × Fin n) × (Bool × Fin n) × (Bool × Fin n)) :
    ∑ u, ∑ v, crossLeft ρ R x u * crossRight ρ R u v * crossLeft ρ R v t =
      legTriple (strandWeight ρ x.1 t.2.2) (strandWeight ρ x.2.1 t.2.1) (strandWeight ρ x.2.2 t.1)
        (leg23 k R * leg13 k R * leg12 k R) := by
  obtain ⟨x₀, x₁, x₂⟩ := x
  obtain ⟨t₀, t₁, t₂⟩ := t
  have h1 : ∀ v₀ v₁ v₂ : Bool × Fin n, ∑ u₀, ∑ u₁, ∑ u₂,
      crossLeft ρ R (x₀, x₁, x₂) (u₀, u₁, u₂) * crossRight ρ R (u₀, u₁, u₂) (v₀, v₁, v₂) =
      legTriple (strandWeight ρ x₀ v₂) (strandWeight ρ x₁ v₀) (strandWeight ρ x₂ v₁)
        (leg13 k R * leg12 k R) := by
    intro v₀ v₁ v₂
    rw [Finset.sum_comm, ← sum_legTriple_mul_legTriple]
    simp only [legTriple_leg12, legTriple_leg13, crossLeft, crossRight]
  have h2 : ∑ v₀, ∑ v₁, ∑ v₂,
      legTriple (strandWeight ρ x₀ v₂) (strandWeight ρ x₁ v₀) (strandWeight ρ x₂ v₁)
        (leg13 k R * leg12 k R) * crossLeft ρ R (v₀, v₁, v₂) (t₀, t₁, t₂) =
      legTriple (strandWeight ρ x₀ t₂) (strandWeight ρ x₁ t₁) (strandWeight ρ x₂ t₀)
        (leg23 k R * (leg13 k R * leg12 k R)) := by
    rw [sum_rotate, ← sum_legTriple_mul_legTriple]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    rw [legTriple_leg23, crossLeft, mul_comm (legPair _ _ _)]
  simp only [sum_triple]
  rw [sum_triple_comm]
  simp only [← Finset.sum_mul, h1]
  rw [h2, mul_assoc]

/-- The crossings `σ₂ σ₁ σ₂` on three strands, read from the bottom: the strands from the first,
second and third lower end are paired with the legs of `R₁₂ R₁₃ R₂₃`. -/
private theorem sum_crossRight_crossLeft_crossRight (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k)
    (R : A ⊗[k] A) (x t : (Bool × Fin n) × (Bool × Fin n) × (Bool × Fin n)) :
    ∑ u, ∑ v, crossRight ρ R x u * crossLeft ρ R u v * crossRight ρ R v t =
      legTriple (strandWeight ρ x.1 t.2.2) (strandWeight ρ x.2.1 t.2.1) (strandWeight ρ x.2.2 t.1)
        (leg12 k R * leg13 k R * leg23 k R) := by
  obtain ⟨x₀, x₁, x₂⟩ := x
  obtain ⟨t₀, t₁, t₂⟩ := t
  have h1 : ∀ v₀ v₁ v₂ : Bool × Fin n, ∑ u₀, ∑ u₁, ∑ u₂,
      crossRight ρ R (x₀, x₁, x₂) (u₀, u₁, u₂) * crossLeft ρ R (u₀, u₁, u₂) (v₀, v₁, v₂) =
      legTriple (strandWeight ρ x₀ v₁) (strandWeight ρ x₁ v₂) (strandWeight ρ x₂ v₀)
        (leg13 k R * leg23 k R) := by
    intro v₀ v₁ v₂
    rw [← sum_legTriple_mul_legTriple]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [legTriple_leg23, legTriple_leg13, crossLeft, crossRight]
    ring
  have h2 : ∑ v₀, ∑ v₁, ∑ v₂,
      legTriple (strandWeight ρ x₀ v₁) (strandWeight ρ x₁ v₂) (strandWeight ρ x₂ v₀)
        (leg13 k R * leg23 k R) * crossRight ρ R (v₀, v₁, v₂) (t₀, t₁, t₂) =
      legTriple (strandWeight ρ x₀ t₂) (strandWeight ρ x₁ t₁) (strandWeight ρ x₂ t₀)
        (leg12 k R * (leg13 k R * leg23 k R)) := by
    rw [← sum_rotate, ← sum_legTriple_mul_legTriple]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    rw [legTriple_leg12, crossRight]
    ring
  simp only [sum_triple]
  rw [sum_triple_comm]
  simp only [← Finset.sum_mul, h1]
  rw [h2, mul_assoc]

/-! ### The move -/

/-- A row on four strands, whose fourth strand is vertical, below a diagram: the form is the sum
over the states `u` of the three strands above the row of the entry of the row times the form of
the diagram. -/
private theorem tangleForm_row (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A) (κ : A)
    (w : List (List Elementary)) (r : List Elementary)
    (K : (Bool × Fin n) × (Bool × Fin n) × (Bool × Fin n) →
      (Bool × Fin n) × (Bool × Fin n) × (Bool × Fin n) → k)
    (h : simpleEnds r true = 4)
    (hK : ∀ l₀ l₁ l₂ l₃ u₀ u₁ u₂ u₃, rowWeight ρ R κ r [l₀, l₁, l₂, l₃] [u₀, u₁, u₂, u₃] =
      K (l₀, l₁, l₂) (u₀, u₁, u₂) * if l₃ = u₃ then 1 else 0)
    (x₀ x₁ x₂ x₃ : Bool × Fin n) :
    tangleForm ρ R κ (w ++ [r]) [x₀, x₁, x₂, x₃] =
      ∑ u, K (x₀, x₁, x₂) u * tangleForm ρ R κ w [u.1, u.2.1, u.2.2, x₃] := by
  rw [tangleForm_concat_four ρ R κ w r h, sum_triple]
  simp only [hK, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]

/-- Three rows on four strands, whose fourth strand is vertical, below a diagram: the form is the
sum over the states `t` of the three strands above the rows of the composite of the entries of
the rows times the form of the diagram. -/
private theorem tangleForm_three_rows (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (R : A ⊗[k] A)
    (κ : A) (w : List (List Elementary)) (r₁ r₂ r₃ : List Elementary)
    (K₁ K₂ K₃ : (Bool × Fin n) × (Bool × Fin n) × (Bool × Fin n) →
      (Bool × Fin n) × (Bool × Fin n) × (Bool × Fin n) → k)
    (h₁ : simpleEnds r₁ true = 4) (h₂ : simpleEnds r₂ true = 4) (h₃ : simpleEnds r₃ true = 4)
    (hK₁ : ∀ l₀ l₁ l₂ l₃ u₀ u₁ u₂ u₃, rowWeight ρ R κ r₁ [l₀, l₁, l₂, l₃] [u₀, u₁, u₂, u₃] =
      K₁ (l₀, l₁, l₂) (u₀, u₁, u₂) * if l₃ = u₃ then 1 else 0)
    (hK₂ : ∀ l₀ l₁ l₂ l₃ u₀ u₁ u₂ u₃, rowWeight ρ R κ r₂ [l₀, l₁, l₂, l₃] [u₀, u₁, u₂, u₃] =
      K₂ (l₀, l₁, l₂) (u₀, u₁, u₂) * if l₃ = u₃ then 1 else 0)
    (hK₃ : ∀ l₀ l₁ l₂ l₃ u₀ u₁ u₂ u₃, rowWeight ρ R κ r₃ [l₀, l₁, l₂, l₃] [u₀, u₁, u₂, u₃] =
      K₃ (l₀, l₁, l₂) (u₀, u₁, u₂) * if l₃ = u₃ then 1 else 0)
    (x₀ x₁ x₂ x₃ : Bool × Fin n) :
    tangleForm ρ R κ (w ++ [r₁, r₂, r₃]) [x₀, x₁, x₂, x₃] =
      ∑ t, (∑ u, ∑ v, K₃ (x₀, x₁, x₂) u * K₂ u v * K₁ v t) *
        tangleForm ρ R κ w [t.1, t.2.1, t.2.2, x₃] := by
  rw [show w ++ [r₁, r₂, r₃] = ((w ++ [r₁]) ++ [r₂]) ++ [r₃] by simp,
    tangleForm_row ρ R κ _ r₃ K₃ h₃ hK₃]
  simp only [tangleForm_row ρ R κ (w ++ [r₁]) r₂ K₂ h₂ hK₂, tangleForm_row ρ R κ w r₁ K₁ h₁ hK₁,
    Finset.mul_sum, Finset.sum_mul]
  calc ∑ u, ∑ v, ∑ t, K₃ (x₀, x₁, x₂) u * (K₂ u v * (K₁ v t *
        tangleForm ρ R κ w [t.1, t.2.1, t.2.2, x₃]))
      = ∑ u, ∑ t, ∑ v, K₃ (x₀, x₁, x₂) u * (K₂ u v * (K₁ v t *
        tangleForm ρ R κ w [t.1, t.2.1, t.2.2, x₃])) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ t, ∑ u, ∑ v, K₃ (x₀, x₁, x₂) u * (K₂ u v * (K₁ v t *
        tangleForm ρ R κ w [t.1, t.2.1, t.2.2, x₃])) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun v _ => by ring

/-- Reidemeister III: for a universal R-matrix `R`, the crossings `σ₁ σ₂ σ₁` and `σ₂ σ₁ σ₂` on
the three left strands of four, below any diagram with four lower ends, have the same form. -/
theorem tangleForm_reidemeister_three {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (κ : A) (w : List (List Elementary))
    (x₀ x₁ x₂ x₃ : Bool × Fin n) :
    tangleForm ρ R κ
        (w ++ [[.crossPos, .id, .id], [.id, .crossPos, .id], [.crossPos, .id, .id]])
        [x₀, x₁, x₂, x₃] =
      tangleForm ρ R κ
        (w ++ [[.id, .crossPos, .id], [.crossPos, .id, .id], [.id, .crossPos, .id]])
        [x₀, x₁, x₂, x₃] := by
  rw [tangleForm_three_rows ρ R κ w _ _ _ (crossLeft ρ R) (crossRight ρ R) (crossLeft ρ R)
      rfl rfl rfl (rowWeight_crossPos_id_id ρ R κ) (rowWeight_id_crossPos_id ρ R κ)
      (rowWeight_crossPos_id_id ρ R κ),
    tangleForm_three_rows ρ R κ w _ _ _ (crossRight ρ R) (crossLeft ρ R) (crossRight ρ R)
      rfl rfl rfl (rowWeight_id_crossPos_id ρ R κ) (rowWeight_crossPos_id_id ρ R κ)
      (rowWeight_id_crossPos_id ρ R κ)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [sum_crossLeft_crossRight_crossLeft, sum_crossRight_crossLeft_crossRight, hR.yangBaxter]

end Hopf
