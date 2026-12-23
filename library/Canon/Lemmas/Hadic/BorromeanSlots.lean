/-
The universal invariant of a diagram with the beads of the Borromean bottom tangle.
-/
import Canon.Lemmas.Hadic.SlotElement
import Canon.Lemmas.Hopf.BeadBaseChange

/-!
# The universal invariant of a diagram with the beads of the Borromean bottom tangle

Habiro's Borromean bottom tangle has three components and six crossings.  Along its components
there are fourteen slots: the first component meets the crossings `5`, `2`, `6`, `1`, the second
one the crossings `1`, `4`, `2`, `3`, and the third one the crossing `3`, a maximum, the crossing
`6`, a minimum and the crossings `4`, `5`, for the numbering of the crossings in Habiro's
formula.  This file evaluates the product of beads `Hadic.beadProduct` of any sliced
diagram with this list of slots, for a two-tensor given as a finite sum of pure tensors.

## Main results

* `Hadic.universalInvariant_sum_of_beadSlots_eq`: for `R = ∑ α ⊗ β` the universal invariant is
  the sum, over six summands of `R`, of
  `S(α₅) β₂ S(α₆) S(β₁) ⊗ α₁ β₄ α₂ S(β₃) ⊗ α₃ g⁻¹ S(β₆) g α₄ β₅`.
* `Hadic.sum_toCompletion_tprod_of_sum_tmul_eq`: a relation between two expressions of a
  two-tensor passes to sums of pure tensors of order three.
* `Hadic.universalInvariant_eq_one_of_beadSlots_eq_of_mul_self`: in a commutative algebra, for
  the identity in the place of the antipode and a two-tensor `R` with `R² = 1`, the universal
  invariant is `1`.
-/

open PowerSeries TensorProduct Diagram.Sliced

namespace Hadic

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- The fourteen slots along the three components of the Borromean bottom tangle, each with
its component and its bead.  A crossing is named by its row and its place in the row, and comes
with three marks: second leg, inverse two-tensor, strand directed upwards.  With Habiro's
numbering of the crossings, `(7, 1)`, `(3, 2)`, `(7, 2)`, `(5, 1)`, `(3, 1)`, `(5, 2)` are the
crossings `1`, …, `6`. -/
abbrev borromeanSlots : List (ℕ × Bead) :=
  [(0, Sum.inl ((3, 1), false, false, true)), (0, Sum.inl ((3, 2), true, false, false)),
    (0, Sum.inl ((5, 2), false, false, true)), (0, Sum.inl ((7, 1), true, false, true)),
    (1, Sum.inl ((7, 1), false, false, false)), (1, Sum.inl ((5, 1), true, false, false)),
    (1, Sum.inl ((3, 2), false, false, false)), (1, Sum.inl ((7, 2), true, false, true)),
    (2, Sum.inl ((7, 2), false, false, false)), (2, Sum.inr true),
    (2, Sum.inl ((5, 2), true, false, true)), (2, Sum.inr false),
    (2, Sum.inl ((5, 1), false, false, false)), (2, Sum.inl ((3, 1), true, false, false))]

/-- The multiplication along the three strands, for the slots of the Borromean bottom tangle.
Let `aᵢ ⊗ bᵢ` be placed at the `i`-th crossing, `h'` at the maximum and `h` at the minimum of
the third strand.  The result is
`S(a₅) b₂ S(a₆) S(b₁) ⊗ a₁ b₄ a₂ S(b₃) ⊗ a₃ h' S(b₆) h a₄ b₅`. -/
theorem lift_beadMul_borromeanSlots (S : A →ₗ[k⟦X⟧] A)
    (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ a₅ b₅ a₆ b₆ h h' : A) :
    PiTensorProduct.lift (Hopf.beadMul k⟦X⟧ S 3 14 borromeanSlots)
      (placePair k 14 0 13 (a₅ ⊗ₜ[k⟦X⟧] b₅) * placePair k 14 2 10 (a₆ ⊗ₜ[k⟦X⟧] b₆) *
        placePair k 14 4 3 (a₁ ⊗ₜ[k⟦X⟧] b₁) * placePair k 14 6 1 (a₂ ⊗ₜ[k⟦X⟧] b₂) *
        placePair k 14 8 7 (a₃ ⊗ₜ[k⟦X⟧] b₃) * PiTensorProduct.tprod k⟦X⟧ (Pi.mulSingle 9 h') *
        PiTensorProduct.tprod k⟦X⟧ (Pi.mulSingle 11 h) * placePair k 14 12 5 (a₄ ⊗ₜ[k⟦X⟧] b₄)) =
      PiTensorProduct.tprod k⟦X⟧
        ![S a₅ * b₂ * S a₆ * S b₁, a₁ * b₄ * a₂ * S b₃, a₃ * h' * S b₆ * h * a₄ * b₅] := by
  simp only [placePair, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
    AlgHom.toLinearMap_apply, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod, lift_beadMul_tprod_eq_prod]
  simp [List.ofFn_succ, Hopf.slotMap, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod, ← Pi.mulSingle_mul, mul_assoc]
  congr 1
  ext i
  fin_cases i <;> simp

/-- The product of the elements in the fourteen slots of the Borromean bottom tangle: the
two-tensor placed at each of the six crossings, `ginv` at the maximum and `g` at the minimum of
the third strand. -/
theorem prod_slotElement_borromeanSlots (R Rinv : completedTensor k A A) (g ginv : A) :
    (List.ofFn (slotElement k R Rinv g ginv 14 borromeanSlots)).prod =
      completionLinearMap k (placePair k 14 0 13) R *
        completionLinearMap k (placePair k 14 2 10) R *
        completionLinearMap k (placePair k 14 4 3) R *
        completionLinearMap k (placePair k 14 6 1) R *
        completionLinearMap k (placePair k 14 8 7) R *
        toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ (Pi.mulSingle 9 ginv)) *
        toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ (Pi.mulSingle 11 g)) *
        completionLinearMap k (placePair k 14 12 5) R := by
  have e : ∀ F : Fin 14 → completedPower k A 14, List.ofFn F =
      [F 0, F 1, F 2, F 3, F 4, F 5, F 6, F 7, F 8, F 9, F 10, F 11, F 12, F 13] := fun F => rfl
  have h₁ := fun p q i c anti => slotElement_of_firstLeg k R Rinv g ginv
    (slots := borromeanSlots) (N := 14) p q (i := i) (c := c) (inv := false) (anti := anti)
  have h₂ := fun p i c anti => slotElement_of_secondLeg k R Rinv g ginv
    (slots := borromeanSlots) (N := 14) p (i := i) (c := c) (inv := false) (anti := anti)
  have h₃ := fun p inv => slotElement_of_bead k R Rinv g ginv
    (slots := borromeanSlots) (N := 14) p (i := 2) (inv := inv)
  rw [e]
  simp only [h₁ 0 13 0 (3, 1) true rfl rfl, h₂ 1 0 (3, 2) false rfl,
    h₁ 2 10 0 (5, 2) true rfl rfl, h₂ 3 0 (7, 1) true rfl,
    h₁ 4 3 1 (7, 1) false rfl rfl, h₂ 5 1 (5, 1) false rfl,
    h₁ 6 1 1 (3, 2) false rfl rfl, h₂ 7 1 (7, 2) true rfl,
    h₁ 8 7 2 (7, 2) false rfl rfl, h₃ 9 true rfl,
    h₂ 10 2 (5, 2) true rfl, h₃ 11 false rfl,
    h₁ 12 5 2 (5, 1) false rfl rfl, h₂ 13 2 (3, 1) false rfl,
    List.prod_cons, List.prod_nil, mul_one, one_mul, PiTensorProduct.singleAlgHom_apply, if_true,
    Bool.false_eq_true, if_false, mul_assoc]
  rfl

/-- The universal invariant of a sliced diagram with the slots of the Borromean bottom tangle,
for a two-tensor `R = ∑ α ⊗ β` given as a finite sum of pure tensors: the sum, over six summands
`α₁ ⊗ β₁`, …, `α₆ ⊗ β₆` of `R`, of
`S(α₅) β₂ S(α₆) S(β₁) ⊗ α₁ β₄ α₂ S(β₃) ⊗ α₃ g⁻¹ S(β₆) g α₄ β₅`. -/
theorem universalInvariant_sum_of_beadSlots_eq {w : List (List Diagram.Elementary)}
    (hw : Hopf.beadSlots (bottomBeads w 3) = borromeanSlots) (S : A →ₗ[k⟦X⟧] A) {ι : Type*}
    (s : Finset ι) (a b : ι → A) (g : A) :
    beadProduct k S (∑ i ∈ s, tmul k (a i) (b i)) g 3
      (bottomBeads w 3) =
      ∑ i₁ ∈ s, ∑ i₂ ∈ s, ∑ i₃ ∈ s, ∑ i₄ ∈ s, ∑ i₅ ∈ s, ∑ i₆ ∈ s,
        toCompletion k _ (PiTensorProduct.tprod k⟦X⟧
          ![S (a i₅) * b i₂ * S (a i₆) * S (b i₁), a i₁ * b i₄ * a i₂ * S (b i₃),
            a i₃ * Ring.inverse g * S (b i₆) * g * a i₄ * b i₅]) := by
  have key : ∀ i₁ i₂ i₃ i₄ i₅ i₆ : ι,
      toCompletion k _ (PiTensorProduct.tprod k⟦X⟧
        ![S (a i₅) * b i₂ * S (a i₆) * S (b i₁), a i₁ * b i₄ * a i₂ * S (b i₃),
          a i₃ * Ring.inverse g * S (b i₆) * g * a i₄ * b i₅]) =
      completionLinearMap k (PiTensorProduct.lift (Hopf.beadMul k⟦X⟧ S 3 14 borromeanSlots))
        (toCompletion k _ (placePair k 14 0 13 (a i₅ ⊗ₜ[k⟦X⟧] b i₅)) *
          toCompletion k _ (placePair k 14 2 10 (a i₆ ⊗ₜ[k⟦X⟧] b i₆)) *
          toCompletion k _ (placePair k 14 4 3 (a i₁ ⊗ₜ[k⟦X⟧] b i₁)) *
          toCompletion k _ (placePair k 14 6 1 (a i₂ ⊗ₜ[k⟦X⟧] b i₂)) *
          toCompletion k _ (placePair k 14 8 7 (a i₃ ⊗ₜ[k⟦X⟧] b i₃)) *
          toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ (Pi.mulSingle 9 (Ring.inverse g))) *
          toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ (Pi.mulSingle 11 g)) *
          toCompletion k _ (placePair k 14 12 5 (a i₄ ⊗ₜ[k⟦X⟧] b i₄))) := by
    intro i₁ i₂ i₃ i₄ i₅ i₆
    rw [← lift_beadMul_borromeanSlots, ← completionLinearMap_toCompletion]
    simp only [map_mul]
  rw [beadProduct_eq_prod_slotElement k S _ g (N := 14) hw rfl, prod_slotElement_borromeanSlots]
  simp only [map_sum, tmul, completionLinearMap_toCompletion]
  simp only [key, ← map_sum, ← Finset.mul_sum, ← Finset.sum_mul]

/-- A relation between two expressions of a two-tensor as finite sums of pure tensors passes to
the sums of the pure tensors of order three with the images of the factors, under two linear
maps, in the first and the third place. -/
theorem sum_toCompletion_tprod_of_sum_tmul_eq {ι κ : Type*} {s : Finset ι} {s' : Finset κ}
    {x y : ι → A} {x' y' : κ → A}
    (h : ∑ i ∈ s, tmul k (x i) (y i) = ∑ j ∈ s', tmul k (x' j) (y' j))
    (φ ψ : A →ₗ[k⟦X⟧] A) (d : A) :
    ∑ i ∈ s, toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ ![φ (x i), d, ψ (y i)]) =
      ∑ j ∈ s', toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ ![φ (x' j), d, ψ (y' j)]) := by
  obtain ⟨F, hF⟩ : ∃ F : A ⊗[k⟦X⟧] A →ₗ[k⟦X⟧] ⨂[k⟦X⟧] _ : Fin 3, A, ∀ u v : A,
      F (u ⊗ₜ[k⟦X⟧] v) = PiTensorProduct.tprod k⟦X⟧ ![φ u, d, ψ v] := by
    refine ⟨LinearMap.mul' k⟦X⟧ (⨂[k⟦X⟧] _ : Fin 3, A) ∘ₗ TensorProduct.map
      (LinearMap.mulRight k⟦X⟧ (PiTensorProduct.tprod k⟦X⟧ (Pi.mulSingle (1 : Fin 3) d)) ∘ₗ
        (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 0).toLinearMap ∘ₗ φ)
      ((PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 2).toLinearMap ∘ₗ ψ),
      fun u v => ?_⟩
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
      AlgHom.toLinearMap_apply, PiTensorProduct.singleAlgHom_apply, LinearMap.mulRight_apply,
      PiTensorProduct.tprod_mul_tprod]
    congr 1
    ext i
    fin_cases i <;> simp
  have := congrArg (completionLinearMap k F) h
  simpa only [map_sum, tmul, completionLinearMap_toCompletion, hF] using this

/-- A relation between two expressions of a two-tensor as finite sums of pure tensors passes to
the sums of the pure tensors of order three with the factors in two given places, on the two
sides of a fixed pure tensor. -/
theorem sum_toCompletion_tprod_mulSingle_of_sum_tmul_eq {ι κ : Type*} {s : Finset ι}
    {s' : Finset κ} {x y : ι → A} {x' y' : κ → A}
    (h : ∑ i ∈ s, tmul k (x i) (y i) = ∑ j ∈ s', tmul k (x' j) (y' j))
    (p q : Fin 3) (c : Fin 3 → A) :
    ∑ i ∈ s, toCompletion k _ (PiTensorProduct.tprod k⟦X⟧
        (Pi.mulSingle p (x i) * c * Pi.mulSingle q (y i))) =
      ∑ j ∈ s', toCompletion k _ (PiTensorProduct.tprod k⟦X⟧
        (Pi.mulSingle p (x' j) * c * Pi.mulSingle q (y' j))) := by
  obtain ⟨F, hF⟩ : ∃ F : A ⊗[k⟦X⟧] A →ₗ[k⟦X⟧] ⨂[k⟦X⟧] _ : Fin 3, A, ∀ u v : A,
      F (u ⊗ₜ[k⟦X⟧] v) =
        PiTensorProduct.tprod k⟦X⟧ (Pi.mulSingle p u * c * Pi.mulSingle q v) := by
    refine ⟨LinearMap.mul' k⟦X⟧ (⨂[k⟦X⟧] _ : Fin 3, A) ∘ₗ TensorProduct.map
      (LinearMap.mulRight k⟦X⟧ (PiTensorProduct.tprod k⟦X⟧ c) ∘ₗ
        (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) p).toLinearMap)
      (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) q).toLinearMap,
      fun u v => ?_⟩
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
      AlgHom.toLinearMap_apply, PiTensorProduct.singleAlgHom_apply, LinearMap.mulRight_apply,
      PiTensorProduct.tprod_mul_tprod, MonoidHom.mulSingle_apply]
  have := congrArg (completionLinearMap k F) h
  simpa only [map_sum, tmul, completionLinearMap_toCompletion, hF] using this

/-- In a commutative algebra, for the identity in the place of the antipode, a two-tensor
`R = ∑ α ⊗ β` with `R² = 1` and an invertible `g`, the universal invariant of a sliced diagram
with the slots of the Borromean bottom tangle is `1`: it is the product of the squares of `R`
placed at the three pairs of components. -/
theorem universalInvariant_eq_one_of_beadSlots_eq_of_mul_self {B : Type*} [CommRing B]
    [Algebra k⟦X⟧ B] {w : List (List Diagram.Elementary)}
    (hw : Hopf.beadSlots (bottomBeads w 3) = borromeanSlots) {ι : Type*} (s : Finset ι)
    (a b : ι → B)
    (hR : (∑ i ∈ s, tmul k (a i) (b i)) * (∑ i ∈ s, tmul k (a i) (b i)) = 1) {g : B}
    (hg : IsUnit g) :
    beadProduct k LinearMap.id (∑ i ∈ s, tmul k (a i) (b i)) g 3
      (bottomBeads w 3) = 1 := by
  have h2 : ∑ p ∈ s ×ˢ s, tmul k (a p.1 * a p.2) (b p.1 * b p.2) =
      ∑ _u ∈ ({()} : Finset Unit), tmul k (1 : B) 1 := by
    rw [Finset.sum_singleton, tmul_one_one, ← hR, Finset.sum_mul_sum, Finset.sum_product]
    simp only [tmul_mul_tmul]
  have key : ∀ (p q : Fin 3) (c : Fin 3 → B),
      ∑ i ∈ s, ∑ j ∈ s, toCompletion k _ (PiTensorProduct.tprod k⟦X⟧
        (Pi.mulSingle p (a i * a j) * c * Pi.mulSingle q (b i * b j))) =
      toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ c) := by
    intro p q c
    rw [← Finset.sum_product', sum_toCompletion_tprod_mulSingle_of_sum_tmul_eq k h2 p q c]
    simp
  have hgg : Ring.inverse g * g = 1 := Ring.inverse_mul_cancel g hg
  rw [universalInvariant_sum_of_beadSlots_eq k hw]
  simp only [LinearMap.id_apply]
  have e₁ : ∀ i₁ i₂ i₃ i₄ i₅ i₆ : ι,
      ![a i₅ * b i₂ * a i₆ * b i₁, a i₁ * b i₄ * a i₂ * b i₃,
        a i₃ * Ring.inverse g * b i₆ * g * a i₄ * b i₅] =
      Pi.mulSingle 0 (a i₅ * a i₆) * (Pi.mulSingle 2 (a i₃ * a i₄) *
        (Pi.mulSingle 1 (a i₁ * a i₂) * 1 * Pi.mulSingle 0 (b i₁ * b i₂)) *
        Pi.mulSingle 1 (b i₃ * b i₄)) * Pi.mulSingle 2 (b i₅ * b i₆) := by
    intro i₁ i₂ i₃ i₄ i₅ i₆
    ext i
    fin_cases i
    · simp
      ring
    · simp
      ring
    · simp
      linear_combination (a i₃ * b i₆ * a i₄ * b i₅) * hgg
  simp only [e₁, key]
  rw [← PiTensorProduct.one_def, map_one]

end Hadic
