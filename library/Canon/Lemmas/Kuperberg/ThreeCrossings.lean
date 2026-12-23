/-
The value of the code of the finger diagram: three crossings met in opposite orders.
-/
import Canon.Lemmas.Kuperberg.Contraction
import Canon.Lemmas.Kuperberg.Rotation

/-!
# The code of three crossings met in opposite orders

One lower and one upper circle that cross three times, the upper circle meeting the crossings
in the order opposite to the lower circle, with the signs `1, -1, 1`, form the code of the finger
diagram of the 3-sphere (`Manifold3.isHeegaardCode_finger`): the standard diagram of genus one
after each circle is pushed across the other. Kuperberg's rule gives it the value
`∑ μ (Λ₃ * S Λ₂ * Λ₁)`, and in an involutory Hopf algebra the antipode at the negative crossing
cancels two of the crossings, which leaves the value `μ Λ` of the standard diagram.

## Main results

* `Kuperberg.contraction_three_crossings_reversed`: the contraction of three crossings met in
  opposite orders, for arbitrary endomorphisms at the crossings.
* `Kuperberg.codeValue_finger`: the value of the code of the finger diagram.
* `Hopf.IsInvolutory.mul_flip_antipode_comul`: `∑ y₂ * S y₁ = ε(y)` in an involutory Hopf
  algebra.
* `Kuperberg.codeValue_finger_of_isInvolutory`: in an involutory Hopf algebra the value is
  `μ Λ`.
* `Kuperberg.codeValue_finger_neg_of_isInvolutory`: for the opposite orientation, with the
  signs `-1, 1, -1`, the value is `μ (S Λ)`.
-/

open WithConv Module

namespace Kuperberg

open IsValue (codeValue)

section Semiring

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
variable {ι : Type*} [Fintype ι]

/-- A sum over functions on `Fin 3` is a triple sum over their three values. -/
theorem sum_fin_three_arrow {M : Type*} [AddCommMonoid M] (F : ι → ι → ι → M) :
    ∑ a : Fin 3 → ι, F (a 0) (a 1) (a 2) = ∑ i, ∑ j, ∑ l, F i j l := by
  rw [← (Fin.consEquiv fun _ : Fin 3 => ι).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sum_fin_two_arrow (fun j l => F i j l)]
  rfl

/-- One lower circle with vector `v` and one upper circle with form `φ` that cross three times,
the upper circle meeting the crossings in the order opposite to the lower circle: in Sweedler
notation the contraction is `∑ φ (f₂ v₃ * f₁ v₂ * f₀ v₁)`. -/
theorem contraction_three_crossings_reversed (b : Basis ι k H) (v : H) (φ : H →ₗ[k] k)
    (f : Fin 3 → H →ₗ[k] H) :
    contraction b [(v, [0, 1, 2])] [(φ, [2, 1, 0])] f =
      φ (TensorProduct.lift (LinearMap.mul k H).flip
        (TensorProduct.map (f 0)
          (TensorProduct.lift (LinearMap.mul k H).flip ∘ₗ TensorProduct.map (f 1) (f 2) ∘ₗ
            Coalgebra.comul)
          (Coalgebra.comul v))) := by
  simp only [contraction, circleWeight, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  rw [sum_fin_three_arrow (fun i j l =>
    (toConv (b.coord i) * (toConv (b.coord j) * toConv (b.coord l))) v *
      φ (f 2 (b l) * (f 1 (b j) * f 0 (b i))))]
  have key : ∀ t : TensorProduct k H H,
      ∑ i, ∑ j, ∑ l, LinearMap.mul' k k (TensorProduct.map (b.coord i)
          (toConv (b.coord j) * toConv (b.coord l)).ofConv t) *
          φ (f 2 (b l) * (f 1 (b j) * f 0 (b i))) =
        φ (TensorProduct.lift (LinearMap.mul k H).flip
          (TensorProduct.map (f 0)
            (TensorProduct.lift (LinearMap.mul k H).flip ∘ₗ TensorProduct.map (f 1) (f 2) ∘ₗ
              Coalgebra.comul) t)) := by
    intro t
    induction t with
    | zero => simp
    | tmul x y =>
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, TensorProduct.lift.tmul,
        LinearMap.flip_apply, LinearMap.mul_apply', LinearMap.comp_apply]
      have inner : ∀ z : H, ∑ j, ∑ l, (toConv (b.coord j) * toConv (b.coord l)) y *
          φ (f 2 (b l) * (f 1 (b j) * z)) =
          φ (TensorProduct.lift (LinearMap.mul k H).flip
            (TensorProduct.map (f 1) (f 2) (Coalgebra.comul y)) * z) := by
        intro z
        have h := sum_coord_coord_mul_apply b (Coalgebra.comul (R := k) y)
          (LinearMap.mk₂ k (fun p q => φ (f 2 q * (f 1 p * z)))
            (fun p p' q => by simp [add_mul, mul_add])
            (fun c p q => by simp)
            (fun p q q' => by simp [add_mul])
            (fun c p q => by simp))
        rw [show TensorProduct.lift (LinearMap.mk₂ k (fun p q => φ (f 2 q * (f 1 p * z)))
            (fun p p' q => by simp [add_mul, mul_add])
            (fun c p q => by simp)
            (fun p q q' => by simp [add_mul])
            (fun c p q => by simp)) =
            φ ∘ₗ LinearMap.mulRight k z ∘ₗ TensorProduct.lift (LinearMap.mul k H).flip ∘ₗ
              TensorProduct.map (f 1) (f 2) from
          TensorProduct.ext' fun p q => by simp [mul_assoc]] at h
        exact h
      have outer := sum_coord_mul_apply b x
        (φ ∘ₗ LinearMap.mulLeft k (TensorProduct.lift (LinearMap.mul k H).flip
          (TensorProduct.map (f 1) (f 2) (Coalgebra.comul y))) ∘ₗ f 0)
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at outer
      rw [← outer]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← inner (f 0 (b i)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_assoc]
    | add s t hs ht =>
      simp only [map_add, add_mul, Finset.sum_add_distrib, hs, ht]
  exact key (Coalgebra.comul v)

/-- The code of the finger diagram: one lower and one upper circle crossing three times, the
upper circle meeting the crossings in the order opposite to the lower circle, with the signs
`1, -1, 1`. In Sweedler notation its value is `∑ μ (Λ₃ * S Λ₂ * Λ₁)`. -/
theorem codeValue_finger (b : Basis ι k H) (Λ : H) (μ : H →ₗ[k] k) :
    codeValue b Λ μ [[0, 1, 2]] [[2, 1, 0]] ![1, -1, 1] =
      μ (TensorProduct.lift (LinearMap.mul k H).flip
        (TensorProduct.map LinearMap.id
          (TensorProduct.lift (LinearMap.mul k H).flip ∘ₗ
            TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id ∘ₗ Coalgebra.comul)
          (Coalgebra.comul Λ))) := by
  have hne : ¬ ((-1 : ℤˣ) = 1) := by decide
  unfold codeValue
  rw [List.map_singleton, List.map_singleton, contraction_three_crossings_reversed]
  simp [hne]

/-- In an involutory Hopf algebra the antipode law holds with the two factors exchanged:
`∑ y₂ * S y₁ = ε(y)`. -/
theorem _root_.Hopf.IsInvolutory.mul_flip_antipode_comul (hS : Hopf.IsInvolutory k H) (y : H) :
    TensorProduct.lift (LinearMap.mul k H).flip
        (TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id (Coalgebra.comul y)) =
      algebraMap k H (Coalgebra.counit y) := by
  have h : TensorProduct.lift (LinearMap.mul k H).flip ∘ₗ
      TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id =
      HopfAlgebra.antipode k ∘ₗ LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).lTensor H :=
    TensorProduct.ext' fun p q => by
      simp [HopfAlgebra.antipode_mul_antidistrib, hS q]
  have h' := LinearMap.congr_fun h (Coalgebra.comul y)
  simp only [LinearMap.comp_apply] at h'
  rw [h', HopfAlgebra.mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one, map_smul,
    HopfAlgebra.antipode_one]

/-- In an involutory Hopf algebra the code of the finger diagram, with its signs `1, -1, 1`, has
the value `μ Λ` of the code with one positive crossing: the antipode at the negative crossing
cancels the two crossings next to it. -/
theorem codeValue_finger_of_isInvolutory (hS : Hopf.IsInvolutory k H) (b : Basis ι k H) (Λ : H)
    (μ : H →ₗ[k] k) :
    codeValue b Λ μ [[0, 1, 2]] [[2, 1, 0]] ![1, -1, 1] = μ Λ := by
  rw [codeValue_finger]
  have h : TensorProduct.map (LinearMap.id : H →ₗ[k] H)
      (TensorProduct.lift (LinearMap.mul k H).flip ∘ₗ
        TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id ∘ₗ Coalgebra.comul) =
      TensorProduct.map (LinearMap.id : H →ₗ[k] H) (Algebra.linearMap k H) ∘ₗ
        (Coalgebra.counit (R := k) (A := H)).lTensor H :=
    TensorProduct.ext' fun p q => by
      simp [hS.mul_flip_antipode_comul q]
  have h' := LinearMap.congr_fun h (Coalgebra.comul Λ)
  simp only [LinearMap.comp_apply] at h'
  rw [h', Coalgebra.lTensor_counit_comul]
  simp

/-- The code of the finger diagram for the opposite orientation: the same three crossings with
the signs `-1, 1, -1`. In Sweedler notation its value is `∑ μ (S Λ₃ * Λ₂ * S Λ₁)`. -/
theorem codeValue_finger_neg (b : Basis ι k H) (Λ : H) (μ : H →ₗ[k] k) :
    codeValue b Λ μ [[0, 1, 2]] [[2, 1, 0]] ![-1, 1, -1] =
      μ (TensorProduct.lift (LinearMap.mul k H).flip
        (TensorProduct.map (HopfAlgebra.antipode k)
          (TensorProduct.lift (LinearMap.mul k H).flip ∘ₗ
            TensorProduct.map LinearMap.id (HopfAlgebra.antipode k) ∘ₗ Coalgebra.comul)
          (Coalgebra.comul Λ))) := by
  have hne : ¬ ((-1 : ℤˣ) = 1) := by decide
  unfold codeValue
  rw [List.map_singleton, List.map_singleton, contraction_three_crossings_reversed]
  simp [hne]

/-- In an involutory Hopf algebra the other antipode law holds with the two factors exchanged:
`∑ S y₂ * y₁ = ε(y)`. -/
theorem _root_.Hopf.IsInvolutory.mul_flip_comul_antipode (hS : Hopf.IsInvolutory k H) (y : H) :
    TensorProduct.lift (LinearMap.mul k H).flip
        (TensorProduct.map LinearMap.id (HopfAlgebra.antipode k) (Coalgebra.comul y)) =
      algebraMap k H (Coalgebra.counit y) := by
  have h : TensorProduct.lift (LinearMap.mul k H).flip ∘ₗ
      TensorProduct.map LinearMap.id (HopfAlgebra.antipode k) =
      HopfAlgebra.antipode k ∘ₗ LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).rTensor H :=
    TensorProduct.ext' fun p q => by
      simp [HopfAlgebra.antipode_mul_antidistrib, hS p]
  have h' := LinearMap.congr_fun h (Coalgebra.comul y)
  simp only [LinearMap.comp_apply] at h'
  rw [h', HopfAlgebra.mul_antipode_rTensor_comul_apply, Algebra.algebraMap_eq_smul_one, map_smul,
    HopfAlgebra.antipode_one]

/-- In an involutory Hopf algebra the code of the finger diagram for the opposite orientation,
with the signs `-1, 1, -1`, has the value `μ (S Λ)` of the code with one negative crossing. -/
theorem codeValue_finger_neg_of_isInvolutory (hS : Hopf.IsInvolutory k H) (b : Basis ι k H)
    (Λ : H) (μ : H →ₗ[k] k) :
    codeValue b Λ μ [[0, 1, 2]] [[2, 1, 0]] ![-1, 1, -1] = μ (HopfAlgebra.antipode k Λ) := by
  rw [codeValue_finger_neg]
  have h : TensorProduct.map (HopfAlgebra.antipode k)
      (TensorProduct.lift (LinearMap.mul k H).flip ∘ₗ
        TensorProduct.map LinearMap.id (HopfAlgebra.antipode k) ∘ₗ Coalgebra.comul) =
      TensorProduct.map (HopfAlgebra.antipode k) (Algebra.linearMap k H) ∘ₗ
        (Coalgebra.counit (R := k) (A := H)).lTensor H :=
    TensorProduct.ext' fun p q => by
      simp [hS.mul_flip_comul_antipode q]
  have h' := LinearMap.congr_fun h (Coalgebra.comul Λ)
  simp only [LinearMap.comp_apply] at h'
  rw [h', Coalgebra.lTensor_counit_comul]
  simp

end Semiring

end Kuperberg
