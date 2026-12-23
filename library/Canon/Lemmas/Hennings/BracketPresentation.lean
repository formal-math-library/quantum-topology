/-
The bead sum of a rotational Gauss code depends on the R-matrix only through its tensor.
-/
import Canon.Hennings.Reading
import Canon.Lemmas.Hennings.Reading
import Canon.Lemmas.Hennings.Presentation
import Mathlib.Algebra.Module.Equiv.Opposite

/-!
# The bead sum and the presentation of the R-matrix

In a rotational Gauss code of a plane diagram every crossing is passed once over and once under.
Hence the product of the values of a linear form at the words of the components is linear in each
of the two legs of every crossing, and the bead sum `Hennings.bracket` sees a presentation
`∑ j, s j ⊗ t j` only through the tensor.  The sum over words that multiply later beads on the
left is the sum of `Hennings.wordsValue` in the opposite algebra.

## Main results

* `Hennings.bracket_eq_of_sum_tmul_eq`: two presentations of one tensor give the same bead sum of
  a code in which every crossing has one overpassage and one underpassage.
* `Hennings.IsRotationalGaussCode.bracket_eq_of_sum_tmul_eq`: the same for a reading of a diagram.
-/

namespace Hennings

open HopfAlgebra TensorProduct MulOpposite

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {ι ι' : Type*} [Fintype ι]
  [Fintype ι'] {m n : ℕ}

/-- The map that a passage applies, in the opposite algebra, to the leg that it meets. -/
private def oppositeLegMap (G : Hˣ) (pos : Fin m → Bool) (p : ℕ × Bool × ℤ) :
    Hᵐᵒᵖ →ₗ[k] Hᵐᵒᵖ :=
  (opLinearEquiv k).toLinearMap ∘ₗ antipodePowLin G p.2.2 ∘ₗ
    (if h : p.1 < m then (if p.2.1 = false ∧ pos ⟨p.1, h⟩ = true then antipode k else LinearMap.id)
      else LinearMap.id) ∘ₗ (opLinearEquiv k).symm.toLinearMap

omit [Fintype ι] in
/-- The word of a component, in the opposite algebra, is the product of its beads in the order
of the passages. -/
private theorem op_word (G : Hˣ) (s t : ι → H) (pos : Fin m → Bool) (f : Fin m → ι)
    (l : List (Fin m × Bool × ℤ)) :
    op (word k G s t pos f l) =
      ((l.map fun p => ((p.1 : ℕ), p.2)).map (legBead (oppositeLegMap (k := k) G pos)
        (fun c => op (t (f c))) (fun c => op (s (f c))))).prod := by
  rw [word, op_list_prod, List.map_reverse, List.map_reverse, List.reverse_reverse, List.map_map,
    List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  obtain ⟨c, o, e⟩ := p
  cases o <;> cases hp : pos c <;> simp [bead, legBead, oppositeLegMap, antipodePowLin, hp]

/-- The bead sum as a sum of products of words in the opposite algebra. -/
private theorem bracket_eq_sum_wordsValue (lam : H →ₗ[k] k) (G : Hˣ) (s t : ι → H)
    (pos : Fin m → Bool) (W : Fin n → ℤ) (code : Fin n → List (Fin m × Bool × ℤ)) :
    bracket lam G s t pos W code =
      ∑ f : Fin m → ι, wordsValue (lam ∘ₗ (opLinearEquiv k).symm.toLinearMap)
        (fun i => (code i).map fun p => ((p.1 : ℕ), p.2))
        (fun i => op ((G ^ (1 - W i) : Hˣ) : H))
        (legBead (oppositeLegMap (k := k) G pos) (fun c => op (t (f c))) (fun c => op (s (f c))))
        (List.finRange n) := by
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [wordsValue, ← List.ofFn_eq_map, List.prod_ofFn]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← op_word G s t pos f (code i), ← op_mul]
  rfl

/-- If every crossing of a code has one overpassage and one underpassage, two presentations of
one two-tensor, over any two index types, give the code the same bead sum. -/
theorem bracket_eq_of_sum_tmul_eq (lam : H →ₗ[k] k) (G : Hˣ) {s t : ι → H} {s' t' : ι' → H}
    (h : ∑ j, s j ⊗ₜ[k] t j = ∑ j, s' j ⊗ₜ[k] t' j) (pos : Fin m → Bool) (W : Fin n → ℤ)
    (code : Fin n → List (Fin m × Bool × ℤ))
    (hc : ∀ (c : Fin m) (o : Bool),
      ∑ i, (code i).countP (fun p => p.1 = c ∧ p.2.1 = o) = 1) :
    bracket lam G s t pos W code = bracket lam G s' t' pos W code := by
  rw [bracket_eq_sum_wordsValue, bracket_eq_sum_wordsValue]
  refine sum_wordsValue_eq_of_sum_tmul_eq _ _ _ _ _ (fun c o => ?_) (fun j => op (t j))
    (fun j => op (s j)) (fun j => op (t' j)) (fun j => op (s' j)) ?_
  · rw [List.countP_flatMap, ← hc c o, Fin.sum_univ_def]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    rw [Function.comp_apply, List.countP_map]
    exact List.countP_congr fun p _ => by simp [Fin.ext_iff]
  · have e := congrArg (TensorProduct.map (opLinearEquiv k).toLinearMap
      (opLinearEquiv k).toLinearMap) (congrArg (TensorProduct.comm k H H) h)
    simpa [map_sum] using e

/-- The bead sum of a reading of a plane diagram depends on the two-tensor only, not on the way
of writing it as a sum. -/
theorem IsRotationalGaussCode.bracket_eq_of_sum_tmul_eq {D : Diagram.PlaneDiagram n}
    {b : Fin n → ℝ} {pos : Fin m → Bool} {W : Fin n → ℤ} {code : Fin n → List (Fin m × Bool × ℤ)}
    (hread : IsRotationalGaussCode D b pos W code) (lam : H →ₗ[k] k) (G : Hˣ) {s t : ι → H}
    {s' t' : ι' → H} (h : ∑ j, s j ⊗ₜ[k] t j = ∑ j, s' j ⊗ₜ[k] t' j) :
    bracket lam G s t pos W code = bracket lam G s' t' pos W code := by
  obtain ⟨θ, pt, par, -, hinj, hrange, hpar, -⟩ := hread
  exact Hennings.bracket_eq_of_sum_tmul_eq lam G h pos W code fun c o => by
    classical
    simpa using sum_countP_passages hinj hrange hpar c o

end Hennings
