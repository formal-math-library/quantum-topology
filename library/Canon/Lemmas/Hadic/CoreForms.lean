import Canon.Lemmas.Hadic.ClaspFormExists
import Canon.Lemmas.Hadic.GroupDoubleCore

/-!
# The maps and forms of completed tensor powers, and the clasp form, are determined

The map `f^{⊗̂ n}` and the form `f₁ ⊗̂ ⋯ ⊗̂ fₙ` on a completed tensor power are the only linear
ones with the given values on pure tensors, and the clasp form of a presentation of the clasp
element is determined by its formula.

## Main results

* `Hadic.eq_completedPowerMap_iff`, `Hadic.eq_completedPowerForm_iff`: the maps and forms of
  completed tensor powers.
* `Hadic.IsClaspPresentation.existsUnique_isClaspForm`: a presentation of the clasp element has
  exactly one clasp form.
-/

open PowerSeries TensorProduct

namespace Hadic

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

section Power

variable {A' : Type*} [Ring A'] [Algebra k⟦X⟧ A'] {n : ℕ}

/-- **The map `f^{⊗̂ n}` of completed tensor powers** is the only linear one that sends
`x₁ ⊗ ⋯ ⊗ xₙ` to `f x₁ ⊗ ⋯ ⊗ f xₙ`. -/
theorem eq_completedPowerMap_iff {f : A →ₗ[k⟦X⟧] A'}
    {g : completedPower k A n →ₗ[k⟦X⟧] completedPower k A' n} :
    g = completedPowerMap k n f ↔ ∀ x : Fin n → A,
      g (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) =
        toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun i => f (x i)) := by
  refine ⟨fun h x => by rw [h, completedPowerMap_toCompletion_tprod], fun h => ?_⟩
  refine completionLinearMap_unique k _ g fun s => ?_
  induction s using PiTensorProduct.induction_on with
  | smul_tprod r x => rw [map_smul, map_smul, h, map_smul, map_smul, PiTensorProduct.map_tprod]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- **The form `f₁ ⊗̂ ⋯ ⊗̂ fₙ` on a completed tensor power** is the only linear one that sends
`x₁ ⊗ ⋯ ⊗ xₙ` to the product of the `fᵢ xᵢ`. -/
theorem eq_completedPowerForm_iff {f : Fin n → A →ₗ[k⟦X⟧] k⟦X⟧}
    {φ : completedPower k A n →ₗ[k⟦X⟧] k⟦X⟧} : φ = completedPowerForm k f ↔
      ∀ x : Fin n → A, φ (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) = ∏ i, f i (x i) := by
  refine ⟨fun h x => by rw [h, completedPowerForm_toCompletion_tprod], fun h => ?_⟩
  refine completionLinearLift_unique k _ φ fun s => ?_
  induction s using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    rw [map_smul, map_smul, h, map_smul, PiTensorProduct.lift.tprod]
    simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

end Power

/-- **The clasp form.**  Let the families `c'` and `c''` present the clasp element of `A`, and let
every element `x` of the closure of `B` be a sum `∑ aᵢ c''(i)` for exactly one family `a`.  Then
there is exactly one clasp form: the bilinear form with `L(∑ aᵢ c''(i), ∑ bᵢ c'(i)) = ∑ aᵢ bᵢ`. -/
theorem IsClaspPresentation.existsUnique_isClaspForm {B : Subalgebra k⟦X⟧ A} {ι : Type*}
    {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {c' c'' : ι → B}
    (hc : IsClaspPresentation k S R B c' c'')
    (hu : ∀ x : closure k (Subalgebra.toSubmodule B), ∃! a : ι → k⟦X⟧,
      HasSum k (fun i => a i • (c'' i : A)) (x : A)) :
    ∃! L : closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧,
      IsClaspForm k B c' c'' L := by
  obtain ⟨L, hL⟩ := hc.exists_isClaspForm hu
  refine ⟨L, hL, fun L' hL' => LinearMap.ext fun x => LinearMap.ext fun y => ?_⟩
  obtain ⟨a, ha⟩ := hL.exists_hasSum x
  obtain ⟨b, ⟨hb₀, hb⟩, -⟩ := hc.isTopologicalBasis_left.existsUnique_coord y
  exact (hL'.hasSum_apply x a y b ha hb₀ hb).unique k (hL.hasSum_apply x a y b ha hb₀ hb)

end Hadic
