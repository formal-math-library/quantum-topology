/-
The doubled reduced complex of a free Khovanov module is exact.
-/
import Canon.Lemmas.FloerLinks.Detection.Unrolled
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The doubled reduced complex

On pairs of chains reduced at `a` the matrix `[[d, X_b], [c X_b, -d]]` is the sum of two unrolled
complexes once `c` has a square root, the signs of the height changing places of the two
combinations.  So it is exact for a transcendental `c` when the module of `a` and `b` is free.

## Main results

* `FloerLinks.Detection.exact_doubled_of_free`: the exactness.
-/

namespace FloerLinks.Detection

open KhovanovB Diagram Matrix

variable {D : PD} {a b : D.Edge}

/-- A change of the field commutes with the two matrices of the reduced complex. -/
theorem algebraMap_vecMul {L L' : Type} [Field L] [Field L'] [Algebra L L']
    (x : ReducedState D a → L) :
    (algebraMap L L' ∘ x) ᵥ* reducedMatrix L' a = algebraMap L L' ∘ (x ᵥ* reducedMatrix L a) ∧
      (algebraMap L L' ∘ x) ᵥ* pointMatrix L' a b =
        algebraMap L L' ∘ (x ᵥ* pointMatrix L a b) := by
  constructor <;> funext y <;>
    simp only [vecMul, dotProduct, Function.comp_apply, map_sum, map_mul, of_apply]
  · simp
  · exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp

/-- A linear form on the larger field commutes with the two matrices of the reduced complex. -/
theorem linearForm_vecMul {L L' : Type} [Field L] [Field L'] [Algebra L L'] (π : L' →ₗ[L] L)
    (x : ReducedState D a → L') :
    π ∘ (x ᵥ* reducedMatrix L' a) = (π ∘ x) ᵥ* reducedMatrix L a ∧
      π ∘ (x ᵥ* pointMatrix L' a b) = (π ∘ x) ᵥ* pointMatrix L a b := by
  constructor <;> funext y <;>
    simp only [vecMul, dotProduct, Function.comp_apply, map_sum, of_apply]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
  · refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp

/-- **The doubled reduced complex is exact.**  If the Khovanov homology over the field of two
elements is free over the algebra of the arcs `a` and `b`, a pair `(x, y)` of chains reduced at `a`
over a field of characteristic zero with `d x + X y = 0` and `c X x = d y`, for a transcendental
`c`, is `(d p + X q, c X p - d q)`. -/
theorem exact_doubled_of_free (hD : D.IsPlanar)
    (hfree : letI := basepointModule (ZMod 2) D ![a, b]
      Module.Free (BasepointAlgebra (ZMod 2) (Fin 2)) (TotalHomology (ZMod 2) D))
    {L : Type} [Field L] [CharZero L] {c : L} (hc : Transcendental ℤ c)
    (x y : ReducedState D a → L)
    (h₁ : x ᵥ* reducedMatrix L a + y ᵥ* pointMatrix L a b = 0)
    (h₂ : c • (x ᵥ* pointMatrix L a b) - y ᵥ* reducedMatrix L a = 0) :
    ∃ p q, x = p ᵥ* reducedMatrix L a + q ᵥ* pointMatrix L a b ∧
      y = c • (p ᵥ* pointMatrix L a b) - q ᵥ* reducedMatrix L a := by
  let L' := AlgebraicClosure L
  let ι := algebraMap L L'
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (ι c) (n := 2) two_pos
  have hlt : Transcendental ℤ l := fun h => hc <| by
    have : IsAlgebraic ℤ (ι c) := hl ▸ h.pow 2
    exact this.of_ringHom_of_comp_eq (RingHom.id ℤ) ι Function.surjective_id ι.injective
      (RingHom.ext_int _ _)
  have hlnt : Transcendental ℤ (-l) := fun h => hlt (neg_neg l ▸ h.neg)
  have hl0 : l ≠ 0 := fun h => hlt (h ▸ isAlgebraic_zero)
  let d := reducedMatrix L' a
  let P := pointMatrix L' a b
  let S := signMatrix L' a
  let x' := ι ∘ x
  let y' := ι ∘ y
  have e₁ : x' ᵥ* d + y' ᵥ* P = 0 := by
    rw [(algebraMap_vecMul (b := b) x).1, (algebraMap_vecMul (b := b) y).2]
    funext i
    simpa using congrArg ι (congrFun h₁ i)
  have e₂ : (l ^ 2) • (x' ᵥ* P) - y' ᵥ* d = 0 := by
    rw [(algebraMap_vecMul (b := b) x).2, (algebraMap_vecMul (b := b) y).1, hl]
    funext i
    simpa using congrArg ι (congrFun h₂ i)
  have hSd : ∀ v : ReducedState D a → L', v ᵥ* S ᵥ* d = -(v ᵥ* d ᵥ* S) := fun v => by
    rw [vecMul_vecMul, sign_mul_reducedMatrix _ hD, vecMul_neg, ← vecMul_vecMul]
  have hSP : ∀ v : ReducedState D a → L', v ᵥ* S ᵥ* P = v ᵥ* P ᵥ* S := fun v => by
    rw [vecMul_vecMul, sign_mul_pointMatrix, ← vecMul_vecMul]
  have hSS : ∀ v : ReducedState D a → L', v ᵥ* S ᵥ* S = v := fun v => by
    rw [vecMul_vecMul, signMatrix_sq, vecMul_one]
  -- the two unrolled cycles
  have hg : (l • x' + y' ᵥ* S) ᵥ* (d + l • (S * P)) = 0 := by
    simp only [vecMul_add, vecMul_smul, add_vecMul, smul_vecMul, ← vecMul_vecMul, hSS]
    rw [hSd, hSP]
    have := congrArg (fun v => l • v) e₁
    have e₂' := congrArg (fun v => v ᵥ* S) e₂
    simp only [smul_add, smul_zero, sub_vecMul, smul_vecMul, zero_vecMul] at this e₂'
    linear_combination (norm := module) this + e₂'
  have hh : (l • x' - y' ᵥ* S) ᵥ* (d + (-l) • (S * P)) = 0 := by
    simp only [vecMul_add, vecMul_smul, sub_vecMul, smul_vecMul, ← vecMul_vecMul, hSS]
    rw [hSd, hSP]
    have := congrArg (fun v => l • v) e₁
    have e₂' := congrArg (fun v => v ᵥ* S) e₂
    simp only [smul_add, smul_zero, sub_vecMul, smul_vecMul, zero_vecMul] at this e₂'
    linear_combination (norm := module) this - e₂'
  obtain ⟨u, hu⟩ := exact_unrolled_of_free hD hfree hlt _ hg
  obtain ⟨w, hw⟩ := exact_unrolled_of_free hD hfree hlnt _ hh
  let p' := (2 * l)⁻¹ • (u + w)
  let q' := (2⁻¹ : L') • (u ᵥ* S - w ᵥ* S)
  have hx : x' = p' ᵥ* d + q' ᵥ* P := by
    have hsum : l • x' + y' ᵥ* S + (l • x' - y' ᵥ* S) =
        u ᵥ* (d + l • (S * P)) + w ᵥ* (d + (-l) • (S * P)) := by rw [hu, hw]
    simp only [vecMul_add, vecMul_smul, ← vecMul_vecMul] at hsum
    have hx2 : (2 * l) • x' = u ᵥ* d + w ᵥ* d + l • (u ᵥ* S ᵥ* P - w ᵥ* S ᵥ* P) := by
      linear_combination (norm := module) hsum
    have h2 : (2 * l) ≠ 0 := mul_ne_zero two_ne_zero hl0
    have hc2 : (2 * l)⁻¹ * l = 2⁻¹ := by rw [mul_inv, mul_assoc, inv_mul_cancel₀ hl0, mul_one]
    calc x' = (2 * l)⁻¹ • ((2 * l) • x') := by rw [inv_smul_smul₀ h2]
      _ = p' ᵥ* d + q' ᵥ* P := by
        simp only [hx2, p', q', smul_add, smul_vecMul, add_vecMul, sub_vecMul, smul_smul,
          hc2]
  have hy : y' = (l ^ 2) • (p' ᵥ* P) - q' ᵥ* d := by
    have hdiff : l • x' + y' ᵥ* S - (l • x' - y' ᵥ* S) =
        u ᵥ* (d + l • (S * P)) - w ᵥ* (d + (-l) • (S * P)) := by rw [hu, hw]
    simp only [vecMul_add, vecMul_smul, ← vecMul_vecMul] at hdiff
    have hy2 : (2 : L') • (y' ᵥ* S) =
        u ᵥ* d - w ᵥ* d + l • (u ᵥ* S ᵥ* P + w ᵥ* S ᵥ* P) := by
      linear_combination (norm := module) hdiff
    have hy3 := congrArg (fun v => (2⁻¹ : L') • (v ᵥ* S)) hy2
    simp only [smul_vecMul, hSS, inv_smul_smul₀ (two_ne_zero (α := L')), add_vecMul, sub_vecMul,
      hSP, smul_add, smul_sub, smul_smul] at hy3
    have hc2 : l ^ 2 * (2 * l)⁻¹ = 2⁻¹ * l := by
      rw [mul_inv, pow_two, mul_mul_mul_comm, mul_inv_cancel₀ hl0, mul_one, mul_comm]
    rw [hy3]
    simp only [p', q', smul_vecMul, add_vecMul, sub_vecMul, hSd, smul_add, smul_sub, smul_neg,
      smul_smul, hc2]
    abel
  -- descend along a linear retraction
  obtain ⟨π, hπ⟩ := (Algebra.linearMap L L').exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 ι.injective)
  have hπι : ∀ r, π (ι r) = r := fun r => LinearMap.congr_fun hπ r
  refine ⟨π ∘ p', π ∘ q', ?_, ?_⟩
  · rw [← (linearForm_vecMul π (b := b) p').1, ← (linearForm_vecMul π (b := b) q').2]
    funext i
    simp only [Pi.add_apply, Function.comp_apply, ← map_add]
    rw [← Pi.add_apply, ← hx]
    exact (hπι _).symm
  · rw [← (linearForm_vecMul π (b := b) p').2, ← (linearForm_vecMul π (b := b) q').1]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, ← map_smul, ← map_sub]
    rw [← hπι (y i)]
    refine congrArg π ((congrFun hy i).trans ?_)
    simp only [Pi.sub_apply, hl, Algebra.smul_def]
    rfl

end FloerLinks.Detection
