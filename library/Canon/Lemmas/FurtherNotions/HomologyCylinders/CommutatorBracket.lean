/-
The bracket of commutators on a vector space that the elements of a filtered monoid present.
-/
import Canon.Lemmas.FurtherTheory.HomologyCylinders.GradedBracket
import Canon.Lemmas.FurtherTheory.HomologyCylinders.PresentedGraded
import Mathlib.Algebra.Lie.BaseChange

/-!
# The bracket of commutators

Let `T` be a congruence filtration of a monoid with the relations `r k`.  Let a rational vector
space have a generator `g k x` for every `x` of degree `k ≥ 1`, with the relations that products
become sums modulo the next degree, and no others.  It is the graded Lie ring of `T` tensored with
`ℚ`, and the Lie bracket is the only bilinear map that takes the generators of `x` and `y` to the
one of their commutator.

## Main results

* `FurtherNotions.HomologyCylinders.exists_equiv`: the isomorphism.
* `FurtherNotions.HomologyCylinders.existsUnique_bracket`: the bilinear map.
* `FurtherNotions.HomologyCylinders.map_bracket`: it is the Lie bracket.
-/

noncomputable section

open scoped TensorProduct

namespace FurtherNotions.HomologyCylinders

open CongruenceFiltration FurtherTheory.HomologyCylinders

variable {M V : Type*} [Monoid M] [AddCommGroup V] [Module ℚ V] {T : CongruenceFiltration M}
  {r : ℕ → M → M → Prop} {g : ∀ (k : ℕ+) (x : M), r k x 1 → V}

/-- **The rationalised graded Lie ring by generators and relations**: a vector space whose
generators have the relations `hadd` and no others (`hlift`) is the graded Lie ring of `T` tensored
with `ℚ`. -/
theorem exists_equiv (h : ∀ (k : ℕ+) x y, T.rel k x y ↔ r k x y)
    (hadd : ∀ (k : ℕ+) {x y z : M} (hx : r k x 1) (hy : r k y 1) (hz : r k z 1),
      r (k + 1) (x * y) z → g k x hx + g k y hy = g k z hz)
    (hext : ∀ {φ ψ : V →ₗ[ℚ] V}, (∀ k x hx, φ (g k x hx) = ψ (g k x hx)) → φ = ψ)
    (hlift : ∀ f : ∀ (k : ℕ+) (x : M), r k x 1 → ℚ ⊗[ℤ] T.AssociatedGraded,
      (∀ (k : ℕ+) {x y z : M} (hx : r k x 1) (hy : r k y 1) (hz : r k z 1),
        r (k + 1) (x * y) z → f k x hx + f k y hy = f k z hz) →
      ∃ φ : V →ₗ[ℚ] ℚ ⊗[ℤ] T.AssociatedGraded, ∀ k x hx, φ (g k x hx) = f k x hx) :
    ∃ e : V ≃ₗ[ℚ] ℚ ⊗[ℤ] T.AssociatedGraded, ∀ k x hx, e (g k x hx) =
      1 ⊗ₜ DirectSum.of (fun n => Additive (T.gradedPiece n)) k
        (Additive.ofMul ⟨T.unitsMk k x, x, rfl, (h k x 1).2 hx⟩) := by
  obtain ⟨φ, hφ⟩ := hlift
    (fun k x hx => 1 ⊗ₜ DirectSum.of (fun n => Additive (T.gradedPiece n)) k
      (Additive.ofMul ⟨T.unitsMk k x, x, rfl, (h k x 1).2 hx⟩)) fun k x y z hx hy hz hxy => by
    rw [← TensorProduct.tmul_add, ← map_add, ← ofMul_mul]
    congr 3
    exact Subtype.ext ((map_mul (T.unitsMk k) x y).symm.trans
      (Aux.unitsMk_eq_iff.2 ((h (k + 1) _ _).2 hxy)))
  obtain ⟨ψ, hψ⟩ := T.exists_linearMap_tensorProduct (fun k x hx => g k x ((h k x 1).1 hx))
    fun k x y z hx hy hz hxy => hadd k _ _ _ ((h (k + 1) _ _).1 hxy)
  exact ⟨.ofLinearMap φ ψ
    (T.tensorProduct_hom_ext fun k x hx => (congrArg φ (hψ k x hx)).trans (hφ k x _))
    (hext fun k x hx => (congrArg ψ (hφ k x hx)).trans (hψ k x ((h k x 1).2 hx))), hφ⟩

/-- A bilinear map that takes the generators of `x` and `y`, of degrees `i` and `j`, to the one of
their commutator `c = x y x⁻¹ y⁻¹` modulo the degree `i + j + 1` is the Lie bracket. -/
theorem map_bracket (h : ∀ (k : ℕ+) x y, T.rel k x y ↔ r k x y)
    (e : V ≃ₗ[ℚ] ℚ ⊗[ℤ] T.AssociatedGraded)
    (he : ∀ k x hx, e (g k x hx) = 1 ⊗ₜ DirectSum.of (fun n => Additive (T.gradedPiece n)) k
      (Additive.ofMul ⟨T.unitsMk k x, x, rfl, (h k x 1).2 hx⟩))
    {B : V →ₗ[ℚ] V →ₗ[ℚ] V}
    (hB : ∀ (i j : ℕ+) (x y c : M) (hx : r i x 1) (hy : r j y 1) (hc : r (i + j : ℕ+) c 1),
      r ((i + j : ℕ+) + 1) (c * (y * x)) (x * y) → B (g i x hx) (g j y hy) = g (i + j) c hc)
    (u v : V) : e (B u v) = ⁅e u, e v⁆ := by
  have key : (B.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap).compr₂ e.toLinearMap =
      LinearMap.mk₂ ℚ (fun x y => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul :=
    T.tensorProduct_hom_ext fun i x hx => T.tensorProduct_hom_ext fun j y hy => by
      obtain ⟨c, hc, hcomm⟩ := exists_commutator hx hy
      have hx' := e.symm_apply_eq.2 (he i x ((h i x 1).1 hx)).symm
      have hy' := e.symm_apply_eq.2 (he j y ((h j y 1).1 hy)).symm
      change e (B (e.symm _) (e.symm _)) = ⁅(_ : ℚ ⊗[ℤ] T.AssociatedGraded), _⁆
      rw [hx', hy', hB i j x y c _ _ ((h (i + j) c 1).1 hc) ((h (i + j + 1) _ _).1 hcomm), he,
        LieAlgebra.ExtendScalars.bracket_tmul, one_mul, lie_of_of hx hy hc hcomm]
  simpa using LinearMap.congr_fun₂ key (e u) (e v)

/-- **The bracket of commutators**: exactly one bilinear map takes the generators of `x` and `y`, of
degrees `i` and `j`, to the one of their commutator modulo the degree `i + j + 1`. -/
theorem existsUnique_bracket (h : ∀ (k : ℕ+) x y, T.rel k x y ↔ r k x y)
    (e : V ≃ₗ[ℚ] ℚ ⊗[ℤ] T.AssociatedGraded)
    (he : ∀ k x hx, e (g k x hx) = 1 ⊗ₜ DirectSum.of (fun n => Additive (T.gradedPiece n)) k
      (Additive.ofMul ⟨T.unitsMk k x, x, rfl, (h k x 1).2 hx⟩)) :
    ∃! B : V →ₗ[ℚ] V →ₗ[ℚ] V,
      ∀ (i j : ℕ+) (x y c : M) (hx : r i x 1) (hy : r j y 1) (hc : r (i + j : ℕ+) c 1),
        r ((i + j : ℕ+) + 1) (c * (y * x)) (x * y) → B (g i x hx) (g j y hy) = g (i + j) c hc := by
  refine ⟨((LinearMap.mk₂ ℚ (fun x y => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul).compl₁₂
    e.toLinearMap e.toLinearMap).compr₂ e.symm.toLinearMap, fun i j x y c hx hy hc hcomm => ?_,
      fun B hB => LinearMap.ext₂ fun u v => e.eq_symm_apply.2 (map_bracket h e he hB u v)⟩
  change e.symm ⁅e _, e _⁆ = _
  rw [he, he, LieAlgebra.ExtendScalars.bracket_tmul, one_mul, lie_of_of ((h i x 1).2 hx)
    ((h j y 1).2 hy) ((h (i + j) c 1).2 hc) ((h (i + j + 1) _ _).2 hcomm), ← he, e.symm_apply_apply]

end FurtherNotions.HomologyCylinders

end
