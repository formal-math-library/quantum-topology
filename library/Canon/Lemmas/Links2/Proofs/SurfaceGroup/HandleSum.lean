import Canon.Lemmas.Goldman.Symplectic.HandleDuality
import Canon.Lemmas.Links3.Goldman.FoxChain

/-!
# Two ways to evaluate a cocycle on the fundamental cycle of a surface group

The proof that the cup product is nondegenerate evaluates a function of two group elements on a
chain with six pairs for each handle, in which the inverse of a generator is a letter of its own.
The official fundamental cycle has four pairs for each handle. On a 2-cocycle both give the same
value, up to the value of the cocycle at the pair of trivial elements, which is zero for the cup
product of two crossed homomorphisms.

## Main results

* `Published2.Links.SurfaceGroup.handleSum_eq_add`: the values on a 2-cocycle.
* `Published2.Links.SurfaceGroup.handleSum_eq`: the values on a normalised 2-cocycle agree.
* `Published2.Links.SurfaceGroup.handleSum_cup_eq`: the values on cup products agree.
-/

namespace Published2.Links.SurfaceGroup

open Goldman Published3

variable {Γ : Type*} [Group Γ] {g : ℕ} (a b : Fin g → Γ)

section Cocycle

variable {M : Type*} [AddCommGroup M] {c : Γ → Γ → M}
  (hc : ∀ x y z, c x y + c (x * y) z = c x (y * z) + c y z)

include hc

/-- The pair with an inverse letter in a 2-cocycle. -/
theorem sub_inv_letter (x y : Γ) : c x y⁻¹ - c y y⁻¹ = c 1 1 - c (x * y⁻¹) y := by
  have h1 : c (x * y⁻¹) 1 = c 1 1 := by
    simpa [eq_comm] using hc (x * y⁻¹) 1 1
  have h2 := hc (x * y⁻¹) y y⁻¹
  rw [inv_mul_cancel_right, mul_inv_cancel, h1] at h2
  rw [sub_eq_sub_iff_add_eq_add, add_comm, h2]

/-- **The values on a 2-cocycle**: the sum over the handles differs from the value on the
fundamental cycle by `2 g` times the value at the pair of trivial elements. -/
theorem handleSum_eq_add :
    handleSum a b c = Finsupp.linearCombination ℤ (fun p : Γ × Γ => c p.1 p.2)
      (surfaceFundamentalCycle a b) + (2 * g) • c 1 1 := by
  have hg : (2 * g) • c 1 1 = ∑ _i : Fin g, (c 1 1 + c 1 1) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← two_nsmul, ← mul_nsmul]
  rw [linearCombination_surfaceFundamentalCycle, hg, ← Finset.sum_add_distrib, handleSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := sub_inv_letter hc (commutatorPrefix a b i * a i * b i) (a i)
  have h2 := sub_inv_letter hc (commutatorPrefix a b i * a i * b i * (a i)⁻¹) (b i)
  rw [sub_eq_iff_eq_add] at h1 h2
  rw [h1, h2]
  simp only [commutatorPrefix, commutatorElement_def, mul_assoc]
  abel

/-- **The values on a normalised 2-cocycle agree**: the sum over the handles is the value on the
official fundamental cycle. -/
theorem handleSum_eq (h1 : c 1 1 = 0) :
    handleSum a b c = Finsupp.linearCombination ℤ (fun p : Γ × Γ => c p.1 p.2)
      (surfaceFundamentalCycle a b) := by
  rw [handleSum_eq_add a b hc, h1, smul_zero, add_zero]

end Cocycle

/-- **The values on cup products agree**: for two crossed homomorphisms with values in a
representation and an invariant bilinear form, the sum over the handles of the cup product is its
value on the official fundamental cycle. -/
theorem handleSum_cup_eq {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (ρ : Representation k Γ V) {B : LinearMap.BilinForm k V}
    (hB : ∀ (w : Γ) (x y : V), B (ρ w x) (ρ w y) = B x y) {u v : Γ → V}
    (hu : ∀ x y, u (x * y) = u x + ρ x (u y)) (hv : ∀ x y, v (x * y) = v x + ρ x (v y)) :
    handleSum a b (fun x y => B (u x) (ρ x (v y))) =
      Finsupp.linearCombination ℤ (fun p : Γ × Γ => B (u p.1) (ρ p.1 (v p.2)))
        (surfaceFundamentalCycle a b) := by
  refine handleSum_eq a b (fun x y z => ?_) ?_
  · simp only [hu, hv, map_add, map_mul, Module.End.mul_apply, LinearMap.add_apply, hB]
    abel
  · have : u 1 = 0 := by simpa using hu 1 1
    simp [this]

end Published2.Links.SurfaceGroup
