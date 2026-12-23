/-
The algebra of functions on the group ℤ/2 × ℤ/2 over a power series ring, with the coproduct of
the group and the universal R-matrix of a bicharacter.
-/
import Canon.Hadic.Convergent
import Canon.Lemmas.Hadic.FiniteBasis
import Canon.Lemmas.Hadic.Linear
import Canon.Lemmas.Hadic.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Algebra.Pi

/-!
# Functions on `ℤ/2 × ℤ/2` with values in `k⟦X⟧`

The algebra `Hadic.QuadFun k` of functions on the group `G = ℤ/2 × ℤ/2` with values in the
power series ring `k⟦X⟧` is a commutative and cocommutative Hopf algebra of rank `4`: the
coproduct is `Δ f = ∑ f(a + b) • δ_a ⊗̂ δ_b`, the antipode is the identity, since every element of
`G` is its own inverse.  The bicharacter `(a, b) ↦ (-1)^(a₁ b₂)` of `G` gives the universal
R-matrix `R = ∑ (-1)^(a₁ b₂) • δ_a ⊗̂ δ_b`; this is the function algebra form of the quantum
double of the group `ℤ/2`.  Here `R₂₁ R = ∑ δ_a ⊗̂ χ_a`, where the `χ_a` are the characters
`b ↦ (-1)^(a₁ b₂ + a₂ b₁)`, and the Fourier transform `δ_a ↦ χ_a` is invertible when `2` is.

The file gives these data and their first properties, as a model on which notions for
topological Hopf algebras over `k⟦X⟧` can be tested.
-/

open PowerSeries TensorProduct

namespace Hadic

/-- The group `ℤ/2 × ℤ/2`. -/
abbrev Quad : Type := ZMod 2 × ZMod 2

namespace Quad

/-- The sign `(-1)^(a₁ b₂)` of two elements of `ℤ/2 × ℤ/2`, a bicharacter. -/
def sgn (a b : Quad) : ℤ := (-1) ^ (a.1.val * b.2.val)

/-- The sign `(-1)^(a₁ b₂ + a₂ b₁)`, a nondegenerate symmetric bicharacter. -/
def chiSgn (a b : Quad) : ℤ := sgn a b * sgn b a

theorem chiSgn_orthogonal : ∀ a c : Quad,
    ∑ b : Quad, chiSgn a b * chiSgn b c = if a = c then 4 else 0 := by decide

theorem sgn_mul_self : ∀ a b : Quad, sgn a b * sgn a b = 1 := by decide

theorem neg_eq : ∀ a : Quad, -a = a := by decide

theorem sum_sgn_self : ∑ a : Quad, sgn a a = 2 := by decide

theorem sum_sgn_mul_chiSgn : ∀ c : Quad, ∑ a : Quad, sgn a a * chiSgn a c = 2 * sgn c c := by
  decide

end Quad

open Quad

variable (k : Type*) [CommRing k]

/-- The algebra of functions on `ℤ/2 × ℤ/2` with values in `k⟦X⟧`. -/
abbrev QuadFun : Type _ := Quad → k⟦X⟧

namespace QuadFun

/-- The algebra of functions on `ℤ/2 × ℤ/2` is separated and complete. -/
theorem isAdicComplete : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (QuadFun k) :=
  isAdicComplete_pi X Quad

/-- The indicator function `δ_a` of an element `a`. -/
noncomputable def dirac (a : Quad) : QuadFun k := Pi.single a 1

theorem dirac_apply (a b : Quad) : dirac k a b = if b = a then 1 else 0 := by
  simp [dirac, Pi.single_apply]

/-- The indicator functions are orthogonal idempotents. -/
theorem dirac_mul_dirac (a b : Quad) :
    dirac k a * dirac k b = if a = b then dirac k a else 0 := by
  funext c
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    by_cases hca : c = a <;> simp [hca, dirac_apply]
  · rw [if_neg hab]
    simp only [Pi.mul_apply, dirac_apply, Pi.zero_apply]
    by_cases hca : c = a
    · subst hca
      simp [hab]
    · simp [hca]

/-- The indicator functions sum to `1`. -/
theorem sum_dirac : ∑ a, dirac k a = 1 := by
  funext c
  simp [Finset.sum_apply, dirac_apply]

/-- A function is the combination of the indicator functions with its values as coefficients. -/
theorem sum_smul_dirac (f : QuadFun k) : ∑ a, f a • dirac k a = f := by
  funext c
  simp [Finset.sum_apply, dirac_apply]

/-- The tensors `δ_a ⊗̂ δ_b` are orthogonal idempotents of the completed tensor square. -/
theorem tmul_dirac_mul (a b a' b' : Quad) :
    tmul k (dirac k a) (dirac k b) * tmul k (dirac k a') (dirac k b') =
      if a = a' ∧ b = b' then tmul k (dirac k a) (dirac k b) else 0 := by
  rw [tmul_mul_tmul, dirac_mul_dirac, dirac_mul_dirac]
  by_cases ha : a = a'
  · by_cases hb : b = b'
    · simp [ha, hb]
    · simp [ha, hb, tmul_zero]
  · simp [ha, zero_tmul]

/-- The tensors `δ_a ⊗̂ δ_b` sum to `1`. -/
theorem sum_tmul_dirac : ∑ a, ∑ b, tmul k (dirac k a) (dirac k b) = 1 := by
  simp_rw [← tmul_sum, ← sum_tmul, sum_dirac, tmul_one_one]

/-- The product of two combinations of the tensors `δ_a ⊗̂ δ_b` is the combination with the
products of the coefficients. -/
theorem sum_smul_tmul_mul (u v : Quad → Quad → k⟦X⟧) :
    (∑ a, ∑ b, u a b • tmul k (dirac k a) (dirac k b)) *
        (∑ a, ∑ b, v a b • tmul k (dirac k a) (dirac k b)) =
      ∑ a, ∑ b, (u a b * v a b) • tmul k (dirac k a) (dirac k b) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single a]
  · rw [Finset.mul_sum, Finset.sum_eq_single b]
    · rw [smul_mul_smul_comm, tmul_dirac_mul, if_pos ⟨rfl, rfl⟩]
    · intro b' _ hb'
      rw [smul_mul_smul_comm, tmul_dirac_mul, if_neg (fun h => hb' h.2.symm), smul_zero]
    · intro h
      exact absurd (Finset.mem_univ b) h
  · intro a' _ ha'
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun b' _ => ?_
    rw [smul_mul_smul_comm, tmul_dirac_mul, if_neg (fun h => ha' h.1.symm), smul_zero]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- The coproduct of the algebra of functions on the group `ℤ/2 × ℤ/2`, with values in the
completed tensor square: `Δ f = ∑ f(a + b) • δ_a ⊗̂ δ_b`. -/
noncomputable def comul : QuadFun k →ₐ[k⟦X⟧] completedTensor k (QuadFun k) (QuadFun k) :=
  AlgHom.ofLinearMap
    (∑ a : Quad, ∑ b : Quad, (LinearMap.proj (a + b) : QuadFun k →ₗ[k⟦X⟧] k⟦X⟧).smulRight
      (tmul k (dirac k a) (dirac k b)))
    (by
      simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
        Pi.one_apply, one_smul]
      exact sum_tmul_dirac k)
    (fun f g => by
      simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
        Pi.mul_apply]
      rw [sum_smul_tmul_mul])

theorem comul_apply (f : QuadFun k) :
    comul k f = ∑ a, ∑ b, f (a + b) • tmul k (dirac k a) (dirac k b) := by
  simp [comul]

/-- The coproduct of a function, evaluated at `(c, d)` by the form `ev_c ⊗̂ ev_d`, is its value
at `c + d`. -/
theorem completedTensorForm_proj_comul (f : QuadFun k) (c d : Quad) :
    completedTensorForm k (LinearMap.proj c) (LinearMap.proj d) (comul k f) = f (c + d) := by
  rw [comul_apply, map_sum, Finset.sum_eq_single c]
  · rw [map_sum, Finset.sum_eq_single d]
    · rw [map_smul, completedTensorForm_tmul, LinearMap.proj_apply, LinearMap.proj_apply,
        dirac_apply, dirac_apply, if_pos rfl, if_pos rfl, mul_one, smul_eq_mul, mul_one]
    · intro b _ hb
      rw [map_smul, completedTensorForm_tmul, LinearMap.proj_apply, LinearMap.proj_apply,
        dirac_apply k b d, if_neg (Ne.symm hb), mul_zero, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ d) h
  · intro a _ ha
    rw [map_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [map_smul, completedTensorForm_tmul, LinearMap.proj_apply, LinearMap.proj_apply,
      dirac_apply k a c, if_neg (Ne.symm ha), zero_mul, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ c) h

/-- The algebra map `f ↦ f ∘ π` from the functions on `ℤ/2` to the functions on `ℤ/2 × ℤ/2`,
for a map `π : ℤ/2 × ℤ/2 → ℤ/2`. -/
noncomputable def pullback (π : Quad → ZMod 2) : (ZMod 2 → k⟦X⟧) →ₐ[k⟦X⟧] QuadFun k :=
  AlgHom.pi fun x => Pi.evalAlgHom k⟦X⟧ (fun _ => k⟦X⟧) (π x)

theorem pullback_apply (π : Quad → ZMod 2) (f : ZMod 2 → k⟦X⟧) (x : Quad) :
    pullback k π f x = f (π x) :=
  rfl

/-- The pullback along a surjection is injective. -/
theorem pullback_injective {π : Quad → ZMod 2} (hπ : Function.Surjective π) :
    Function.Injective (pullback k π) := fun f g h => by
  funext u
  obtain ⟨x, rfl⟩ := hπ u
  exact congrFun h x

/-- The subalgebra of the functions on `ℤ/2 × ℤ/2` that factor through a surjection onto `ℤ/2`
is topologically free, of rank two. -/
theorem isTopologicallyFree_range_pullback [Nontrivial k] {π : Quad → ZMod 2}
    (hπ : Function.Surjective π) : IsTopologicallyFree k (pullback k π).range :=
  isTopologicallyFree_of_linearEquiv_pi k
    (AlgEquiv.ofInjective (pullback k π) (pullback_injective k hπ)).toLinearEquiv

/-- The universal R-matrix `∑ (-1)^(a₁ b₂) • δ_a ⊗̂ δ_b` of the algebra of functions on
`ℤ/2 × ℤ/2`, given by a bicharacter of the group. -/
noncomputable def rMatrix : completedTensor k (QuadFun k) (QuadFun k) :=
  ∑ a : Quad, ∑ b : Quad, (sgn a b : k⟦X⟧) • tmul k (dirac k a) (dirac k b)

/-- The character `χ_a`, with `χ_a(b) = (-1)^(a₁ b₂ + a₂ b₁)`. -/
noncomputable def chi (a : Quad) : QuadFun k := fun b => (chiSgn a b : k⟦X⟧)

/-- The flip of the universal R-matrix times the universal R-matrix is `∑ δ_a ⊗̂ χ_a`. -/
theorem comm_rMatrix_mul_rMatrix :
    completedTensorComm k (QuadFun k) (QuadFun k) (rMatrix k) * rMatrix k =
      ∑ a, tmul k (dirac k a) (chi k a) := by
  have h1 : completedTensorComm k (QuadFun k) (QuadFun k) (rMatrix k) =
      ∑ a : Quad, ∑ b : Quad, (sgn b a : k⟦X⟧) • tmul k (dirac k a) (dirac k b) := by
    rw [rMatrix, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, completedTensorComm_tmul]
  rw [h1, rMatrix, sum_smul_tmul_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [← sum_smul_dirac k (chi k a), tmul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [tmul_smul, chi, chiSgn, mul_comm]
  push_cast
  rfl

/-- The Fourier transform of the group `ℤ/2 × ℤ/2`: the linear map that sends `f` to the
combination `∑ f(a) • χ_a` of the characters. -/
noncomputable def fourier : QuadFun k →ₗ[k⟦X⟧] QuadFun k :=
  ∑ a : Quad, (LinearMap.proj a : QuadFun k →ₗ[k⟦X⟧] k⟦X⟧).smulRight (chi k a)

theorem fourier_eq_sum (f : QuadFun k) : fourier k f = ∑ a, f a • chi k a := by
  simp [fourier]

theorem fourier_apply (f : QuadFun k) (c : Quad) :
    fourier k f c = ∑ a, f a * (chiSgn a c : k⟦X⟧) := by
  simp [fourier, chi, Finset.sum_apply]

/-- The Fourier transform sends the indicator function `δ_a` to the character `χ_a`. -/
theorem fourier_dirac (a : Quad) : fourier k (dirac k a) = chi k a := by
  funext c
  rw [fourier_apply]
  simp [dirac_apply, chi]

/-- The Fourier transform applied twice is multiplication by the order `4` of the group. -/
theorem fourier_fourier (f : QuadFun k) : fourier k (fourier k f) = (4 : k⟦X⟧) • f := by
  funext c
  rw [fourier_apply]
  simp_rw [fourier_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h : ∀ a : Quad, ∑ b : Quad, f a * (chiSgn a b : k⟦X⟧) * (chiSgn b c : k⟦X⟧) =
      f a * if a = c then 4 else 0 := fun a => by
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    have h0 := congrArg (Int.cast : ℤ → k⟦X⟧) (chiSgn_orthogonal a c)
    push_cast at h0
    rw [h0]
  simp_rw [h]
  simp [mul_comm]

/-- The function `a ↦ (-1)^(a₁ a₂)`, the ribbon element of the algebra of functions. -/
noncomputable def ribbon : QuadFun k := fun a => (sgn a a : k⟦X⟧)

/-- The ribbon function is its own inverse. -/
theorem ribbon_mul_ribbon : ribbon k * ribbon k = 1 := by
  funext a
  have h := congrArg (Int.cast : ℤ → k⟦X⟧) (sgn_mul_self a a)
  push_cast at h
  exact h

/-- The Fourier transform of the ribbon function is twice the ribbon function. -/
theorem fourier_ribbon : fourier k (ribbon k) = (2 : k⟦X⟧) • ribbon k := by
  funext c
  rw [fourier_apply]
  have h := congrArg (Int.cast : ℤ → k⟦X⟧) (sum_sgn_mul_chiSgn c)
  push_cast at h
  simpa [ribbon] using h

variable [Algebra ℚ k]

theorem quarter_mul_four : (C (algebraMap ℚ k 4⁻¹) : k⟦X⟧) * 4 = 1 := by
  have h : (4 : k⟦X⟧) = C (algebraMap ℚ k 4) := by rw [map_ofNat, map_ofNat]
  rw [h, ← map_mul, ← map_mul]
  norm_num

theorem half_mul_two : (C (algebraMap ℚ k 2⁻¹) : k⟦X⟧) * 2 = 1 := by
  have h : (2 : k⟦X⟧) = C (algebraMap ℚ k 2) := by rw [map_ofNat, map_ofNat]
  rw [h, ← map_mul, ← map_mul]
  norm_num

/-- The Fourier transform as a linear automorphism; its inverse is a quarter of itself. -/
noncomputable def fourierEquiv : QuadFun k ≃ₗ[k⟦X⟧] QuadFun k :=
  { fourier k with
    invFun := fun f => (C (algebraMap ℚ k 4⁻¹) : k⟦X⟧) • fourier k f
    left_inv := fun f => by
      change (C (algebraMap ℚ k 4⁻¹) : k⟦X⟧) • fourier k (fourier k f) = f
      rw [fourier_fourier, smul_smul, quarter_mul_four, one_smul]
    right_inv := fun f => by
      change fourier k ((C (algebraMap ℚ k 4⁻¹) : k⟦X⟧) • fourier k f) = f
      rw [map_smul, fourier_fourier, smul_smul, quarter_mul_four, one_smul] }

theorem fourierEquiv_dirac (a : Quad) : fourierEquiv k (dirac k a) = chi k a :=
  fourier_dirac k a

/-- The inverse Fourier transform of the ribbon function is half the ribbon function. -/
theorem fourierEquiv_symm_ribbon :
    (fourierEquiv k).symm (ribbon k) = (C (algebraMap ℚ k 2⁻¹) : k⟦X⟧) • ribbon k := by
  rw [LinearEquiv.symm_apply_eq]
  change ribbon k = fourier k ((C (algebraMap ℚ k 2⁻¹) : k⟦X⟧) • ribbon k)
  rw [map_smul, fourier_ribbon, smul_smul, half_mul_two, one_smul]

end QuadFun

end Hadic
