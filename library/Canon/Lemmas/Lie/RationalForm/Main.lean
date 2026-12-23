import Canon.Lemmas.Lie.RationalForm.BilinForm
import Canon.Lemmas.Lie.RationalForm.Centralizer
import Canon.Lemmas.Lie.RationalForm.Coweight
import Canon.Lemmas.Lie.RationalForm.GradeZero
import Canon.Lemmas.Lie.RationalForm.Grading
import Canon.Lemmas.Lie.RationalForm.Independent
import Canon.Lemmas.Lie.RationalForm.Span
import Canon.Lemmas.Lie.RationalForm.Triangular
import Canon.Lemmas.LinearAlgebra.ScalarExtension
import Mathlib.RingTheory.TensorProduct.Free

/-!
# The rational form of a split semisimple Lie algebra over a `ℚ`-algebra

Let `k` be a commutative `ℚ`-algebra, `g` a Lie algebra over `k`, finitely generated as a
module, with Chevalley generators (`LieAlgebra.Basis`) and with an invariant bilinear form `B`
such that `B x = 0` only for `x = 0`.  Then the rational form `g₀` of `g` is a
finite-dimensional Lie algebra over `ℚ`, it spans `g` over `k`, and families of elements of `g₀`
that are linearly independent over `ℚ` are linearly independent over `k`: `g = k ⊗[ℚ] g₀`.

## Main statements

* `LieAlgebra.Basis.linearIndependent_of_mem_ratForm`: independence over `ℚ` implies
  independence over `k` for families in the rational form.
* `LieAlgebra.Basis.finite_ratForm`: the rational form is finite-dimensional.
* `LieAlgebra.Basis.ratFormTensorEquiv`: the isomorphism `k ⊗[ℚ] g₀ ≃ g` of Lie algebras
  over `k`.
* `LieAlgebra.Basis.exists_bilinForm_ratForm`: an invariant form on `g` with rational values
  `c * B (h i) (h i)` restricts, after multiplication by `c`, to a non-degenerate invariant
  form on `g₀`.
-/

open scoped TensorProduct

namespace LieAlgebra.Basis

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} [Finite I]
  {g : Type*} [LieRing g] [LieAlgebra k g] [LieAlgebra ℚ g] [IsScalarTower ℚ k g]
  {H : LieSubalgebra k g}

theorem linearIndependent_of_mem_ratForm (b : Basis I H) (B : LinearMap.BilinForm k g)
    (hB : ∀ x, (∀ y, B x y = 0) → x = 0) (hinv : B.lieInvariant g)
    {ι : Type*} (v : ι → g) (hv : ∀ i, v i ∈ b.ratForm) (hli : LinearIndependent ℚ v) :
    LinearIndependent k v := by
  obtain ⟨ρ, hρh, hρe, hρf⟩ := b.exists_principal_coweight
  refine Submodule.linearIndependent_of_forall_sum_smul_eq_zero b.ratForm.toSubmodule
    (fun m a ha x hx h => ?_) v hv hli
  exact b.eq_zero_of_sum_smul_eq_zero ρ hρe hρf (b.ratForm_le_iSup_principalGrade ρ hρe hρf)
    (b.ratForm_inf_principalGrade_zero_le ρ hρh hρe hρf b.ratForm_le_triangular)
    (fun d hd x hx hf => b.eq_zero_of_mem_principalGrade_of_pos B hB hinv ρ hρe hd hx hf)
    (fun d hd x hx he => b.eq_zero_of_mem_principalGrade_of_neg B hB hinv ρ hρf hd hx he)
    a ha x hx h

theorem finite_ratForm [Nontrivial k] [Module.Finite k g] (b : Basis I H)
    (B : LinearMap.BilinForm k g) (hB : ∀ x, (∀ y, B x y = 0) → x = 0)
    (hinv : B.lieInvariant g) : Module.Finite ℚ b.ratForm :=
  Submodule.finite_of_forall_linearIndependent b.ratForm.toSubmodule
    fun _ v hv hli => b.linearIndependent_of_mem_ratForm B hB hinv v hv hli

/-- The natural homomorphism `k ⊗[ℚ] g₀ → g` is bijective. -/
theorem ratFormTensorHom_bijective (b : Basis I H) (B : LinearMap.BilinForm k g)
    (hB : ∀ x, (∀ y, B x y = 0) → x = 0) (hinv : B.lieInvariant g) :
    Function.Bijective b.ratFormTensorHom := by
  constructor
  · let v := Module.Free.chooseBasis ℚ b.ratForm
    let w := Algebra.TensorProduct.basis k v
    have hli : LinearIndependent k fun i => (v i : g) :=
      b.linearIndependent_of_mem_ratForm B hB hinv _ (fun i => (v i).2)
        (v.linearIndependent.map' b.ratForm.toSubmodule.subtype (Submodule.ker_subtype _))
    have hf : (b.ratFormTensorHom : k ⊗[ℚ] b.ratForm →ₗ[k] g) =
        Finsupp.linearCombination k (fun i => (v i : g)) ∘ₗ (w.repr : _ →ₗ[k] _) :=
      w.ext fun i => by
        simp [w, Algebra.TensorProduct.basis_apply]
    intro x y hxy
    have h : (b.ratFormTensorHom : k ⊗[ℚ] b.ratForm →ₗ[k] g) x =
        (b.ratFormTensorHom : k ⊗[ℚ] b.ratForm →ₗ[k] g) y := hxy
    rw [hf, LinearMap.comp_apply, LinearMap.comp_apply] at h
    exact w.repr.injective (hli h)
  · intro x
    have hx : x ∈ Submodule.span k (b.ratForm : Set g) := by
      rw [b.span_ratForm]
      exact Submodule.mem_top
    have hle : Submodule.span k (b.ratForm : Set g) ≤
        LinearMap.range (b.ratFormTensorHom : k ⊗[ℚ] b.ratForm →ₗ[k] g) :=
      Submodule.span_le.mpr fun y hy => ⟨1 ⊗ₜ[ℚ] ⟨y, hy⟩, by simp⟩
    exact hle hx

/-- The isomorphism `k ⊗[ℚ] g₀ ≃ g` of Lie algebras over `k`, sending `c ⊗ x` to `c • x`. -/
noncomputable def ratFormTensorEquiv (b : Basis I H) (B : LinearMap.BilinForm k g)
    (hB : ∀ x, (∀ y, B x y = 0) → x = 0) (hinv : B.lieInvariant g) :
    k ⊗[ℚ] b.ratForm ≃ₗ⁅k⁆ g :=
  LieEquiv.ofBijective b.ratFormTensorHom (b.ratFormTensorHom_bijective B hB hinv)

@[simp]
theorem ratFormTensorEquiv_tmul (b : Basis I H) (B : LinearMap.BilinForm k g)
    (hB : ∀ x, (∀ y, B x y = 0) → x = 0) (hinv : B.lieInvariant g) (c : k) (x : b.ratForm) :
    b.ratFormTensorEquiv B hB hinv (c ⊗ₜ[ℚ] x) = c • (x : g) := rfl

/-- A basis of the rational form over `ℚ` is a basis of `g` over `k`. -/
theorem exists_basis_ratForm [Nontrivial k] [Module.Finite k g] (b : Basis I H)
    (B : LinearMap.BilinForm k g) (hB : ∀ x, (∀ y, B x y = 0) → x = 0)
    (hinv : B.lieInvariant g) :
    ∃ (n : ℕ) (v : Module.Basis (Fin n) ℚ b.ratForm) (v' : Module.Basis (Fin n) k g),
      ∀ i, v' i = ((v i : b.ratForm) : g) := by
  have := b.finite_ratForm B hB hinv
  refine ⟨_, Module.finBasis ℚ b.ratForm,
    (Algebra.TensorProduct.basis k (Module.finBasis ℚ b.ratForm)).map
      (b.ratFormTensorEquiv B hB hinv).toLinearEquiv, fun i => ?_⟩
  rw [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply]
  change b.ratFormTensorEquiv B hB hinv (1 ⊗ₜ[ℚ] Module.finBasis ℚ b.ratForm i) = _
  rw [ratFormTensorEquiv_tmul, one_smul]

/-- **The rational form of an invariant form.**  Let `B` be a symmetric invariant bilinear form
on `g` with `B x = 0` only for `x = 0`, and `c` an invertible scalar such that every
`c * B (h i) (h i)` is a rational number `q i`.  Then `c * B` restricts to a bilinear form `B₀`
on the rational form with rational values, which is symmetric, invariant and non-degenerate,
with `B₀ (h i) (h i) = q i`. -/
theorem exists_bilinForm_ratForm [Nontrivial k] [Module.Finite k g] (b : Basis I H)
    (B : LinearMap.BilinForm k g) (hB : ∀ x, (∀ y, B x y = 0) → x = 0) (hsymm : B.IsSymm)
    (hinv : B.lieInvariant g) (c : k) (hc : IsUnit c) (q : I → ℚ)
    (hq : ∀ i, c * B (b.h i) (b.h i) = algebraMap ℚ k (q i)) :
    ∃ B₀ : LinearMap.BilinForm ℚ b.ratForm,
      (∀ x y : b.ratForm, algebraMap ℚ k (B₀ x y) = c * B x y) ∧
      B₀.IsSymm ∧ B₀.lieInvariant b.ratForm ∧ Function.Bijective B₀ ∧
      ∀ i, B₀ (b.ratBasis.h i) (b.ratBasis.h i) = q i := by
  obtain ⟨ρ, hρh, hρe, hρf⟩ := b.exists_principal_coweight
  have hmem : ∀ x y : b.ratForm, ∃ r : ℚ, algebraMap ℚ k r = c * B x y := fun x y =>
    b.mul_bilinForm_mem_range_algebraMap B hinv ρ hρh (b.ratForm_le_iSup_principalGrade ρ hρe hρf)
      (b.ratForm_inf_principalGrade_zero_le ρ hρh hρe hρf b.ratForm_le_triangular) c q hq x.2 y.2
  choose β hβ using hmem
  have hinj : Function.Injective (algebraMap ℚ k) := (algebraMap ℚ k).injective
  have hadd : ∀ x y : b.ratForm, ((x + y : b.ratForm) : g) = x + y := fun _ _ => rfl
  have hsm : ∀ (r : ℚ) (x : b.ratForm), ((r • x : b.ratForm) : g) = algebraMap ℚ k r • (x : g) :=
    fun r x => (algebraMap_smul k r (x : g)).symm
  let B₀ : LinearMap.BilinForm ℚ b.ratForm := LinearMap.mk₂ ℚ β
    (fun x x' y => hinj (by
      rw [map_add, hβ, hβ, hβ, hadd, map_add, LinearMap.add_apply, mul_add]))
    (fun r x y => hinj (by
      rw [smul_eq_mul, map_mul, hβ, hβ, hsm, map_smul, LinearMap.smul_apply, smul_eq_mul,
        mul_left_comm]))
    (fun x y y' => hinj (by rw [map_add, hβ, hβ, hβ, hadd, map_add, mul_add]))
    (fun r x y => hinj (by
      rw [smul_eq_mul, map_mul, hβ, hβ, hsm, map_smul, smul_eq_mul, mul_left_comm]))
  have hB₀ : ∀ x y : b.ratForm, algebraMap ℚ k (B₀ x y) = c * B x y := hβ
  have hfin := b.finite_ratForm B hB hinv
  refine ⟨B₀, hB₀, ⟨fun x y => hinj ?_⟩, fun z x y => hinj ?_, ?_, fun i => hinj ?_⟩
  · rw [hB₀, hB₀, hsymm.eq]
  · rw [map_neg, hB₀, hB₀, LieSubalgebra.coe_bracket, LieSubalgebra.coe_bracket, hinv,
      mul_neg]
  · have hker : Function.Injective B₀ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hx0 : ∀ y ∈ Submodule.span k (b.ratForm : Set g), B x y = 0 := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem y hy =>
          have h1 := hB₀ x ⟨y, hy⟩
          rw [hx, LinearMap.zero_apply, map_zero] at h1
          exact hc.mul_right_eq_zero.mp h1.symm
        | zero => exact map_zero _
        | add y y' _ _ hy hy' => rw [map_add, hy, hy', add_zero]
        | smul a y _ hy => rw [map_smul, hy, smul_zero]
      have hx1 : (x : g) = 0 :=
        hB _ fun y => hx0 y (by rw [b.span_ratForm]; exact Submodule.mem_top)
      exact Subtype.ext hx1
    exact ⟨hker, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℚ) (V := b.ratForm)).symm).mp hker⟩
  · rw [hB₀]
    exact hq i

end LieAlgebra.Basis
