/-
The adjoint action of a Hopf algebra: it is a homomorphism of modules, and its coinvariants.
-/
import Canon.Lemmas.Hopf.Adjoint

/-!
# The adjoint action: module structure and coinvariants

Writing `x ▷ y` for `Hopf.adjoint R x y = ∑ x₁ * y * S x₂`:

* `Hopf.lift_adjoint_map_adjoint_comul`: the adjoint action `A ⊗ A → A` is a homomorphism of
  modules, `∑ (z₁ ▷ x) ▷ (z₂ ▷ y) = z ▷ (x ▷ y)`;
* `Hopf.lift_adjoint_mul_antipode_antipode_comul`: `∑ x₁ ▷ (y * S (S x₂)) = x * y`, and
  `Hopf.sum_mul_antipode_mul_antipode_antipode`: `∑ (y * S x₂) * S (S x₁) = ε x • y`;
* `Hopf.map_adjoint_eq_counit_smul_iff`: a linear map `f` out of `A` satisfies
  `f (x ▷ y) = ε x • f y` for all `x`, `y` exactly when `f (x * y) = f (y * S (S x))` for all
  `x`, `y`;
* `Hopf.span_adjoint_sub_eq`: the span of the elements `x ▷ y - ε x • y` is the span of the
  elements `x * y - y * S (S x)`, and `Hopf.adjoint_mem_span_adjoint_sub`: it is stable under
  the adjoint action.
-/

open HopfAlgebra
open scoped Coalgebra TensorProduct

namespace Hopf

section Semiring

variable {R : Type*} {A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]

/-- The adjoint action `A ⊗ A → A` is a homomorphism of modules, for the adjoint action on `A`
and the action through the coproduct on `A ⊗ A`: `∑ (z₁ ▷ x) ▷ (z₂ ▷ y) = z ▷ (x ▷ y)`. -/
theorem lift_adjoint_map_adjoint_comul (z x y : A) :
    TensorProduct.lift (adjoint R)
        (TensorProduct.map ((adjoint R).flip x) ((adjoint R).flip y) (Coalgebra.comul z)) =
      adjoint R z (adjoint R x y) := by
  have h : TensorProduct.lift (adjoint R) ∘ₗ
        TensorProduct.map ((adjoint R).flip x) ((adjoint R).flip y) =
      (adjoint R).flip y ∘ₗ LinearMap.mul' R A ∘ₗ
        TensorProduct.map ((adjoint R).flip x) LinearMap.id := by
    ext p q
    simp [adjoint_mul_left]
  rw [← LinearMap.comp_apply, h, LinearMap.comp_apply, LinearMap.comp_apply,
    mul_map_adjoint_comul, LinearMap.flip_apply, adjoint_mul_left]

/-- `∑ x₁ ▷ (y * S (S x₂)) = x * y`. -/
theorem lift_adjoint_mul_antipode_antipode_comul (x y : A) :
    TensorProduct.lift ((adjoint R).compl₂ (LinearMap.mulLeft R y ∘ₗ antipode R ∘ₗ antipode R))
        (Coalgebra.comul x) = x * y := by
  obtain ⟨F, hF⟩ : ∃ F : A ⊗[R] (A ⊗[R] A) →ₗ[R] A, F =
      LinearMap.mul' R A ∘ₗ TensorProduct.map (LinearMap.mulRight R y)
        (antipode R ∘ₗ LinearMap.mul' R A ∘ₗ (antipode R).lTensor A) := ⟨_, rfl⟩
  have h1 : ∀ (t : A ⊗[R] A) (c : A),
      F (TensorProduct.assoc R A A A (t ⊗ₜ[R] c)) =
        adjointAux R (y * antipode R (antipode R c)) t := by
    intro t c
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [hF, antipode_mul_antidistrib, mul_assoc]
    | add t u ht hu => rw [TensorProduct.add_tmul, map_add, map_add, ht, hu, map_add]
  have h2 : TensorProduct.lift
        ((adjoint R).compl₂ (LinearMap.mulLeft R y ∘ₗ antipode R ∘ₗ antipode R)) =
      F ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
        (Coalgebra.comul (R := R) (A := A)).rTensor A := by
    ext p c
    simp [h1, adjoint_apply]
  have h3 : F ∘ₗ (Coalgebra.comul (R := R) (A := A)).lTensor A =
      (LinearMap.mulRight R y ∘ₗ (TensorProduct.rid R A).toLinearMap) ∘ₗ
        (Coalgebra.counit (R := R) (A := A)).lTensor A := by
    ext a c
    simp [hF, mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one]
  calc TensorProduct.lift
        ((adjoint R).compl₂ (LinearMap.mulLeft R y ∘ₗ antipode R ∘ₗ antipode R))
        (Coalgebra.comul x)
      = F (TensorProduct.assoc R A A A
          ((Coalgebra.comul (R := R) (A := A)).rTensor A (Coalgebra.comul x))) := by
        rw [h2]; rfl
    _ = F ((Coalgebra.comul (R := R) (A := A)).lTensor A (Coalgebra.comul x)) := by
        rw [Coalgebra.coassoc_apply]
    _ = (LinearMap.mulRight R y ∘ₗ (TensorProduct.rid R A).toLinearMap)
          ((Coalgebra.counit (R := R) (A := A)).lTensor A (Coalgebra.comul x)) :=
        LinearMap.congr_fun h3 (Coalgebra.comul x)
    _ = x * y := by simp

/-- `∑ (y * S x₂) * S (S x₁) = ε x • y`. -/
theorem mul_antipode_mul_antipode_antipode_comul (x y : A) :
    LinearMap.mul' R A (TensorProduct.comm R A A
      (TensorProduct.map (antipode R ∘ₗ antipode R) (LinearMap.mulLeft R y ∘ₗ antipode R)
        (Coalgebra.comul x))) = Coalgebra.counit (R := R) x • y := by
  have h : LinearMap.mul' R A ∘ₗ (TensorProduct.comm R A A).toLinearMap ∘ₗ
        TensorProduct.map (antipode R ∘ₗ antipode R) (LinearMap.mulLeft R y ∘ₗ antipode R) =
      LinearMap.mulLeft R y ∘ₗ antipode R ∘ₗ LinearMap.mul' R A ∘ₗ (antipode R).rTensor A := by
    ext a c
    simp [antipode_mul_antidistrib, mul_assoc]
  have h' := LinearMap.congr_fun h (Coalgebra.comul x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h'
  rw [h', mul_antipode_rTensor_comul_apply]
  simp [Algebra.algebraMap_eq_smul_one]

/-- `∑ x₁ ▷ (y * S (S x₂)) = x * y`, as a sum over a representation of the coproduct. -/
theorem sum_adjoint_mul_antipode_antipode (x y : A) :
    ∑ i ∈ (ℛ R x).index,
      adjoint R ((ℛ R x).left i) (y * antipode R (antipode R ((ℛ R x).right i))) = x * y := by
  have h := lift_adjoint_mul_antipode_antipode_comul (R := R) x y
  rw [← (ℛ R x).eq] at h
  simpa [map_sum] using h

/-- `∑ (y * S x₂) * S (S x₁) = ε x • y`, as a sum over a representation of the coproduct. -/
theorem sum_mul_antipode_mul_antipode_antipode (x y : A) :
    ∑ i ∈ (ℛ R x).index,
      y * antipode R ((ℛ R x).right i) * antipode R (antipode R ((ℛ R x).left i)) =
        Coalgebra.counit (R := R) x • y := by
  have h := mul_antipode_mul_antipode_antipode_comul (R := R) x y
  rw [← (ℛ R x).eq] at h
  simpa [map_sum] using h

/-- A linear map `f` out of a Hopf algebra is invariant under the adjoint action,
`f (x ▷ y) = ε x • f y`, exactly when `f (x * y) = f (y * S (S x))` for all `x` and `y`. -/
theorem map_adjoint_eq_counit_smul_iff {M : Type*} [AddCommMonoid M] [Module R M]
    (f : A →ₗ[R] M) :
    (∀ x y : A, f (adjoint R x y) = Coalgebra.counit (R := R) x • f y) ↔
      ∀ x y : A, f (x * y) = f (y * antipode R (antipode R x)) := by
  constructor
  · intro h x y
    rw [← sum_adjoint_mul_antipode_antipode (R := R) x y, map_sum]
    simp_rw [h, ← map_smul, ← map_sum]
    congr 1
    conv_rhs => rw [← Coalgebra.sum_counit_smul (ℛ R x)]
    simp [Finset.mul_sum, map_sum]
  · intro h x y
    rw [adjoint_eq_sum, map_sum]
    have h' : ∀ i, f ((ℛ R x).left i * y * antipode R ((ℛ R x).right i)) =
        f (y * antipode R ((ℛ R x).right i) * antipode R (antipode R ((ℛ R x).left i))) :=
      fun i => by rw [mul_assoc, h]
    simp_rw [h', ← map_sum, sum_mul_antipode_mul_antipode_antipode, map_smul]

end Semiring

section Ring

variable {R : Type*} {A : Type*} [CommRing R] [Ring A] [HopfAlgebra R A]

/-- The span of the elements `x ▷ y - ε x • y` is the span of the elements
`x * y - y * S (S x)`. -/
theorem span_adjoint_sub_eq :
    Submodule.span R
        (Set.range fun p : A × A => adjoint R p.1 p.2 - Coalgebra.counit (R := R) p.1 • p.2) =
      Submodule.span R
        (Set.range fun p : A × A => p.1 * p.2 - p.2 * antipode R (antipode R p.1)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨⟨x, y⟩, rfl⟩
    have h : adjoint R x y - Coalgebra.counit (R := R) x • y =
        ∑ i ∈ (ℛ R x).index, ((ℛ R x).left i * (y * antipode R ((ℛ R x).right i)) -
          (y * antipode R ((ℛ R x).right i)) * antipode R (antipode R ((ℛ R x).left i))) := by
      rw [Finset.sum_sub_distrib, sum_mul_antipode_mul_antipode_antipode, adjoint_eq_sum]
      simp [mul_assoc]
    simp only [SetLike.mem_coe]
    rw [h]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span
      ⟨((ℛ R x).left i, y * antipode R ((ℛ R x).right i)), rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨⟨x, y⟩, rfl⟩
    have h : x * y - y * antipode R (antipode R x) =
        ∑ i ∈ (ℛ R x).index,
          (adjoint R ((ℛ R x).left i) (y * antipode R (antipode R ((ℛ R x).right i))) -
            Coalgebra.counit (R := R) ((ℛ R x).left i) •
              (y * antipode R (antipode R ((ℛ R x).right i)))) := by
      rw [Finset.sum_sub_distrib, sum_adjoint_mul_antipode_antipode (R := R)]
      congr 1
      conv_lhs => rw [← Coalgebra.sum_counit_smul (ℛ R x)]
      simp [Finset.mul_sum, map_sum]
    simp only [SetLike.mem_coe]
    rw [h]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span
      ⟨((ℛ R x).left i, y * antipode R (antipode R ((ℛ R x).right i))), rfl⟩

/-- The span of the elements `x ▷ y - ε x • y` is stable under the adjoint action. -/
theorem adjoint_mem_span_adjoint_sub (z : A) {w : A}
    (hw : w ∈ Submodule.span R
      (Set.range fun p : A × A => adjoint R p.1 p.2 - Coalgebra.counit (R := R) p.1 • p.2)) :
    adjoint R z w ∈ Submodule.span R
      (Set.range fun p : A × A => adjoint R p.1 p.2 - Coalgebra.counit (R := R) p.1 • p.2) := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨⟨x, y⟩, rfl⟩ := hw
    have h : adjoint R z (adjoint R x y - Coalgebra.counit (R := R) x • y) =
        (adjoint R (z * x) y - Coalgebra.counit (R := R) (z * x) • y) -
          Coalgebra.counit (R := R) x • (adjoint R z y - Coalgebra.counit (R := R) z • y) := by
      rw [map_sub, map_smul, adjoint_mul_left, Bialgebra.counit_mul, smul_sub, smul_smul,
        mul_comm]
      abel
    rw [h]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨(z * x, y), rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(z, y), rfl⟩))
  | zero => simp
  | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu

end Ring

end Hopf
