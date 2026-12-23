import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The constant group scheme of a finite group over a field

For a finite group `Γ` and a field `K`, the `K`-algebra of functions `Γ → K` is a Hopf algebra:
the comultiplication sends a function `f` to `(α, β) ↦ f (α β)`, the counit is evaluation at the
unit of `Γ` and the antipode is composition with the inverse.  On the indicator functions `δ_γ`
the comultiplication is `δ_γ ↦ ∑_α δ_α ⊗ δ_(α⁻¹ γ)`.  Its spectrum is the constant group scheme of
`Γ` over `K`: it is finite, flat and locally of finite presentation over `K`, its points with
values in `K` given by the elements of `Γ` multiply as in `Γ`, and distinct elements give distinct
points.  So for a group `Γ` that is not commutative, the constant group scheme is not commutative.
-/

universe u

open TensorProduct

namespace AlgebraicGeometry.GroupScheme

/-- The algebra of functions on `Γ` with values in `K`. -/
def FiniteGroupFunctions (K : Type u) (Γ : Type) : Type u := Γ → K

namespace FiniteGroupFunctions

variable (K : Type u) [Field K] (Γ : Type)

/-- The functions on `Γ` with values in `K` form a commutative ring, with the operations taken
value by value. -/
instance : CommRing (FiniteGroupFunctions K Γ) := inferInstanceAs (CommRing (Γ → K))

/-- The functions on `Γ` with values in `K` form a `K`-algebra, the scalars being the constant
functions. -/
instance : Algebra K (FiniteGroupFunctions K Γ) := inferInstanceAs (Algebra K (Γ → K))

variable {K Γ} [DecidableEq Γ]

/-- The indicator function `δ_γ` of the element `γ`. -/
def delta (γ : Γ) : FiniteGroupFunctions K Γ := Pi.single γ (1 : K)

/-- The value of the indicator function `δ_γ` at `α`. -/
theorem delta_apply (γ α : Γ) :
    (delta γ : FiniteGroupFunctions K Γ) α = if α = γ then 1 else 0 :=
  Pi.single_apply γ (1 : K) α

/-- The indicator functions are orthogonal idempotents. -/
theorem delta_mul_delta (a b : Γ) :
    (delta a * delta b : FiniteGroupFunctions K Γ) = if a = b then delta a else 0 := by
  funext x
  change (delta a : FiniteGroupFunctions K Γ) x * (delta b : FiniteGroupFunctions K Γ) x = _
  rw [delta_apply, delta_apply]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    by_cases hx : x = a
    · rw [if_pos hx, mul_one]
      exact ((delta_apply (K := K) a x).trans (if_pos hx)).symm
    · rw [if_neg hx, mul_zero]
      exact ((delta_apply (K := K) a x).trans (if_neg hx)).symm
  · rw [if_neg hab]
    by_cases hx : x = a
    · rw [if_pos hx, if_neg (fun h => hab (hx.symm.trans h)), mul_zero]
      rfl
    · rw [if_neg hx, zero_mul]
      rfl

variable [Fintype Γ]

/-- The indicator functions sum to the constant function `1`. -/
theorem sum_delta : ∑ γ : Γ, (delta γ : FiniteGroupFunctions K Γ) = 1 :=
  Finset.univ_sum_single (1 : Γ → K)

variable (K Γ)

/-- The basis of the indicator functions. -/
noncomputable def basis : Module.Basis Γ K (FiniteGroupFunctions K Γ) := Pi.basisFun K Γ

/-- The basis of the indicator functions consists of the indicator functions. -/
theorem basis_apply (γ : Γ) : basis K Γ γ = delta γ := Pi.basisFun_apply K Γ γ

variable [Group Γ]

/-- The comultiplication of the functions on a finite group: `f ↦ ((α, β) ↦ f (α β))`, given on
the indicator functions by `δ_γ ↦ ∑_α δ_α ⊗ δ_(α⁻¹ γ)`. -/
noncomputable def comul :
    FiniteGroupFunctions K Γ →ₗ[K] FiniteGroupFunctions K Γ ⊗[K] FiniteGroupFunctions K Γ :=
  (basis K Γ).constr K fun γ => ∑ α : Γ, delta α ⊗ₜ[K] delta (α⁻¹ * γ)

/-- The counit of the functions on a group: evaluation at the unit. -/
def counit : FiniteGroupFunctions K Γ →ₗ[K] K := LinearMap.proj 1

/-- The antipode of the functions on a group: composition with the inverse. -/
def antipode : FiniteGroupFunctions K Γ →ₗ[K] FiniteGroupFunctions K Γ :=
  LinearMap.funLeft K K Inv.inv

variable {K Γ}

/-- The comultiplication on an indicator function. -/
theorem comul_delta (γ : Γ) :
    comul K Γ (delta γ) = ∑ α : Γ, delta α ⊗ₜ[K] delta (α⁻¹ * γ) := by
  rw [← basis_apply, comul, Module.Basis.constr_basis]

omit [Fintype Γ] in
/-- The counit on an indicator function. -/
theorem counit_delta (γ : Γ) : counit K Γ (delta γ) = if γ = 1 then 1 else 0 := by
  change (delta γ : FiniteGroupFunctions K Γ) 1 = _
  rw [delta_apply]
  exact if_congr eq_comm rfl rfl

omit [Fintype Γ] in
/-- The antipode on an indicator function. -/
theorem antipode_delta (γ : Γ) : antipode K Γ (delta γ) = delta γ⁻¹ := by
  funext x
  change (delta γ : FiniteGroupFunctions K Γ) x⁻¹ = (delta γ⁻¹ : FiniteGroupFunctions K Γ) x
  rw [delta_apply, delta_apply]
  exact if_congr inv_eq_iff_eq_inv rfl rfl

/-- The comultiplication is coassociative. -/
theorem coassoc_comul :
    TensorProduct.assoc K (FiniteGroupFunctions K Γ) (FiniteGroupFunctions K Γ)
        (FiniteGroupFunctions K Γ) ∘ₗ
      (comul K Γ).rTensor (FiniteGroupFunctions K Γ) ∘ₗ comul K Γ =
    (comul K Γ).lTensor (FiniteGroupFunctions K Γ) ∘ₗ comul K Γ := by
  refine (basis K Γ).ext fun c => ?_
  rw [basis_apply]
  simp only [LinearMap.comp_apply, comul_delta, map_sum, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, TensorProduct.sum_tmul, TensorProduct.tmul_sum, LinearEquiv.coe_coe,
    TensorProduct.assoc_tmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft β⁻¹) _ _ fun α => ?_
  simp only [Equiv.coe_mulLeft, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]

/-- The counit is a left counit of the comultiplication. -/
theorem rTensor_counit_comul :
    (counit K Γ).rTensor (FiniteGroupFunctions K Γ) ∘ₗ comul K Γ = TensorProduct.mk K _ _ 1 := by
  refine (basis K Γ).ext fun c => ?_
  rw [basis_apply]
  simp only [LinearMap.comp_apply, comul_delta, map_sum, LinearMap.rTensor_tmul, counit_delta,
    TensorProduct.mk_apply]
  rw [Finset.sum_eq_single (1 : Γ)]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The counit is a right counit of the comultiplication. -/
theorem lTensor_counit_comul :
    (counit K Γ).lTensor (FiniteGroupFunctions K Γ) ∘ₗ comul K Γ =
      (TensorProduct.mk K _ _).flip 1 := by
  refine (basis K Γ).ext fun c => ?_
  rw [basis_apply]
  simp only [LinearMap.comp_apply, comul_delta, map_sum, LinearMap.lTensor_tmul, counit_delta,
    LinearMap.flip_apply, TensorProduct.mk_apply]
  rw [Finset.sum_eq_single c]
  · simp
  · intro b _ hb
    have : ¬ b⁻¹ * c = 1 := fun h => hb (by rw [inv_mul_eq_one] at h; exact h)
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The comultiplication preserves the unit. -/
theorem comul_one : comul K Γ (1 : FiniteGroupFunctions K Γ) = 1 := by
  rw [← sum_delta, map_sum]
  simp only [comul_delta]
  rw [Finset.sum_comm]
  have h : ∀ α : Γ, ∑ γ : Γ, (delta α : FiniteGroupFunctions K Γ) ⊗ₜ[K]
      (delta (α⁻¹ * γ) : FiniteGroupFunctions K Γ) =
      delta α ⊗ₜ[K] (1 : FiniteGroupFunctions K Γ) := by
    intro α
    rw [← TensorProduct.tmul_sum]
    congr 1
    rw [← sum_delta]
    exact Fintype.sum_equiv (Equiv.mulLeft α⁻¹) _ _ fun γ => rfl
  rw [Finset.sum_congr rfl fun α _ => h α, ← TensorProduct.sum_tmul, sum_delta]
  rfl

/-- The comultiplication preserves products. -/
theorem mul_compr₂_comul :
    (LinearMap.mul K (FiniteGroupFunctions K Γ)).compr₂ (comul K Γ) =
      (LinearMap.mul K (FiniteGroupFunctions K Γ ⊗[K] FiniteGroupFunctions K Γ)).compl₁₂
        (comul K Γ) (comul K Γ) := by
  refine (basis K Γ).ext fun a => (basis K Γ).ext fun b => ?_
  rw [basis_apply, basis_apply]
  simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₁₂_apply, comul_delta,
    delta_mul_delta, Finset.sum_mul_sum, Algebra.TensorProduct.tmul_mul_tmul]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, comul_delta]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβ
      simp [Ne.symm hβ]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hab, map_zero]
    symm
    refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
    by_cases hαβ : α = β
    · subst hαβ
      have : ¬ α⁻¹ * a = α⁻¹ * b := fun h => hab (mul_left_cancel h)
      simp [this]
    · simp [hαβ]

/-- The first antipode law. -/
theorem mul_antipode_rTensor_comul :
    LinearMap.mul' K (FiniteGroupFunctions K Γ) ∘ₗ
        (antipode K Γ).rTensor (FiniteGroupFunctions K Γ) ∘ₗ comul K Γ =
      Algebra.linearMap K (FiniteGroupFunctions K Γ) ∘ₗ counit K Γ := by
  refine (basis K Γ).ext fun c => ?_
  rw [basis_apply]
  simp only [LinearMap.comp_apply, comul_delta, map_sum, LinearMap.rTensor_tmul, antipode_delta,
    LinearMap.mul'_apply, delta_mul_delta, counit_delta, Algebra.linearMap_apply]
  by_cases hc : c = 1
  · subst hc
    simp only [mul_one, if_true, map_one]
    rw [← sum_delta]
    exact Fintype.sum_equiv (Equiv.inv Γ) _ _ fun γ => rfl
  · rw [if_neg hc, map_zero]
    refine Finset.sum_eq_zero fun α _ => ?_
    have : ¬ α⁻¹ = α⁻¹ * c := fun h => hc (by simpa using h.symm)
    rw [if_neg this]

/-- The second antipode law. -/
theorem mul_antipode_lTensor_comul :
    LinearMap.mul' K (FiniteGroupFunctions K Γ) ∘ₗ
        (antipode K Γ).lTensor (FiniteGroupFunctions K Γ) ∘ₗ comul K Γ =
      Algebra.linearMap K (FiniteGroupFunctions K Γ) ∘ₗ counit K Γ := by
  refine (basis K Γ).ext fun c => ?_
  rw [basis_apply]
  simp only [LinearMap.comp_apply, comul_delta, map_sum, LinearMap.lTensor_tmul, antipode_delta,
    LinearMap.mul'_apply, delta_mul_delta, counit_delta, Algebra.linearMap_apply]
  by_cases hc : c = 1
  · subst hc
    simp only [mul_one, inv_inv, if_true, map_one]
    exact sum_delta
  · rw [if_neg hc, map_zero]
    refine Finset.sum_eq_zero fun α _ => ?_
    have : ¬ α = (α⁻¹ * c)⁻¹ := fun h => hc (by
      rw [mul_inv_rev, inv_inv] at h
      have h2 : c⁻¹ = 1 := by
        have := congrArg (fun x => x * α⁻¹) h
        simpa using this.symm
      simpa using h2)
    rw [if_neg this]

variable (K Γ)

/-- The bialgebra of functions on a finite group `Γ`: the comultiplication sends a function `f`
to `(α, β) ↦ f (α β)` and the counit is the evaluation at the unit of `Γ`. -/
noncomputable instance : Bialgebra K (FiniteGroupFunctions K Γ) where
  comul := comul K Γ
  counit := counit K Γ
  coassoc := coassoc_comul
  rTensor_counit_comp_comul := rTensor_counit_comul
  lTensor_counit_comp_comul := lTensor_counit_comul
  counit_one := rfl
  mul_compr₂_counit := LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
  comul_one := comul_one
  mul_compr₂_comul := mul_compr₂_comul

/-- The Hopf algebra of functions on a finite group `Γ`: the antipode is the composition with the
inverse of `Γ`. -/
noncomputable instance : HopfAlgebra K (FiniteGroupFunctions K Γ) where
  antipode := antipode K Γ
  mul_antipode_rTensor_comul := mul_antipode_rTensor_comul
  mul_antipode_lTensor_comul := mul_antipode_lTensor_comul

variable {K Γ}

/-- Evaluation of functions at an element `σ` of the group, a homomorphism of `K`-algebras. -/
def evalAt (σ : Γ) : FiniteGroupFunctions K Γ →ₐ[K] K := Pi.evalAlgHom K (fun _ : Γ => K) σ

omit [Fintype Γ] [Group Γ] in
/-- Evaluation of an indicator function. -/
theorem evalAt_delta (σ c : Γ) :
    evalAt σ (delta c : FiniteGroupFunctions K Γ) = if σ = c then 1 else 0 :=
  delta_apply c σ

/-- The convolution product of the evaluations at `σ` and at `τ` is the evaluation at `σ τ`. -/
theorem evalAt_mul_evalAt (σ τ : Γ) :
    (WithConv.toConv (evalAt σ) * WithConv.toConv (evalAt τ) :
      WithConv (FiniteGroupFunctions K Γ →ₐ[K] K)) = WithConv.toConv (evalAt (σ * τ)) := by
  apply WithConv.ofConv_injective
  apply AlgHom.toLinearMap_injective
  refine (basis K Γ).ext fun c => ?_
  rw [basis_apply]
  change (WithConv.toConv (evalAt σ) * WithConv.toConv (evalAt τ) :
      WithConv (FiniteGroupFunctions K Γ →ₐ[K] K)) (delta c) = evalAt (σ * τ) (delta c)
  rw [AlgHom.convMul_apply]
  change Algebra.TensorProduct.lift (evalAt σ) (evalAt τ) _ (comul K Γ (delta c)) = _
  rw [comul_delta, map_sum]
  simp only [Algebra.TensorProduct.lift_tmul, evalAt_delta]
  rw [Finset.sum_eq_single σ]
  · by_cases h : σ * τ = c
    · subst h
      simp
    · have : ¬ τ = σ⁻¹ * c := fun h' => h (by rw [h']; simp)
      simp [h, this]
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

end FiniteGroupFunctions

open CategoryTheory Opposite FiniteGroupFunctions

open scoped MonObj

variable (K : Type u) [Field K] (Γ : Type) [DecidableEq Γ] [Fintype Γ] [Group Γ]

/-- The constant group scheme of the finite group `Γ` over the field `K`: the spectrum of the
Hopf algebra of functions `Γ → K`. -/
noncomputable def constantGroup : Grp (Over (Spec (CommRingCat.of K))) :=
  (hopfSpec (CommRingCat.of K)).obj (op (CommHopfAlgCat.of K (FiniteGroupFunctions K Γ)))

variable {K Γ}

/-- The point of the constant group scheme with values in `K` given by an element of `Γ`. -/
noncomputable def constantPoint (σ : Γ) :
    (Spec (CommRingCat.of K)).asOver (Spec (CommRingCat.of K)) ⟶ (constantGroup K Γ).X :=
  Spec.mapMulEquiv (WithConv.toConv (evalAt σ))

/-- The points given by the elements of `Γ` multiply as in `Γ`. -/
theorem constantPoint_mul (σ τ : Γ) :
    (constantPoint σ * constantPoint τ : _ ⟶ (constantGroup K Γ).X) = constantPoint (σ * τ) :=
  (map_mul (Spec.mapMulEquiv (R := K) (S := FiniteGroupFunctions K Γ) (T := K))
    (WithConv.toConv (evalAt σ)) (WithConv.toConv (evalAt τ))).symm.trans
    (congrArg (Spec.mapMulEquiv (R := K) (S := FiniteGroupFunctions K Γ) (T := K))
      (evalAt_mul_evalAt σ τ))

/-- Distinct elements of `Γ` give distinct points of the constant group scheme. -/
theorem constantPoint_injective : Function.Injective (constantPoint (K := K) (Γ := Γ)) := by
  intro σ τ h
  have h1 : evalAt (K := K) σ = evalAt τ := WithConv.toConv_injective
    ((Spec.mapMulEquiv (R := K) (S := FiniteGroupFunctions K Γ) (T := K)).injective h)
  have h2 := congrArg (fun f : FiniteGroupFunctions K Γ →ₐ[K] K => f (delta σ)) h1
  simp only [evalAt_delta, if_true] at h2
  by_contra hne
  rw [if_neg (fun h' => hne h'.symm)] at h2
  exact one_ne_zero h2

/-- The constant group scheme of a finite group is finite over the field. -/
theorem isFinite_constantGroup : IsFinite (constantGroup K Γ).X.hom := by
  have h : Module.Finite K (FiniteGroupFunctions K Γ) :=
    inferInstanceAs (Module.Finite K (Γ → K))
  change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K (FiniteGroupFunctions K Γ))))
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.2 h

/-- The constant group scheme of a finite group is flat over the field. -/
theorem flat_constantGroup : Flat (constantGroup K Γ).X.hom := by
  change Flat (Spec.map (CommRingCat.ofHom (algebraMap K (FiniteGroupFunctions K Γ))))
  infer_instance

/-- The constant group scheme of a finite group is locally of finite presentation over the
field. -/
theorem locallyOfFinitePresentation_constantGroup :
    LocallyOfFinitePresentation (constantGroup K Γ).X.hom := by
  have h : Module.Finite K (FiniteGroupFunctions K Γ) :=
    inferInstanceAs (Module.Finite K (Γ → K))
  change LocallyOfFinitePresentation
    (Spec.map (CommRingCat.ofHom (algebraMap K (FiniteGroupFunctions K Γ))))
  rw [LocallyOfFinitePresentation.SpecMap_iff]
  exact RingHom.FinitePresentation.of_finiteType.1 (RingHom.finite_algebraMap.2 h).finiteType

/-- If two elements of `Γ` do not commute, the constant group scheme has two points with values
in `K` that do not commute. -/
theorem constantPoint_mul_ne {σ τ : Γ} (h : σ * τ ≠ τ * σ) :
    (constantPoint σ * constantPoint τ : _ ⟶ (constantGroup K Γ).X) ≠
      constantPoint τ * constantPoint σ := by
  rw [constantPoint_mul, constantPoint_mul]
  exact fun h' => h (constantPoint_injective h')

end AlgebraicGeometry.GroupScheme
