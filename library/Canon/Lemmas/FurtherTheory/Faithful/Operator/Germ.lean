import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.RingTheory.Derivation.Basic

/-!
# Germs of smooth complex functions

The germs at a point of a real normed space of smooth functions with complex values form a
commutative algebra on which the vectors of the space act by commuting derivations.  Identities
between differential operators are then identities in an algebra with derivations.

## Main definitions

* `FurtherTheory.Faithful.smoothGerm`: the algebra of germs.
* `FurtherTheory.Faithful.smoothGerm.deriv`: the derivation along a vector.
* `FurtherTheory.Faithful.smoothGerm.value`: the value of a germ at the point.
* `FurtherTheory.Faithful.smoothGerm.comp`: the composition with a smooth map.
-/

open Filter
open scoped Topology ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The germs at `x` of smooth functions with complex values. -/
def smoothGerm (x : V) : Subring (Germ (𝓝 x) ℂ) where
  carrier := {γ | ∃ f : V → ℂ, ContDiffAt ℝ ∞ f x ∧ (f : Germ (𝓝 x) ℂ) = γ}
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨f', hf', rfl⟩
    exact ⟨f * f', hf.mul hf', rfl⟩
  one_mem' := ⟨1, contDiffAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨f', hf', rfl⟩
    exact ⟨f + f', hf.add hf', rfl⟩
  zero_mem' := ⟨0, contDiffAt_const, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩

namespace smoothGerm

variable {x : V}

/-- The germ of a smooth function. -/
def mk (f : V → ℂ) (hf : ContDiffAt ℝ ∞ f x) : smoothGerm x :=
  ⟨f, f, hf, rfl⟩

/-- Every germ is that of a smooth function. -/
theorem exists_eq_mk (γ : smoothGerm x) : ∃ f hf, γ = mk f hf := by
  obtain ⟨_, f, hf, rfl⟩ := γ
  exact ⟨f, hf, rfl⟩

/-- Two germs are equal when the functions agree near the point. -/
theorem mk_eq_mk {f f' : V → ℂ} {hf : ContDiffAt ℝ ∞ f x} {hf' : ContDiffAt ℝ ∞ f' x} :
    mk f hf = mk f' hf' ↔ f =ᶠ[𝓝 x] f' :=
  Subtype.ext_iff.trans Germ.coe_eq

/-- The germs are an algebra over the complex numbers: these are the germs of the constants. -/
instance : Algebra ℂ (smoothGerm x) := RingHom.toAlgebra
  { toFun c := mk (fun _ => c) contDiffAt_const
    map_one' := rfl
    map_mul' _ _ := rfl
    map_zero' := rfl
    map_add' _ _ := rfl }

/-- The germ of a constant. -/
theorem algebraMap_eq (c : ℂ) :
    algebraMap ℂ (smoothGerm x) c = mk (fun _ => c) contDiffAt_const := rfl

/-- The value of a germ at the point. -/
def value (x : V) : smoothGerm x →ₐ[ℂ] ℂ where
  toFun γ := γ.1.liftOn (fun f => f x) fun _ _ h => h.self_of_nhds
  map_one' := rfl
  map_mul' := by rintro ⟨_, f, -, rfl⟩ ⟨_, f', -, rfl⟩; rfl
  map_zero' := rfl
  map_add' := by rintro ⟨_, f, -, rfl⟩ ⟨_, f', -, rfl⟩; rfl
  commutes' _ := rfl

/-- The value of the germ of a function. -/
@[simp]
theorem value_mk {f : V → ℂ} (hf : ContDiffAt ℝ ∞ f x) : value x (mk f hf) = f x := rfl

/-- A germ is invertible when its value is not zero. -/
theorem isUnit_of_value_ne_zero {γ : smoothGerm x} (h : value x γ ≠ 0) : IsUnit γ := by
  obtain ⟨f, hf, rfl⟩ := exists_eq_mk γ
  refine IsUnit.of_mul_eq_one (mk (fun y => (f y)⁻¹) (hf.inv h)) (Subtype.ext (Germ.coe_eq.2 ?_))
  filter_upwards [hf.continuousAt.eventually_ne h] with y hy using mul_inv_cancel₀ hy

/-- The composition of germs with a smooth map. -/
def comp {φ : W → V} {y : W} (hφ : ContDiffAt ℝ ∞ φ y) : smoothGerm (φ y) →ₐ[ℂ] smoothGerm y where
  toFun γ := ⟨γ.1.compTendsto φ hφ.continuousAt, by
    obtain ⟨_, f, hf, rfl⟩ := γ
    exact ⟨f ∘ φ, hf.comp y hφ, rfl⟩⟩
  map_one' := rfl
  map_mul' := by rintro ⟨_, f, -, rfl⟩ ⟨_, f', -, rfl⟩; rfl
  map_zero' := rfl
  map_add' := by rintro ⟨_, f, -, rfl⟩ ⟨_, f', -, rfl⟩; rfl
  commutes' _ := rfl

/-- The composition of the germ of a function with a smooth map. -/
theorem comp_mk {φ : W → V} {y : W} (hφ : ContDiffAt ℝ ∞ φ y) {f : V → ℂ}
    (hf : ContDiffAt ℝ ∞ f (φ y)) : comp hφ (mk f hf) = mk (f ∘ φ) (hf.comp y hφ) := rfl

/-- The derivative of a smooth function along a vector is smooth. -/
theorem contDiffAt_fderiv_apply {f : V → ℂ} (hf : ContDiffAt ℝ ∞ f x) (v : V) :
    ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y v) x :=
  (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const

/-- Near the point a smooth function is differentiable. -/
theorem eventually_differentiableAt {f : V → ℂ} (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((hf.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ h => h.differentiableAt (by simp)

/-- The derivation of the algebra of germs along a vector. -/
def deriv (v : V) : Derivation ℂ (smoothGerm x) (smoothGerm x) :=
  Derivation.mk'
    { toFun := fun γ => ⟨γ.1.map' (fun f y => fderiv ℝ f y v)
        (fun _ _ h => h.fderiv.mono fun y hy => congrArg (fun L : V →L[ℝ] ℂ => L v) hy), by
          obtain ⟨_, f, hf, rfl⟩ := γ
          exact ⟨_, contDiffAt_fderiv_apply hf v, rfl⟩⟩
      map_add' := by
        rintro ⟨_, f, hf, rfl⟩ ⟨_, f', hf', rfl⟩
        refine Subtype.ext (Germ.coe_eq.2 ?_)
        filter_upwards [eventually_differentiableAt hf, eventually_differentiableAt hf'] with y h h'
        exact congrArg (fun L : V →L[ℝ] ℂ => L v) (fderiv_add h h')
      map_smul' := by
        rintro c ⟨_, f, hf, rfl⟩
        refine Subtype.ext (Germ.coe_eq.2 ?_)
        filter_upwards [eventually_differentiableAt hf] with y h
        exact congrArg (fun L : V →L[ℝ] ℂ => L v) (fderiv_const_mul h c) } (by
    rintro ⟨_, f, hf, rfl⟩ ⟨_, f', hf', rfl⟩
    refine Subtype.ext (Germ.coe_eq.2 ?_)
    filter_upwards [eventually_differentiableAt hf, eventually_differentiableAt hf'] with y h h'
    exact congrArg (fun L : V →L[ℝ] ℂ => L v) (fderiv_mul h h'))

/-- The derivative of the germ of a function. -/
theorem deriv_mk {f : V → ℂ} (hf : ContDiffAt ℝ ∞ f x) (v : V) :
    deriv v (mk f hf) = mk (fun y => fderiv ℝ f y v) (contDiffAt_fderiv_apply hf v) := rfl

/-- The derivations along two vectors commute. -/
theorem deriv_comm (v w : V) (γ : smoothGerm x) : deriv v (deriv w γ) = deriv w (deriv v γ) := by
  obtain ⟨f, hf, rfl⟩ := exists_eq_mk γ
  refine Subtype.ext (Germ.coe_eq.2 ?_)
  have h2 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y :=
    (hf.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).eventually (by simp)
  filter_upwards [h2] with y hy
  have hd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hy.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have h : ∀ v w : V, fderiv ℝ (fun y => fderiv ℝ f y v) y w = fderiv ℝ (fderiv ℝ f) y w v :=
    fun v w => by
      rw [fderiv_clm_apply hd (differentiableAt_const v)]
      simp
  rw [h, h]
  exact (hy.isSymmSndFDerivAt (by simp)).eq v w

/-- The germ `γ` is that of the function `f`. -/
def IsGermOf (γ : smoothGerm x) (f : V → ℂ) : Prop :=
  γ.1 = f

/-- The germ of a smooth function is its germ. -/
theorem isGermOf_mk {f : V → ℂ} (hf : ContDiffAt ℝ ∞ f x) : IsGermOf (mk f hf) f := rfl

namespace IsGermOf

variable {γ γ' : smoothGerm x} {f f' : V → ℂ}

/-- Germs of functions that agree near the point are equal. -/
theorem ext (h : IsGermOf γ f) (h' : IsGermOf γ' f') (e : f =ᶠ[𝓝 x] f') : γ = γ' :=
  Subtype.ext (h.trans ((Germ.coe_eq.2 e).trans h'.symm))

/-- Functions with the same germ agree near the point. -/
theorem eventuallyEq (h : IsGermOf γ f) (h' : IsGermOf γ f') : f =ᶠ[𝓝 x] f' :=
  Germ.coe_eq.1 (h.symm.trans h')

/-- A function that agrees near the point with one of the germ has the germ. -/
theorem congr (h : IsGermOf γ f) (e : f =ᶠ[𝓝 x] f') : IsGermOf γ f' :=
  h.trans (Germ.coe_eq.2 e)

/-- A function with a germ is smooth at the point. -/
theorem contDiffAt (h : IsGermOf γ f) : ContDiffAt ℝ ∞ f x := by
  obtain ⟨f', hf', rfl⟩ := exists_eq_mk γ
  exact hf'.congr_of_eventuallyEq (h.eventuallyEq (isGermOf_mk hf'))

/-- A germ is the germ of each of its functions. -/
theorem eq_mk (h : IsGermOf γ f) : γ = mk f h.contDiffAt := Subtype.ext h

/-- The value of the germ of a function. -/
theorem value_eq (h : IsGermOf γ f) : value x γ = f x := by
  rw [h.eq_mk, value_mk]

/-- The germ of a sum. -/
theorem add (h : IsGermOf γ f) (h' : IsGermOf γ' f') : IsGermOf (γ + γ') fun y => f y + f' y := by
  rw [h.eq_mk, h'.eq_mk]; rfl

/-- The germ of the opposite function. -/
theorem neg (h : IsGermOf γ f) : IsGermOf (-γ) fun y => -f y := by
  rw [h.eq_mk]; rfl

/-- The germ of a difference. -/
theorem sub (h : IsGermOf γ f) (h' : IsGermOf γ' f') : IsGermOf (γ - γ') fun y => f y - f' y := by
  rw [h.eq_mk, h'.eq_mk]; rfl

/-- The germ of a product. -/
theorem mul (h : IsGermOf γ f) (h' : IsGermOf γ' f') : IsGermOf (γ * γ') fun y => f y * f' y := by
  rw [h.eq_mk, h'.eq_mk]; rfl

/-- The germ of a multiple. -/
theorem smul (h : IsGermOf γ f) (c : ℂ) : IsGermOf (c • γ) fun y => c * f y := by
  rw [h.eq_mk]; rfl

/-- The germ of a finite sum. -/
theorem sum {ι : Type*} {I : Finset ι} {γ : ι → smoothGerm x} {f : ι → V → ℂ}
    (h : ∀ i ∈ I, IsGermOf (γ i) (f i)) : IsGermOf (∑ i ∈ I, γ i) fun y => ∑ i ∈ I, f i y := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i I)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The derivative of the germ of a function. -/
theorem deriv (h : IsGermOf γ f) (v : V) : IsGermOf (deriv v γ) fun y => fderiv ℝ f y v := by
  rw [h.eq_mk, deriv_mk]; rfl

end IsGermOf

end smoothGerm

end FurtherTheory.Faithful
