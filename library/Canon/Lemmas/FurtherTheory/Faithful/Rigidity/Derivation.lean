/-
Derivations of the holomorphic functions near a point.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Coordinates
import Canon.Lemmas.Disproofs.HitchinConnection.Slice

/-!
# Derivations of the holomorphic functions near a point

A linear form on the functions that are holomorphic near a point `m` and vanish at `m` is the
derivative along a tangent vector when it kills the products of two such functions.

## Main results

* `FurtherTheory.Faithful.vanishingFunctions`: the smooth functions on the manifold that are
  holomorphic near `m` and vanish at `m`;
* `FurtherTheory.Faithful.exists_forall_eq_dComplex_apply`: the tangent vector.
-/

open Filter Function Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The smooth complex functions that are holomorphic near `m` and vanish at `m`. -/
def vanishingFunctions (J : M → E → E) (m : M) : Submodule ℂ (M → ℂ) where
  carrier := {f | ContMDiff I 𝓘(ℝ, ℂ) ∞ f ∧ (∀ᶠ x in 𝓝 m, IsHolomorphicFunctionAt I J f x) ∧
    f m = 0}
  zero_mem' := ⟨contMDiff_const, .of_forall fun _ => .const 0, rfl⟩
  add_mem' {f f'} hf hf' := ⟨hf.1.add hf'.1, (hf.2.1.and hf'.2.1).mono fun _ h => h.1.add h.2, by
    rw [Pi.add_apply, hf.2.2, hf'.2.2, add_zero]⟩
  smul_mem' c f hf := ⟨(ContinuousLinearMap.mul ℝ ℂ c).contMDiff.comp hf.1,
    hf.2.1.mono fun _ h => h.const_mul c, by rw [Pi.smul_apply, hf.2.2, smul_zero]⟩

variable {I} {J : M → E → E} {m : M}

theorem mul_mem_vanishingFunctions {f f' : M → ℂ} (hf : f ∈ vanishingFunctions I J m)
    (hf' : f' ∈ vanishingFunctions I J m) : f * f' ∈ vanishingFunctions I J m :=
  ⟨contDiff_mul.contMDiff.comp (hf.1.prodMk_space hf'.1),
    (hf.2.1.and hf'.2.1).mono fun _ h => h.1.mul h.2, by rw [Pi.mul_apply, hf.2.2, zero_mul]⟩

/-- The differential at `m` of the functions that are holomorphic near `m` and vanish at `m`. -/
def vanishingDifferential (J : M → E → E) (m : M) :
    vanishingFunctions I J m →ₗ[ℂ] holomorphicDifferentials I J m where
  toFun f := ⟨(dComplex I f.1 m : E →ₗ[ℝ] ℂ), f.1, f.2.2.1, fun _ => rfl⟩
  map_add' f f' := Subtype.ext (LinearMap.ext fun v =>
    congrArg (fun L : E →L[ℝ] ℂ => L v) (dComplex_add (f.2.1 m) (f'.2.1 m)))
  map_smul' c f := Subtype.ext (LinearMap.ext fun v =>
    (dComplex_mul (contMDiffAt_const (c := c)) (f.2.1 m) v).trans (by simp))

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

/-- A function that is holomorphic near `m` and vanishes at `m` agrees near `m` with one that is
smooth on the whole manifold. -/
theorem exists_mem_vanishingFunctions {f : M → ℂ}
    (hf : ∀ᶠ x in 𝓝 m, IsHolomorphicFunctionAt I J f x) (h0 : f m = 0) :
    ∃ f' ∈ vanishingFunctions I J m, f' =ᶠ[𝓝 m] f := by
  obtain ⟨f', hf', h⟩ := Disproofs.exists_contMDiff_eventuallyEq_of_eventually
    (hf.mono fun x hx => hx.1)
  refine ⟨f', ⟨hf', ?_, h.self_of_nhds.trans h0⟩, h⟩
  filter_upwards [hf, h.eventuallyEq_nhds] with x hx hx' using hx.congr_of_eventuallyEq hx'

/-- A linear form that kills the products of two functions, and the functions that vanish near
`m`, kills the functions with vanishing differential. -/
theorem apply_eq_zero_of_dComplex_eq_zero [I.Boundaryless] (hJ : HasHolomorphicFunctionsAt I J m)
    {ℓ : vanishingFunctions I J m →ₗ[ℂ] ℂ}
    (hloc : ∀ f : vanishingFunctions I J m, f.1 =ᶠ[𝓝 m] 0 → ℓ f = 0)
    (hmul : ∀ f f' : vanishingFunctions I J m,
      ℓ ⟨f.1 * f'.1, mul_mem_vanishingFunctions f.2 f'.2⟩ = 0)
    (f : vanishingFunctions I J m) (hf : dComplex I f.1 m = 0) : ℓ f = 0 := by
  obtain ⟨N, g, h, hg, hh, hg0, hh0, hev⟩ := exists_eq_sum_mul hJ f.2.2.1 f.2.2.2 hf
  choose g' hg' hgg using fun a => exists_mem_vanishingFunctions (hg a) (hg0 a)
  choose h' hh' hhh using fun a => exists_mem_vanishingFunctions (hh a) (hh0 a)
  have h1 : ℓ (f - ∑ a, ⟨g' a * h' a, mul_mem_vanishingFunctions (hg' a) (hh' a)⟩) = 0 := by
    refine hloc _ ?_
    filter_upwards [hev, eventually_all.2 hgg, eventually_all.2 hhh] with x hx hgx hhx
    simp [hx, hgx, hhx]
  rw [map_sub, map_sum, sub_eq_zero] at h1
  rw [h1]
  exact Finset.sum_eq_zero fun a _ => hmul ⟨g' a, hg' a⟩ ⟨h' a, hh' a⟩

/-- **Derivations are tangent vectors.** -/
theorem exists_forall_eq_dComplex_apply [I.Boundaryless] (hJ : HasHolomorphicFunctionsAt I J m)
    (ℓ : vanishingFunctions I J m →ₗ[ℂ] ℂ)
    (hloc : ∀ f : vanishingFunctions I J m, f.1 =ᶠ[𝓝 m] 0 → ℓ f = 0)
    (hmul : ∀ f f' : vanishingFunctions I J m,
      ℓ ⟨f.1 * f'.1, mul_mem_vanishingFunctions f.2 f'.2⟩ = 0) :
    ∃ X : E, ∀ f, ℓ f = dComplex I f.1 m X := by
  set b := finBasis ℂ (holomorphicDifferentials I J m)
  have hsurj : ∀ η : holomorphicDifferentials I J m, ∃ f, vanishingDifferential J m f = η := by
    rintro ⟨η, f, hf, hη⟩
    obtain ⟨f', hf', h⟩ := exists_mem_vanishingFunctions (f := fun x => f x - f m)
      (hf.mono fun x hx => hx.sub (.const _)) (sub_self _)
    refine ⟨⟨f', hf'⟩, Subtype.ext (LinearMap.ext fun v => (?_ : dComplex I f' m v = η v))⟩
    rw [dComplex_congr h, ← hη]
    simp only [sub_eq_add_neg]
    rw [dComplex_add hf.self_of_nhds.1 contMDiffAt_const, dComplex_const, add_zero]
  choose f hf using fun a => hsurj (b a)
  obtain ⟨X, hX⟩ := (bijective_basis_holomorphicDifferentials hJ b).2 fun a => ℓ (f a)
  refine ⟨X, fun f' => ?_⟩
  have h1 : ℓ (f' - ∑ a, b.repr (vanishingDifferential J m f') a • f a) = 0 := by
    refine apply_eq_zero_of_dComplex_eq_zero hJ hloc hmul _ (ContinuousLinearMap.ext fun v => ?_)
    have h2 : vanishingDifferential J m
        (f' - ∑ a, b.repr (vanishingDifferential J m f') a • f a) = 0 := by
      rw [map_sub, map_sum, sub_eq_zero]
      simp only [map_smul, hf, b.sum_repr]
    exact congrArg (fun η : holomorphicDifferentials I J m => η.1 v) h2
  rw [map_sub, map_sum, sub_eq_zero] at h1
  rw [h1]
  have h3 := congrArg (fun η : holomorphicDifferentials I J m => η.1 X)
    (b.sum_repr (vanishingDifferential J m f'))
  refine Eq.trans ?_ h3
  simp only [map_smul, ← congrFun hX, Submodule.coe_sum, Submodule.coe_smul, LinearMap.sum_apply,
    LinearMap.smul_apply]

end FurtherTheory.Faithful

end
