import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# The homological core of the first Reidemeister move for cube complexes

This file contains linear algebra only.  It isolates the part of the invariance proof for the
first Reidemeister move of a cube-of-resolutions complex (Khovanov's complex, after Lee's
exposition of the type I move) that does not depend on how link diagrams are modelled.

## Setting

* `C` is a module with an endomorphism `d` (the complex of the diagram without the kink) and
  `C'` is a module with an endomorphism `d'` such that `d' ∘ d' = 0` (the complex of the diagram
  with the kink);
* `κ₁`, `κₓ`, `κₛ : C → C'` embed `C` as three complementary parts of `C'`, with projections
  `π₁`, `πₓ`, `πₛ : C' → C`: the kink resolved so that a small circle splits off, the small
  circle carrying the unit (`κ₁`) or the other generator (`κₓ`), and the kink resolved the other
  way (`κₛ`);
* `σ` is an automorphism of `C` with inverse `τ` (a sign), `ξ` is an endomorphism of `C`
  (multiplication by the generator on the circle that carries the kink), `dₛ` is an endomorphism
  of `C` (the differential seen on the third part), and

  `d' (κ₁ y) = κ₁ (d y) + κₛ (σ y)`, `d' (κₓ z) = κₓ (d z) + κₛ (σ (ξ z))`,
  `d' (κₛ w) = κₛ (dₛ w)`.

## Main results

With `X₁ = {κₓ z - κ₁ (ξ z)}` and `X₂ = {κ₁ y + κₛ w}`:

* `ReidemeisterI.mem_X₁_iff_πₛ`: `X₁` is the set of elements of the first two parts whose
  differential has no component in the third part;
* `ReidemeisterI.d'_mem_X₁`, `ReidemeisterI.d'_mem_X₂`: both are stable under `d'`;
* `ReidemeisterI.isCompl_X₁_X₂`: `C'` is their direct sum; `ReidemeisterI.proj₁` is the projection
  onto `X₁`, a chain map, and `ReidemeisterI.htpy` is a homotopy from it to the identity
  (`ReidemeisterI.d'_htpy_add_htpy_d'`);
* `ReidemeisterI.d'_htpy_of_mem_X₂`: every cycle of `X₂` is the differential of an element of
  `X₂`, its image under the homotopy;
* `ReidemeisterI.πₓ_d'`, `ReidemeisterI.eq_zero_of_mem_X₁_of_πₓ`, `ReidemeisterI.πₓ_κₓ_sub`: the
  coefficient `πₓ` of the second part is a chain map `C' → C` which restricts to a bijection
  `X₁ → C`;
* `ReidemeisterI.exists_cycle_sub_boundary`: every cycle of `C'` differs from a cycle of `X₁` by
  a boundary.
-/

namespace ReidemeisterI

variable {R C C' : Type*} [Ring R] [AddCommGroup C] [Module R C] [AddCommGroup C'] [Module R C']

/-- `X₁`: the elements `κₓ z - κ₁ (ξ z)`. -/
def X₁ (κ₁ κₓ : C →ₗ[R] C') (ξ : C →ₗ[R] C) : Submodule R C' :=
  LinearMap.range (κₓ - κ₁ ∘ₗ ξ)

/-- `X₂`: the elements `κ₁ y + κₛ w`. -/
def X₂ (κ₁ κₛ : C →ₗ[R] C') : Submodule R C' :=
  LinearMap.range κ₁ ⊔ LinearMap.range κₛ

/-- The projection of `C'` onto `X₁` along `X₂`. -/
def proj₁ (κ₁ κₓ : C →ₗ[R] C') (πₓ : C' →ₗ[R] C) (ξ : C →ₗ[R] C) : C' →ₗ[R] C' :=
  (κₓ - κ₁ ∘ₗ ξ) ∘ₗ πₓ

/-- The homotopy between the identity of `C'` and the projection onto `X₁`. -/
def htpy (κ₁ : C →ₗ[R] C') (πₛ : C' →ₗ[R] C) (τ : C →ₗ[R] C) : C' →ₗ[R] C' :=
  κ₁ ∘ₗ τ ∘ₗ πₛ

theorem mem_X₁ {κ₁ κₓ : C →ₗ[R] C'} {ξ : C →ₗ[R] C} {x : C'} :
    x ∈ X₁ κ₁ κₓ ξ ↔ ∃ z, x = κₓ z - κ₁ (ξ z) := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, rfl⟩

theorem mem_X₂ {κ₁ κₛ : C →ₗ[R] C'} {x : C'} :
    x ∈ X₂ κ₁ κₛ ↔ ∃ y w, x = κ₁ y + κₛ w := by
  constructor
  · intro hx
    obtain ⟨_, ⟨y, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
    exact ⟨y, w, rfl⟩
  · rintro ⟨y, w, rfl⟩
    exact Submodule.add_mem_sup ⟨y, rfl⟩ ⟨w, rfl⟩

theorem proj₁_apply (κ₁ κₓ : C →ₗ[R] C') (πₓ : C' →ₗ[R] C) (ξ : C →ₗ[R] C) (x : C') :
    proj₁ κ₁ κₓ πₓ ξ x = κₓ (πₓ x) - κ₁ (ξ (πₓ x)) := rfl

theorem htpy_apply (κ₁ : C →ₗ[R] C') (πₛ : C' →ₗ[R] C) (τ : C →ₗ[R] C) (x : C') :
    htpy κ₁ πₛ τ x = κ₁ (τ (πₛ x)) := rfl

section

variable (d dₛ : C →ₗ[R] C) (d' : C' →ₗ[R] C') (κ₁ κₓ κₛ : C →ₗ[R] C')
  (π₁ πₓ πₛ : C' →ₗ[R] C) (σ τ ξ : C →ₗ[R] C)

/-- The hypotheses on the three parts: `κ₁`, `κₓ`, `κₛ` embed `C` as three complementary parts of
`C'`, and `π₁`, `πₓ`, `πₛ` are the corresponding coefficients. -/
structure IsParts : Prop where
  /-- the first coefficient of `κ₁ y` is `y` -/
  π₁_κ₁ : ∀ y, π₁ (κ₁ y) = y
  /-- the first coefficient of `κₓ y` is `0` -/
  π₁_κₓ : ∀ y, π₁ (κₓ y) = 0
  /-- the first coefficient of `κₛ y` is `0` -/
  π₁_κₛ : ∀ y, π₁ (κₛ y) = 0
  /-- the second coefficient of `κ₁ y` is `0` -/
  πₓ_κ₁ : ∀ y, πₓ (κ₁ y) = 0
  /-- the second coefficient of `κₓ y` is `y` -/
  πₓ_κₓ : ∀ y, πₓ (κₓ y) = y
  /-- the second coefficient of `κₛ y` is `0` -/
  πₓ_κₛ : ∀ y, πₓ (κₛ y) = 0
  /-- the third coefficient of `κ₁ y` is `0` -/
  πₛ_κ₁ : ∀ y, πₛ (κ₁ y) = 0
  /-- the third coefficient of `κₓ y` is `0` -/
  πₛ_κₓ : ∀ y, πₛ (κₓ y) = 0
  /-- the third coefficient of `κₛ y` is `y` -/
  πₛ_κₛ : ∀ y, πₛ (κₛ y) = y
  /-- every element is the sum of its three parts -/
  sum : ∀ x, κ₁ (π₁ x) + κₓ (πₓ x) + κₛ (πₛ x) = x

/-- The hypotheses on the differential of the diagram with the kink. -/
structure IsKinkDifferential : Prop where
  /-- `d' ∘ d' = 0` -/
  sq : ∀ x, d' (d' x) = 0
  /-- on the part where the small circle carries the unit, `d'` is `d` plus the merging of the
  small circle, which is the identity up to the sign `σ` -/
  d'_κ₁ : ∀ y, d' (κ₁ y) = κ₁ (d y) + κₛ (σ y)
  /-- on the part where the small circle carries the other generator, `d'` is `d` plus the
  merging of the small circle, which is `ξ` up to the sign `σ` -/
  d'_κₓ : ∀ z, d' (κₓ z) = κₓ (d z) + κₛ (σ (ξ z))
  /-- on the third part, `d'` is `dₛ` -/
  d'_κₛ : ∀ w, d' (κₛ w) = κₛ (dₛ w)
  /-- `τ` is a left inverse of `σ` -/
  τ_σ : ∀ y, τ (σ y) = y
  /-- `τ` is a right inverse of `σ` -/
  σ_τ : ∀ y, σ (τ y) = y

end

section

variable {d dₛ : C →ₗ[R] C} {d' : C' →ₗ[R] C'} {κ₁ κₓ κₛ : C →ₗ[R] C'}
  {π₁ πₓ πₛ : C' →ₗ[R] C} {σ τ ξ : C →ₗ[R] C}

/-- `σ` anticommutes with the differentials: `σ ∘ d = - dₛ ∘ σ`. -/
theorem σ_d (hp : IsParts κ₁ κₓ κₛ π₁ πₓ πₛ) (hd : IsKinkDifferential d dₛ d' κ₁ κₓ κₛ σ τ ξ)
    (y : C) : σ (d y) = -dₛ (σ y) := by
  have h := hd.sq (κ₁ y)
  rw [hd.d'_κ₁, map_add, hd.d'_κ₁, hd.d'_κₛ] at h
  have h2 := congrArg πₛ h
  rw [map_add, map_add, hp.πₛ_κ₁, hp.πₛ_κₛ, hp.πₛ_κₛ, map_zero, zero_add] at h2
  exact eq_neg_of_add_eq_zero_left h2

/-- `d ∘ τ = - τ ∘ dₛ`. -/
theorem d_τ (hp : IsParts κ₁ κₓ κₛ π₁ πₓ πₛ) (hd : IsKinkDifferential d dₛ d' κ₁ κₓ κₛ σ τ ξ)
    (w : C) : d (τ w) = -τ (dₛ w) := by
  have h := σ_d hp hd (τ w)
  rw [hd.σ_τ] at h
  have h2 := congrArg τ h
  rwa [hd.τ_σ, map_neg] at h2

/-- `ξ` commutes with `d`. -/
theorem ξ_d (hp : IsParts κ₁ κₓ κₛ π₁ πₓ πₛ) (hd : IsKinkDifferential d dₛ d' κ₁ κₓ κₛ σ τ ξ)
    (z : C) : ξ (d z) = d (ξ z) := by
  have h := hd.sq (κₓ z)
  rw [hd.d'_κₓ, map_add, hd.d'_κₓ, hd.d'_κₛ] at h
  have h2 := congrArg πₛ h
  rw [map_add, map_add, hp.πₛ_κₓ, hp.πₛ_κₛ, hp.πₛ_κₛ, map_zero, zero_add] at h2
  have h3 : σ (ξ (d z)) = σ (d (ξ z)) := by
    rw [σ_d hp hd (ξ z)]
    exact eq_neg_of_add_eq_zero_left h2
  have h4 := congrArg τ h3
  rwa [hd.τ_σ, hd.τ_σ] at h4

/-- The differential of an arbitrary element, in terms of its three coefficients. -/
theorem d'_eq (hp : IsParts κ₁ κₓ κₛ π₁ πₓ πₛ) (hd : IsKinkDifferential d dₛ d' κ₁ κₓ κₛ σ τ ξ)
    (x : C') :
    d' x = κ₁ (d (π₁ x)) + κₓ (d (πₓ x)) + κₛ (σ (π₁ x) + σ (ξ (πₓ x)) + dₛ (πₛ x)) := by
  conv_lhs => rw [← hp.sum x]
  rw [map_add, map_add, hd.d'_κ₁, hd.d'_κₓ, hd.d'_κₛ, map_add, map_add]
  abel

/-- The second coefficient is a chain map: `πₓ ∘ d' = d ∘ πₓ`. -/
theorem πₓ_d' (hp : IsParts κ₁ κₓ κₛ π₁ πₓ πₛ) (hd : IsKinkDifferential d dₛ d' κ₁ κₓ κₛ σ τ ξ)
    (x : C') : πₓ (d' x) = d (πₓ x) := by
  rw [d'_eq hp hd x, map_add, map_add, hp.πₓ_κ₁, hp.πₓ_κₓ, hp.πₓ_κₛ, add_zero, zero_add]

/-- The third coefficient of a differential. -/
theorem πₛ_d' (hp : IsParts κ₁ κₓ κₛ π₁ πₓ πₛ) (hd : IsKinkDifferential d dₛ d' κ₁ κₓ κₛ σ τ ξ)
    (x : C') : πₛ (d' x) = σ (π₁ x) + σ (ξ (πₓ x)) + dₛ (πₛ x) := by
  rw [d'_eq hp hd x, map_add, map_add, hp.πₛ_κ₁, hp.πₛ_κₓ, hp.πₛ_κₛ, zero_add, zero_add]

/-- `X₁` is the set of elements of the first two parts whose differential has no component in
the third part (the kernel of the component of `d'` from the first two parts to the third),
in terms of the third coefficient. -/
theorem mem_X₁_iff_πₛ (hp : IsParts κ₁ κₓ κₛ π₁ πₓ πₛ)
    (hd : IsKinkDifferential d dₛ d' κ₁ κₓ κₛ σ τ ξ) (x : C') :
    x ∈ X₁ κ₁ κₓ ξ ↔ πₛ x = 0 ∧ πₛ (d' x) = 0 := by
  rw [mem_X₁]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨by rw [map_sub, hp.πₛ_κₓ, hp.πₛ_κ₁, sub_zero], ?_⟩
    rw [πₛ_d' hp hd]
    simp only [map_sub, hp.π₁_κₓ, hp.π₁_κ₁, hp.πₓ_κₓ, hp.πₓ_κ₁, hp.πₛ_κₓ, hp.πₛ_κ₁, map_zero,
      sub_zero, zero_sub, map_neg, neg_add_cancel, add_zero]
  · rintro ⟨h1, h2⟩
    rw [πₛ_d' hp hd, h1, map_zero, add_zero, ← map_add] at h2
    have h3 := congrArg τ h2
    rw [hd.τ_σ, map_zero] at h3
    refine ⟨πₓ x, ?_⟩
    have h4 := hp.sum x
    rw [h1, map_zero, add_zero, eq_neg_of_add_eq_zero_left h3, map_neg] at h4
    rw [sub_eq_add_neg, add_comm]
    exact h4.symm

/-- An element is in `X₂` iff its second coefficient vanishes. -/
theorem mem_X₂_iff_πₓ (hp : IsParts κ₁ κₓ κₛ π₁ πₓ πₛ) (x : C') :
    x ∈ X₂ κ₁ κₛ ↔ πₓ x = 0 := by
  rw [mem_X₂]
  constructor
  · rintro ⟨y, w, rfl⟩
    rw [map_add, hp.πₓ_κ₁, hp.πₓ_κₛ, add_zero]
  · intro hx
    refine ⟨π₁ x, πₛ x, ?_⟩
    have h := hp.sum x
    rw [hx, map_zero, add_zero] at h
    exact h.symm

/-- The differential of `κₓ z - κ₁ (ξ z)`. -/
theorem d'_κₓ_sub (hp : IsParts κ₁ κₓ κₛ π₁ πₓ πₛ)
    (hd : IsKinkDifferential d dₛ d' κ₁ κₓ κₛ σ τ ξ) (z : C) :
    d' (κₓ z - κ₁ (ξ z)) = κₓ (d z) - κ₁ (ξ (d z)) := by
  rw [map_sub, hd.d'_κₓ, hd.d'_κ₁, ξ_d hp hd]
  abel

/-- `X₁` is stable under the differential. -/
theorem d'_mem_X₁ (hp : IsParts κ₁ κₓ κₛ π₁ πₓ πₛ)
    (hd : IsKinkDifferential d dₛ d' κ₁ κₓ κₛ σ τ ξ) {x : C'} (hx : x ∈ X₁ κ₁ κₓ ξ) :
    d' x ∈ X₁ κ₁ κₓ ξ := by
  obtain ⟨z, rfl⟩ := mem_X₁.1 hx
  exact mem_X₁.2 ⟨d z, d'_κₓ_sub hp hd z⟩

/-- `X₂` is stable under the differential. -/
theorem d'_mem_X₂ (hp : IsParts κ₁ κₓ κₛ π₁ πₓ πₛ)
    (hd : IsKinkDifferential d dₛ d' κ₁ κₓ κₛ σ τ ξ) {x : C'} (hx : x ∈ X₂ κ₁ κₛ) :
    d' x ∈ X₂ κ₁ κₛ := by
  rw [mem_X₂_iff_πₓ hp] at hx ⊢
  rw [πₓ_d' hp hd, hx, map_zero]

/-- The projection onto `X₁` takes values in `X₁`. -/
theorem proj₁_mem (x : C') : proj₁ κ₁ κₓ πₓ ξ x ∈ X₁ κ₁ κₓ ξ :=
  mem_X₁.2 ⟨πₓ x, rfl⟩

/-- The complement of the projection onto `X₁` takes values in `X₂`. -/
theorem sub_proj₁_mem (hp : IsParts κ₁ κₓ κₛ π₁ πₓ πₛ) (x : C') :
    x - proj₁ κ₁ κₓ πₓ ξ x ∈ X₂ κ₁ κₛ := by
  rw [mem_X₂_iff_πₓ hp, map_sub, proj₁_apply, map_sub, hp.πₓ_κₓ, hp.πₓ_κ₁, sub_zero, sub_self]

/-- The projection onto `X₁` fixes `X₁`. -/
theorem proj₁_of_mem_X₁ (hp : IsParts κ₁ κₓ κₛ π₁ πₓ πₛ) {x : C'} (hx : x ∈ X₁ κ₁ κₓ ξ) :
    proj₁ κ₁ κₓ πₓ ξ x = x := by
  obtain ⟨z, rfl⟩ := mem_X₁.1 hx
  rw [proj₁_apply, map_sub, hp.πₓ_κₓ, hp.πₓ_κ₁, sub_zero]

/-- The projection onto `X₁` kills `X₂`. -/
theorem proj₁_of_mem_X₂ (hp : IsParts κ₁ κₓ κₛ π₁ πₓ πₛ) {x : C'} (hx : x ∈ X₂ κ₁ κₛ) :
    proj₁ κ₁ κₓ πₓ ξ x = 0 := by
  rw [mem_X₂_iff_πₓ hp] at hx
  rw [proj₁_apply, hx, map_zero, map_zero, map_zero, sub_zero]

/-- The projection onto `X₁` commutes with the differential. -/
theorem proj₁_d' (hp : IsParts κ₁ κₓ κₛ π₁ πₓ πₛ)
    (hd : IsKinkDifferential d dₛ d' κ₁ κₓ κₛ σ τ ξ) (x : C') :
    proj₁ κ₁ κₓ πₓ ξ (d' x) = d' (proj₁ κ₁ κₓ πₓ ξ x) := by
  rw [proj₁_apply, proj₁_apply, d'_κₓ_sub hp hd, πₓ_d' hp hd]

/-- `C'` is the direct sum of `X₁` and `X₂`. -/
theorem isCompl_X₁_X₂ (hp : IsParts κ₁ κₓ κₛ π₁ πₓ πₛ) :
    IsCompl (X₁ κ₁ κₓ ξ) (X₂ κ₁ κₛ) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x h1 h2
    rw [← proj₁_of_mem_X₁ hp h1, proj₁_of_mem_X₂ hp h2]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have h : x = proj₁ κ₁ κₓ πₓ ξ x + (x - proj₁ κ₁ κₓ πₓ ξ x) := by abel
    rw [h]
    exact Submodule.add_mem_sup (proj₁_mem x) (sub_proj₁_mem hp x)

/-- The homotopy formula: `d' ∘ h + h ∘ d' = 1 - proj₁`. -/
theorem d'_htpy_add_htpy_d' (hp : IsParts κ₁ κₓ κₛ π₁ πₓ πₛ)
    (hd : IsKinkDifferential d dₛ d' κ₁ κₓ κₛ σ τ ξ) (x : C') :
    d' (htpy κ₁ πₛ τ x) + htpy κ₁ πₛ τ (d' x) = x - proj₁ κ₁ κₓ πₓ ξ x := by
  have h1 : d' (htpy κ₁ πₛ τ x) = -κ₁ (τ (dₛ (πₛ x))) + κₛ (πₛ x) := by
    rw [htpy_apply, hd.d'_κ₁, hd.σ_τ, d_τ hp hd, map_neg]
  have h2 : htpy κ₁ πₛ τ (d' x) = κ₁ (π₁ x) + κ₁ (ξ (πₓ x)) + κ₁ (τ (dₛ (πₛ x))) := by
    rw [htpy_apply, πₛ_d' hp hd]
    simp only [map_add, hd.τ_σ]
  calc d' (htpy κ₁ πₛ τ x) + htpy κ₁ πₛ τ (d' x)
      = κ₁ (π₁ x) + κₓ (πₓ x) + κₛ (πₛ x) - (κₓ (πₓ x) - κ₁ (ξ (πₓ x))) := by
        rw [h1, h2]
        abel
    _ = x - proj₁ κ₁ κₓ πₓ ξ x := by rw [hp.sum x, proj₁_apply]

/-- The homotopy takes values in `X₂`. -/
theorem htpy_mem (x : C') : htpy κ₁ πₛ τ x ∈ X₂ κ₁ κₛ :=
  mem_X₂.2 ⟨τ (πₛ x), 0, by rw [htpy_apply, map_zero, add_zero]⟩

/-- `X₂` is acyclic: every element of `X₂` killed by the differential is the differential of an
element of `X₂`, namely of its image under the homotopy. -/
theorem d'_htpy_of_mem_X₂ (hp : IsParts κ₁ κₓ κₛ π₁ πₓ πₛ)
    (hd : IsKinkDifferential d dₛ d' κ₁ κₓ κₛ σ τ ξ) {x : C'} (hx : x ∈ X₂ κ₁ κₛ)
    (hdx : d' x = 0) : d' (htpy κ₁ πₛ τ x) = x := by
  have h := d'_htpy_add_htpy_d' hp hd x
  rwa [hdx, map_zero, add_zero, proj₁_of_mem_X₂ hp hx, sub_zero] at h

/-- Every element of `X₁` is of the form `κ₁ y + κₓ z`. -/
theorem exists_eq_κ₁_add_κₓ {x : C'} (hx : x ∈ X₁ κ₁ κₓ ξ) : ∃ y z, x = κ₁ y + κₓ z := by
  obtain ⟨z, rfl⟩ := mem_X₁.1 hx
  exact ⟨-ξ z, z, by rw [map_neg]; abel⟩

/-- The second coefficient of `κ₁ y + κₓ z` is `z`. -/
theorem πₓ_κ₁_add_κₓ (hp : IsParts κ₁ κₓ κₛ π₁ πₓ πₛ) (y z : C) : πₓ (κ₁ y + κₓ z) = z := by
  rw [map_add, hp.πₓ_κ₁, hp.πₓ_κₓ, zero_add]

/-- The second coefficient of `κₓ z - κ₁ (ξ z)` is `z`: the second coefficient maps `X₁` onto
`C`. -/
theorem πₓ_κₓ_sub (hp : IsParts κ₁ κₓ κₛ π₁ πₓ πₛ) (z : C) : πₓ (κₓ z - κ₁ (ξ z)) = z := by
  rw [map_sub, hp.πₓ_κₓ, hp.πₓ_κ₁, sub_zero]

/-- The second coefficient is injective on `X₁`. -/
theorem eq_zero_of_mem_X₁_of_πₓ (hp : IsParts κ₁ κₓ κₛ π₁ πₓ πₛ) {x : C'}
    (hx : x ∈ X₁ κ₁ κₓ ξ) (h : πₓ x = 0) : x = 0 := by
  rw [← proj₁_of_mem_X₁ hp hx, proj₁_apply, h, map_zero, map_zero, map_zero, sub_zero]

/-- Every cycle of `C'` differs from a cycle of `X₁` by a boundary. -/
theorem exists_cycle_sub_boundary (hp : IsParts κ₁ κₓ κₛ π₁ πₓ πₛ)
    (hd : IsKinkDifferential d dₛ d' κ₁ κₓ κₛ σ τ ξ) {x : C'} (hdx : d' x = 0) :
    proj₁ κ₁ κₓ πₓ ξ x ∈ X₁ κ₁ κₓ ξ ∧ d' (proj₁ κ₁ κₓ πₓ ξ x) = 0 ∧
      d' (htpy κ₁ πₛ τ x) = x - proj₁ κ₁ κₓ πₓ ξ x := by
  refine ⟨proj₁_mem x, by rw [← proj₁_d' hp hd, hdx, map_zero], ?_⟩
  have h := d'_htpy_add_htpy_d' hp hd x
  rwa [hdx, map_zero, add_zero] at h

end

end ReidemeisterI
