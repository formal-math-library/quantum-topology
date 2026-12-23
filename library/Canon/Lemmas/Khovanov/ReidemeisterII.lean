import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# The homological core of the second Reidemeister move for cube complexes

This file contains linear algebra only.  It isolates the part of the invariance proof for the
second Reidemeister move of a cube-of-resolutions complex (Khovanov's complex, after Lee's
exposition of the type II move) that does not depend on how link diagrams are modelled.

## Setting

* `C` is a module with an endomorphism `d` such that `d ∘ d = 0`;
* `p a b`, for Booleans `a`, `b`, are four complementary projections of `C` (the four parts of the
  cube in which the two new crossings are resolved according to `a` and `b`); `d` has no component
  lowering `a` or `b`;
* `t` sends the `(1,1)`-part to the `(1,0)`-part (put the unit on the small circle) and satisfies
  `d (t y) = y - t (d y)` there;
* `u` reads off, from an element of the `(1,0)`-part, the element of the `(0,0)`-part whose
  differential has the same component off the image of `t`.

## Main results

With `α z = - t (p 1 1 (d z))`,
`X₁ = {z + α z | z ∈ P₀₁}`, `X₂ = {z + d y | z, y ∈ P₀₀}`, `X₃ = {z + t y | z, y ∈ P₁₁}`:

* `ReidemeisterII.d_mem_X₁`, `d_mem_X₂`, `d_mem_X₃`: the three are stable under `d`;
* `ReidemeisterII.exists_decomposition`, `ReidemeisterII.decomposition_unique`: every element of
  `C` is uniquely a sum of elements of `X₁`, `X₂`, `X₃`.
-/

namespace ReidemeisterII

variable {R C : Type*} [Ring R] [AddCommGroup C] [Module R C]

/-- The map `α z = - t (p 1 1 (d z))` of the type II move. -/
def alpha (d : C →ₗ[R] C) (p : Bool → Bool → C →ₗ[R] C) (t : C →ₗ[R] C) : C →ₗ[R] C :=
  -(t ∘ₗ p true true ∘ₗ d)

/-- `X₁`: the graph of `α` over the `(0,1)`-part. -/
def X₁ (d : C →ₗ[R] C) (p : Bool → Bool → C →ₗ[R] C) (t : C →ₗ[R] C) : Submodule R C :=
  (LinearMap.range (p false true)).map (LinearMap.id + alpha d p t)

/-- `X₂`: the `(0,0)`-part together with its image under `d`. -/
def X₂ (d : C →ₗ[R] C) (p : Bool → Bool → C →ₗ[R] C) : Submodule R C :=
  LinearMap.range (p false false) ⊔ (LinearMap.range (p false false)).map d

/-- `X₃`: the `(1,1)`-part together with its image under `t`. -/
def X₃ (p : Bool → Bool → C →ₗ[R] C) (t : C →ₗ[R] C) : Submodule R C :=
  LinearMap.range (p true true) ⊔ (LinearMap.range (p true true)).map t

theorem mem_X₁ {d : C →ₗ[R] C} {p : Bool → Bool → C →ₗ[R] C} {t : C →ₗ[R] C} {x : C} :
    x ∈ X₁ d p t ↔ ∃ z, x = p false true z - t (p true true (d (p false true z))) := by
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, by simp [alpha, sub_eq_add_neg]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨p false true z, ⟨z, rfl⟩, by simp [alpha, sub_eq_add_neg]⟩

theorem mem_X₂ {d : C →ₗ[R] C} {p : Bool → Bool → C →ₗ[R] C} {x : C} :
    x ∈ X₂ d p ↔ ∃ z y, x = p false false z + d (p false false y) := by
  constructor
  · intro hx
    obtain ⟨_, ⟨z, rfl⟩, _, ⟨_, ⟨y, rfl⟩, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
    exact ⟨z, y, rfl⟩
  · rintro ⟨z, y, rfl⟩
    exact Submodule.add_mem_sup ⟨z, rfl⟩ ⟨_, ⟨y, rfl⟩, rfl⟩

theorem mem_X₃ {p : Bool → Bool → C →ₗ[R] C} {t : C →ₗ[R] C} {x : C} :
    x ∈ X₃ p t ↔ ∃ z y, x = p true true z + t (p true true y) := by
  constructor
  · intro hx
    obtain ⟨_, ⟨z, rfl⟩, _, ⟨_, ⟨y, rfl⟩, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
    exact ⟨z, y, rfl⟩
  · rintro ⟨z, y, rfl⟩
    exact Submodule.add_mem_sup ⟨z, rfl⟩ ⟨_, ⟨y, rfl⟩, rfl⟩

section

variable (d : C →ₗ[R] C) (p : Bool → Bool → C →ₗ[R] C) (t u : C →ₗ[R] C)

/-- The hypotheses on the four parts: `p a b` are complementary projections. -/
structure IsParts : Prop where
  /-- each `p a b` is idempotent -/
  idem : ∀ a b x, p a b (p a b x) = p a b x
  /-- distinct projections annihilate each other -/
  orth : ∀ a b a' b' x, (a, b) ≠ (a', b') → p a b (p a' b' x) = 0
  /-- the four projections add up to the identity -/
  sum : ∀ x, p false false x + p false true x + p true false x + p true true x = x

/-- The hypotheses on the differential: it squares to zero and never lowers a coordinate. -/
structure IsCubeDifferential : Prop where
  /-- `d ∘ d = 0` -/
  sq : ∀ x, d (d x) = 0
  /-- no component of `d` goes from the `(a, b)`-part to a part with a smaller coordinate -/
  mono : ∀ a b a' b' x, (a' < a ∨ b' < b) → p a' b' (d (p a b x)) = 0

/-- The hypotheses on `t` (tensoring with the unit on the small circle). -/
structure IsUnitMap : Prop where
  /-- `t` sends the `(1,1)`-part into the `(1,0)`-part -/
  mem : ∀ y, p true false (t (p true true y)) = t (p true true y)
  /-- on the `(1,1)`-part, `d t + t d = 1` -/
  d_t : ∀ y, d (t (p true true y)) = p true true y - t (d (p true true y))

/-- The hypotheses on `u` (the coefficient of the generator `x` on the small circle, carried
back to the `(0,0)`-part). -/
structure IsCoefficientMap : Prop where
  /-- `u` takes values in the `(0,0)`-part -/
  mem : ∀ c, p false false (u c) = u c
  /-- `u` only sees the `(1,0)`-component -/
  eq_p : ∀ c, u c = u (p true false c)
  /-- `u` inverts `d` on the `(0,0)`-part -/
  u_d : ∀ y, u (d (p false false y)) = p false false y
  /-- `u` vanishes on the image of `t` -/
  u_t : ∀ y, u (t (p true true y)) = 0
  /-- within the `(1,0)`-part, the kernel of `u` is the image of `t` -/
  ker : ∀ c, u (p true false c) = 0 → ∃ y, p true false c = t (p true true y)

end

section

variable {d : C →ₗ[R] C} {p : Bool → Bool → C →ₗ[R] C} {t u : C →ₗ[R] C}

/-- The differential of an element of the `(1,1)`-part lies in the `(1,1)`-part. -/
theorem IsCubeDifferential.d_p11 (hp : IsParts p) (hd : IsCubeDifferential d p) (y : C) :
    d (p true true y) = p true true (d (p true true y)) := by
  have h := hp.sum (d (p true true y))
  have h1 := hd.mono true true false false y (Or.inl (by decide))
  have h2 := hd.mono true true false true y (Or.inl (by decide))
  have h3 := hd.mono true true true false y (Or.inr (by decide))
  rw [h1, h2, h3] at h
  simpa using h.symm

/-- The differential of an element of the `(0,1)`-part has components in the `(0,1)`- and
`(1,1)`-parts only. -/
theorem IsCubeDifferential.d_p01 (hp : IsParts p) (hd : IsCubeDifferential d p) (z : C) :
    d (p false true z) =
      p false true (d (p false true z)) + p true true (d (p false true z)) := by
  have h := hp.sum (d (p false true z))
  have h1 := hd.mono false true false false z (Or.inr (by decide))
  have h3 := hd.mono false true true false z (Or.inr (by decide))
  rw [h1, h3] at h
  simpa using h.symm

/-- `X₃` is stable under the differential. -/
theorem d_mem_X₃ (hp : IsParts p) (hd : IsCubeDifferential d p) (ht : IsUnitMap d p t)
    {x : C} (hx : x ∈ X₃ p t) : d x ∈ X₃ p t := by
  obtain ⟨z, y, rfl⟩ := mem_X₃.1 hx
  refine mem_X₃.2 ⟨d (p true true z) + y, -d (p true true y), ?_⟩
  have h1 := hd.d_p11 hp z
  have h2 := hd.d_p11 hp y
  have h3 := ht.d_t y
  simp only [map_add, map_neg]
  rw [← h1, ← h2]
  linear_combination (norm := abel) h3

/-- `X₂` is stable under the differential. -/
theorem d_mem_X₂ (hd : IsCubeDifferential d p) {x : C} (hx : x ∈ X₂ d p) : d x ∈ X₂ d p := by
  obtain ⟨z, y, rfl⟩ := mem_X₂.1 hx
  exact mem_X₂.2 ⟨0, z, by simp [hd.sq]⟩

/-- `X₁` is stable under the differential. -/
theorem d_mem_X₁ (hp : IsParts p) (hd : IsCubeDifferential d p) (ht : IsUnitMap d p t)
    {x : C} (hx : x ∈ X₁ d p t) : d x ∈ X₁ d p t := by
  obtain ⟨z, rfl⟩ := mem_X₁.1 hx
  refine mem_X₁.2 ⟨d (p false true z), ?_⟩
  have h1 := hd.d_p01 hp z
  have h2 := ht.d_t (d (p false true z))
  have h3 := hd.d_p11 hp (d (p false true z))
  -- `d (d z₀₁) = 0` splits as `d z' + d w = 0`
  have h4 : d (p false true (d (p false true z))) + d (p true true (d (p false true z))) = 0 := by
    rw [← map_add, ← h1, hd.sq]
  have h5 : p true true (d (p false true (d (p false true z)))) =
      -d (p true true (d (p false true z))) := by
    have h6 : p true true (d (p false true (d (p false true z))) +
        d (p true true (d (p false true z)))) = 0 := by rw [h4, map_zero]
    rw [map_add, ← h3] at h6
    linear_combination (norm := abel) h6
  rw [h5, map_sub, h2, map_neg]
  linear_combination (norm := abel) h1

/-- Every element is a sum of elements of `X₁`, `X₂` and `X₃`. -/
theorem exists_decomposition (hp : IsParts p) (hu : IsCoefficientMap d p t u) (c : C) :
    ∃ x₁ ∈ X₁ d p t, ∃ x₂ ∈ X₂ d p, ∃ x₃ ∈ X₃ p t, c = x₁ + x₂ + x₃ := by
  -- remove the part seen by `u`
  have h0 : u (d (u c)) = u c := by
    have := hu.u_d (u c)
    rwa [hu.mem] at this
  have h1 : u (p true false (c - d (u c))) = 0 := by
    rw [← hu.eq_p, map_sub, h0, sub_self]
  obtain ⟨y, hy⟩ := hu.ker _ h1
  refine ⟨_, mem_X₁.2 ⟨c - d (u c), rfl⟩, _, mem_X₂.2 ⟨c - d (u c), u c, rfl⟩, _,
    mem_X₃.2 ⟨c - d (u c), y + d (p false true (c - d (u c))), rfl⟩, ?_⟩
  have h2 := hp.sum (c - d (u c))
  rw [hu.mem c, map_add, map_add, ← hy]
  linear_combination (norm := abel) -h2

/-- The decomposition into `X₁`, `X₂`, `X₃` is unique: the three submodules are independent. -/
theorem decomposition_unique (hp : IsParts p) (ht : IsUnitMap d p t)
    (hu : IsCoefficientMap d p t u) {x₁ x₂ x₃ : C} (h₁ : x₁ ∈ X₁ d p t) (h₂ : x₂ ∈ X₂ d p)
    (h₃ : x₃ ∈ X₃ p t) (h : x₁ + x₂ + x₃ = 0) : x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 := by
  obtain ⟨z₁, rfl⟩ := mem_X₁.1 h₁
  obtain ⟨z₂, y₂, rfl⟩ := mem_X₂.1 h₂
  obtain ⟨z₃, y₃, rfl⟩ := mem_X₃.1 h₃
  -- apply `u`
  have hu1 : u (p false true z₁) = 0 := by
    rw [hu.eq_p, hp.orth _ _ _ _ _ (by decide), map_zero]
  have hu2 : u (p false false z₂) = 0 := by
    rw [hu.eq_p, hp.orth _ _ _ _ _ (by decide), map_zero]
  have hu3 : u (p true true z₃) = 0 := by
    rw [hu.eq_p, hp.orth _ _ _ _ _ (by decide), map_zero]
  have hy₂ : p false false y₂ = 0 := by
    have := congrArg u h
    simpa [map_add, map_sub, hu1, hu2, hu3, hu.u_t, hu.u_d] using this
  -- apply `p 0 1`
  have hz₁ : p false true z₁ = 0 := by
    have h' := congrArg (p false true) h
    have e1 : p false true (t (p true true (d (p false true z₁)))) = 0 := by
      rw [← ht.mem]; exact hp.orth _ _ _ _ _ (by decide)
    have e2 : p false true (t (p true true y₃)) = 0 := by
      rw [← ht.mem]; exact hp.orth _ _ _ _ _ (by decide)
    have e3 : p false true (p false false z₂) = 0 := hp.orth _ _ _ _ _ (by decide)
    have e4 : p false true (p true true z₃) = 0 := hp.orth _ _ _ _ _ (by decide)
    simpa [map_add, map_sub, hy₂, hp.idem, e1, e2, e3, e4] using h'
  -- apply `p 0 0`
  have hz₂ : p false false z₂ = 0 := by
    have h' := congrArg (p false false) h
    have e2 : p false false (t (p true true y₃)) = 0 := by
      rw [← ht.mem]; exact hp.orth _ _ _ _ _ (by decide)
    have e4 : p false false (p true true z₃) = 0 := hp.orth _ _ _ _ _ (by decide)
    simpa [map_add, map_sub, hy₂, hz₁, hp.idem, e2, e4] using h'
  refine ⟨by simp [hz₁], by simp [hz₂, hy₂], ?_⟩
  simpa [hz₁, hz₂, hy₂] using h

end

end ReidemeisterII
