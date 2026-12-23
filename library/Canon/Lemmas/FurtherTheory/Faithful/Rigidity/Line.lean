/-
Holomorphic line bundles given by their smooth sections.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Derivation

/-!
# Holomorphic line bundles given by their smooth sections

A holomorphic line bundle over a manifold `M` is given by its smooth sections, as functions on a
set over `M` such as its circle bundle, and by holomorphic frames: near every point the sections are
the products of one of them with the smooth functions, and the holomorphic ones are the products
with holomorphic functions.

## Main definitions

* `FurtherTheory.Faithful.HolomorphicLine`: the sections of a holomorphic line bundle;
* `FurtherTheory.Faithful.IsSectionFrame`: its frames.
-/

open Filter Function Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The function `e` on `P` is near `m` a frame for the functions in `S`: these are there the
products of `e` with functions on `M`, which are holomorphic at the points where the section is. -/
def IsSectionFrame (J : M → E → E) {P : Type*} (proj : P → M) (S : Set (P → ℂ))
    (hol : (P → ℂ) → M → Prop) (m : M) (e : P → ℂ) : Prop :=
  e ∈ S ∧ (∀ᶠ p in (𝓝 m).comap proj, e p ≠ 0) ∧ ∀ s ∈ S, ∃ φ : M → ℂ,
    ContMDiff I 𝓘(ℝ, ℂ) ∞ φ ∧ (∀ᶠ p in (𝓝 m).comap proj, s p = φ (proj p) * e p) ∧
      ∀ᶠ x in 𝓝 m, (hol s x ↔ IsHolomorphicFunctionAt I J φ x)

/-- A holomorphic line bundle over `M`: its smooth sections, as functions on a set `P` over `M`, and
the points where they are holomorphic, with frames near every point. -/
structure HolomorphicLine (J : M → E → E) (P : Type*) where
  /-- The projection. -/
  proj : P → M
  surjective_proj : Surjective proj
  /-- The smooth sections. -/
  sections : Submodule ℂ (P → ℂ)
  /-- The section is holomorphic at the point. -/
  IsHolomorphicAt : (P → ℂ) → M → Prop
  mul_mem : ∀ {f : M → ℂ}, ContMDiff I 𝓘(ℝ, ℂ) ∞ f → ∀ {s : P → ℂ}, s ∈ sections →
    (fun p => f (proj p) * s p) ∈ sections
  exists_frame : ∀ m, ∃ e, IsSectionFrame I J proj sections IsHolomorphicAt m e

variable {I} {J : M → E → E} {P : Type*}

namespace HolomorphicLine

variable (L : HolomorphicLine I J P) {m : M} {e s s' : P → ℂ} {f : M → ℂ}

/-- The section `s` is holomorphic near `m`. -/
def IsHolomorphicNear (s : P → ℂ) (m : M) : Prop :=
  ∀ᶠ x in 𝓝 m, L.IsHolomorphicAt s x

variable {L}

/-- Two functions on `M` that give the same multiple of a frame agree. -/
theorem eventuallyEq_of_mul_frame (he : ∀ᶠ p in (𝓝 m).comap L.proj, e p ≠ 0) {φ φ' : M → ℂ}
    (h : ∀ᶠ p in (𝓝 m).comap L.proj, φ (L.proj p) * e p = φ' (L.proj p) * e p) :
    φ =ᶠ[𝓝 m] φ' := by
  filter_upwards [eventually_comap.1 (he.and h)] with x hx
  obtain ⟨p, rfl⟩ := L.surjective_proj x
  exact mul_right_cancel₀ (hx p rfl).1 (hx p rfl).2

/-- Holomorphy near a point depends on the section near the point only. -/
theorem IsHolomorphicNear.congr (hs : L.IsHolomorphicNear s m) (hsm : s ∈ L.sections)
    (hsm' : s' ∈ L.sections) (h : s =ᶠ[(𝓝 m).comap L.proj] s') : L.IsHolomorphicNear s' m := by
  obtain ⟨e, -, he, hcoeff⟩ := L.exists_frame m
  obtain ⟨φ, -, hφ, hφs⟩ := hcoeff s hsm
  obtain ⟨φ', -, hφ', hφs'⟩ := hcoeff s' hsm'
  have h1 : φ =ᶠ[𝓝 m] φ' := eventuallyEq_of_mul_frame he <| by
    filter_upwards [hφ, hφ', h] with p h1 h2 h3
    rw [← h1, ← h2, h3]
  filter_upwards [hs, hφs, hφs', h1.eventuallyEq_nhds] with x hx h2 h3 h4
  exact h3.2 ((h2.1 hx).congr_of_eventuallyEq h4.symm)

/-- The product of a holomorphic section with a holomorphic function is holomorphic. -/
theorem IsHolomorphicNear.mul (hs : L.IsHolomorphicNear s m) (hsm : s ∈ L.sections)
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) (hfm : ∀ᶠ x in 𝓝 m, IsHolomorphicFunctionAt I J f x) :
    L.IsHolomorphicNear (fun p => f (L.proj p) * s p) m := by
  obtain ⟨e, -, he, hcoeff⟩ := L.exists_frame m
  obtain ⟨φ, -, hφ, hφs⟩ := hcoeff s hsm
  obtain ⟨φ', -, hφ', hφs'⟩ := hcoeff _ (L.mul_mem hf hsm)
  have h1 : φ' =ᶠ[𝓝 m] fun x => f x * φ x := eventuallyEq_of_mul_frame he <| by
    filter_upwards [hφ, hφ'] with p h1 h2
    rw [← h2, h1, mul_assoc]
  filter_upwards [hs, hφs, hφs', h1.eventuallyEq_nhds, hfm] with x hx h2 h3 h4 h5
  exact h3.2 ((h5.mul (h2.1 hx)).congr_of_eventuallyEq h4)

/-- A frame is holomorphic. -/
theorem isHolomorphicNear_frame
    (he : IsSectionFrame I J L.proj L.sections L.IsHolomorphicAt m e) :
    L.IsHolomorphicNear e m := by
  obtain ⟨φ, -, hφ, hφs⟩ := he.2.2 e he.1
  have h1 : φ =ᶠ[𝓝 m] fun _ => 1 := eventuallyEq_of_mul_frame he.2.1 <| by
    filter_upwards [hφ] with p h1
    rw [← h1, one_mul]
  filter_upwards [hφs, h1.eventuallyEq_nhds] with x hx h2
  exact hx.2 ((IsHolomorphicFunctionAt.const 1).congr_of_eventuallyEq h2)

/-- A section that vanishes near a point is holomorphic there. -/
theorem isHolomorphicNear_of_eventuallyEq_zero (hsm : s ∈ L.sections)
    (h : s =ᶠ[(𝓝 m).comap L.proj] 0) : L.IsHolomorphicNear s m := by
  obtain ⟨e, hem, he, hcoeff⟩ := L.exists_frame m
  obtain ⟨φ, -, hφ, hφs⟩ := hcoeff s hsm
  have h1 : φ =ᶠ[𝓝 m] fun _ => 0 := eventuallyEq_of_mul_frame he <| by
    filter_upwards [hφ, h] with p h1 h2
    rw [← h1, h2, Pi.zero_apply, zero_mul]
  filter_upwards [hφs, h1.eventuallyEq_nhds] with x hx h2
  exact hx.2 ((IsHolomorphicFunctionAt.const 0).congr_of_eventuallyEq h2)

end HolomorphicLine

end FurtherTheory.Faithful

end
