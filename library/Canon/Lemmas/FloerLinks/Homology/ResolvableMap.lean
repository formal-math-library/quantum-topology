/-
Resolvable objects from bounded dimension, and along exact functors.
-/
import Canon.Lemmas.FloerLinks.Homology.ResolvableGlue
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Resolvable objects along exact functors

An object of bounded dimension in a class with covers of bounded loss is resolvable with every
slope, the bound lowered by a constant. An exact functor that sends the projective
objects of `Low n` to objects resolvable at `n - c` sends the objects resolvable at `m` to objects
resolvable at `m - c`.

## Main results

* `FloerLinks.isResolvable_of_dimension`
* `FloerLinks.IsResolvable.map`
-/

universe v u v' u'

open CategoryTheory Limits

namespace FloerLinks

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- With classes `Fin j n`, of dimension at most `j`, whose members at `j = 0` are projective in
`Low n` and otherwise have covers in `Low (n - b)` with kernels in `Fin (j - 1) (n - b)`, a member
of `Fin d m` is resolvable at `m - d (D + b)`. -/
theorem isResolvable_of_dimension {Low : ℤ → ObjectProperty A}
    {Fin : ℕ → ℤ → ObjectProperty A} {D b : ℤ} (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hanti : ∀ n n' (X : A), n' ≤ n → Low n X → Low n' X)
    (hzero : ∀ n (X : A), IsZero X → Low n X)
    (hproj : ∀ n X, Fin 0 n X → Projective X ∧ Low n X)
    (hcover : ∀ j n X, Fin (j + 1) n X → ∃ (P : A) (π : P ⟶ X),
      Projective P ∧ Low (n - b) P ∧ Epi π ∧ Fin j (n - b) (kernel π))
    (d : ℕ) {m : ℤ} {X : A} (hX : Fin d m X) :
    IsResolvable Low D (m - d * (D + b)) X := by
  refine ⟨fun n Y => IsZero Y ∨ ∃ (j : ℕ) (n₀ : ℤ), Fin j n₀ Y ∧ n + j * (D + b) ≤ n₀,
    Or.inr ⟨d, m, hX, by linarith⟩, ?_⟩
  rintro n Y (hY | ⟨j, n₀, hY, hle⟩)
  · exact ⟨Y, 𝟙 Y, hY.projective, hzero n Y hY, inferInstance,
      Or.inl (isZero_kernel_of_mono (𝟙 Y))⟩
  rcases j with _ | j
  · obtain ⟨hP, hlow⟩ := hproj n₀ Y hY
    exact ⟨Y, 𝟙 Y, hP, hanti n₀ n Y (by simpa using hle) hlow,
      inferInstance, Or.inl (isZero_kernel_of_mono (𝟙 Y))⟩
  obtain ⟨P, π, hP, hlow, _, hK⟩ := hcover j n₀ Y hY
  exact ⟨P, π, hP, hanti _ n P (by push_cast at hle; nlinarith) hlow, inferInstance,
    Or.inr ⟨j, n₀ - b, hK, by push_cast at hle ⊢; nlinarith⟩⟩

variable {B : Type u'} [Category.{v'} B] [Abelian B]

/-- An exact functor that sends the projective objects of `Low n` to objects resolvable at `n - c`
keeps resolvability, the bound lowered by `c`. -/
theorem IsResolvable.map {Low : ℤ → ObjectProperty A} {Low' : ℤ → ObjectProperty B} {D c : ℤ}
    (hsum : ∀ n (X Y : B), Low' n X → Low' n Y → Low' n (X ⊞ Y))
    (hzero : ∀ n (X : B), IsZero X → Low' n X) (F : A ⥤ B) [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hF : ∀ n P, Projective P → Low n P → IsResolvable Low' D (n - c) (F.obj P))
    {m : ℤ} {X : A} (hX : IsResolvable Low D m X) :
    IsResolvable Low' D (m - c) (F.obj X) := by
  refine isResolvable_of_covers hsum hzero
    (fun n Z => ∃ Y, IsResolvable Low D (n + c) Y ∧ Nonempty (Z ≅ F.obj Y)) ?_
    ⟨X, by rwa [sub_add_cancel], ⟨Iso.refl _⟩⟩
  rintro n Z ⟨Y, hY, ⟨e⟩⟩
  obtain ⟨P, π, hP, hlow, _, hK⟩ := hY.exists_cover
  have h := hF _ P hP hlow
  rw [add_sub_cancel_right] at h
  exact ⟨F.obj P, F.map π ≫ e.inv, h, inferInstance, kernel π,
    by rwa [show n + D + c = n + c + D by ring],
    ⟨kernelCompMono _ _ ≪≫ (PreservesKernel.iso F π).symm⟩⟩

end FloerLinks
