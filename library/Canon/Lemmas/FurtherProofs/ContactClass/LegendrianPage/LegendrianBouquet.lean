/-
Bouquets of Legendrian loops in a contact submanifold.
-/
import Canon.Lemmas.ContactOpenBook.Ambient

/-!
# Bouquets of Legendrian loops

Loops with a common point that are Legendrian curves in a contact submanifold of a Euclidean space,
meet nowhere else, and near the common point are different rays of a disc tangent to the contact
plane.

## Main definition

* `FurtherProofs.ContactClass.IsLegendrianBouquet A c w X a`.
-/

open scoped ContDiff Topology
open Set Filter ContactOpenBook

noncomputable section

namespace FurtherProofs.ContactClass

variable {N : ℕ}

/-- The curves `c` are on the unit interval Legendrian loops at `w`, embedded but for their ends and
disjoint but for `w`, and near `w` they are the rays with the directions `a` of the disc `X`, which
is tangent to the contact plane. -/
structure IsLegendrianBouquet {κ : Type*} (A : Ambient N) (c : κ → ℝ → Space N) (w : Space N)
    (X : ℂ → Space N) (a : κ × Bool → ℂ) : Prop where
  /-- The curves are smooth. -/
  contDiff : ∀ i, ContDiff ℝ ∞ (c i)
  /-- They are immersed. -/
  deriv_ne_zero : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, deriv (c i) u ≠ 0
  /-- They lie on the manifold. -/
  mem_carrier : ∀ i u, c i u ∈ A.carrier
  /-- They are Legendrian. -/
  a_deriv : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, A.a (c i u) (deriv (c i) u) = 0
  /-- They begin at `w`. -/
  apply_zero : ∀ i, c i 0 = w
  /-- They end at `w`. -/
  apply_one : ∀ i, c i 1 = w
  /-- They meet nowhere else. -/
  eq_of_eq : ∀ i k, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, c i u = c k v → i = k ∧ u = v
  /-- The disc is smooth. -/
  contDiffAt : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ X z
  /-- It is immersed. -/
  injective_fderiv : Function.Injective (fderiv ℝ X 0)
  /-- It is tangent to the contact plane. -/
  a_fderiv : ∀ v, A.a w (fderiv ℝ X 0 v) = 0
  /-- The directions are different. -/
  injective : Function.Injective a
  /-- They are unit vectors. -/
  norm_eq : ∀ p, ‖a p‖ = 1
  /-- The curves leave and reach `w` along the rays. -/
  eq_ray : ∀ i, ∀ᶠ u : ℝ in 𝓝 0, c i u = X (u * a (i, false)) ∧ c i (1 - u) = X (u * a (i, true))

namespace IsLegendrianBouquet

variable {κ : Type*} {A : Ambient N} {c : κ → ℝ → Space N} {w : Space N} {X : ℂ → Space N}
  {a : κ × Bool → ℂ} (h : IsLegendrianBouquet A c w X a)

include h

/-- A loop is at `w` at its ends only. -/
theorem eq_zero_or_one {i : κ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hw : c i u = w) :
    u = 0 ∨ u = 1 := by
  by_contra! h2
  exact h2.1 (h.eq_of_eq i i u ⟨hu.1.lt_of_ne' h2.1, hu.2.lt_of_ne h2.2⟩ 0 ⟨le_rfl, zero_le_one⟩
    (hw.trans (h.apply_zero i).symm)).2

/-- The centre of the disc. -/
theorem disc_zero [Nonempty κ] : X 0 = w := by
  have i := Classical.arbitrary κ
  have h2 := (h.eq_ray i).self_of_nhds.1
  rw [Complex.ofReal_zero, zero_mul] at h2
  exact h2.symm.trans (h.apply_zero i)

/-- The derivative of a loop. -/
theorem fderiv_apply (i : κ) (u v : ℝ) : fderiv ℝ (c i) u v = v • deriv (c i) u := by
  rw [((h.contDiff i).differentiable (by simp) u).hasDerivAt.hasFDerivAt.fderiv]
  rfl

/-- The differential of a loop is injective. -/
theorem injective_fderiv_apply (i : κ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Function.Injective (fderiv ℝ (c i) u) := fun x y hxy => by
  rw [h.fderiv_apply, h.fderiv_apply] at hxy
  exact smul_left_injective ℝ (h.deriv_ne_zero i u hu) hxy

end IsLegendrianBouquet

end FurtherProofs.ContactClass
