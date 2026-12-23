/-
Chain endomorphisms over a field that vanish on homology.
-/
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective

/-!
# Vanishing on homology gives a homotopy

Over a field an endomorphism of a complex that sends cycles to boundaries and commutes with the
differential is homotopic to zero.

## Main results

* `FloerLinks.Detection.Reduction.exists_homotopy_of_ker_le_range`: the homotopy.
-/

namespace FloerLinks.Detection.Reduction

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- **A chain map that is zero on homology is homotopic to zero**, over a division ring. -/
theorem exists_homotopy_of_ker_le_range (d g : V →ₗ[K] V) (hd : d ∘ₗ d = 0)
    (hdg : d ∘ₗ g = g ∘ₗ d) (hg : ∀ z, d z = 0 → g z ∈ LinearMap.range d) :
    ∃ h : V →ₗ[K] V, ∀ x, g x = d (h x) + h (d x) := by
  obtain ⟨s₀, hs₀⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨P₀, hP₀⟩ := (LinearMap.range d).subtype.exists_leftInverse_of_injective
    (LinearMap.range d).ker_subtype
  let P : V →ₗ[K] V := (LinearMap.range d).subtype ∘ₗ P₀
  let s : V →ₗ[K] V := s₀ ∘ₗ P₀
  have hP : ∀ b ∈ LinearMap.range d, P b = b := fun b hb =>
    congrArg Subtype.val (LinearMap.congr_fun hP₀ ⟨b, hb⟩)
  have hds : ∀ x, d (s x) = P x := fun x =>
    congrArg Subtype.val (LinearMap.congr_fun hs₀ (P₀ x))
  have hdd : ∀ x, d (d x) = 0 := fun x => LinearMap.congr_fun hd x
  have hgd : ∀ x, d (g x) = g (d x) := fun x => LinearMap.congr_fun hdg x
  refine ⟨g ∘ₗ s + s ∘ₗ g ∘ₗ (LinearMap.id - s ∘ₗ d - P), fun x => ?_⟩
  set u := x - s (d x) - P x with hu
  have hdu : d u = 0 := by
    rw [hu, map_sub, map_sub, hds, hP _ (LinearMap.mem_range_self d x), sub_self, zero_sub,
      neg_eq_zero, ← hds, hdd]
  have h0 : d x - s (d (d x)) - P (d x) = 0 := by
    rw [hdd, map_zero, sub_zero, hP _ (LinearMap.mem_range_self d x), sub_self]
  have e₁ : (g ∘ₗ s + s ∘ₗ g ∘ₗ (LinearMap.id - s ∘ₗ d - P) : V →ₗ[K] V) x =
      g (s x) + s (g u) := rfl
  have e₂ : (g ∘ₗ s + s ∘ₗ g ∘ₗ (LinearMap.id - s ∘ₗ d - P) : V →ₗ[K] V) (d x) =
      g (s (d x)) + s (g (d x - s (d (d x)) - P (d x))) := rfl
  rw [e₁, e₂, h0, map_zero, map_zero, add_zero, map_add, hgd, hds, hds, hP _ (hg u hdu), hu,
    map_sub, map_sub]
  abel

end FloerLinks.Detection.Reduction
