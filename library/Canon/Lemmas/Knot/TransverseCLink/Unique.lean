/-
A polynomial determines its transverse ℂ-link.
-/
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Knot.SphereCarrier
import Canon.Lemmas.Knot.TransverseCLink.Coordinates

/-!
# The transverse ℂ-link of a polynomial

* `Knot.IsTransverseCLinkOf.exists_reparam`: the transverse ℂ-links of one polynomial differ by the
  numbering of the components and by increasing changes of the parameters.
-/

open scoped Manifold ContDiff
open Metric Set Knot.TransverseCLink

namespace Knot

/-- **A polynomial determines its transverse ℂ-link** as an oriented submanifold of the sphere: any
two such links differ by the numbering of the components and by increasing changes of the
parameters. -/
theorem IsTransverseCLinkOf.exists_reparam {f : MvPolynomial (Fin 2) ℂ} {m m' : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'} (h : IsTransverseCLinkOf f L)
    (h' : IsTransverseCLinkOf f L') :
    ∃ (σ : Fin m' ≃ Fin m) (φ : Fin m' → ℝ → ℝ), ∀ i, ContDiff ℝ ∞ (φ i) ∧
      (∀ t, 0 < deriv (φ i) t) ∧ (∀ t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) ∧
        ∀ t, L' i t = L (σ i) (φ i t) := by
  have hc : L.carrier = L'.carrier := h.carrier_eq.trans h'.carrier_eq.symm
  obtain rfl : m = m' := Link.eq_of_carrier_eq L L' hc
  obtain ⟨σ, hσ⟩ := Link.exists_perm_range_subset_of_carrier_eq L L' hc
  have hper {n : ℕ} (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (i : Fin n) :
      Function.Periodic (fun t => toC2 (K i t)) (2 * Real.pi) := fun t =>
    congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => toC2 x) (K.periodic i t)
  have hinj {n : ℕ} (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (i : Fin n)
      (s t : ℝ) (hst : toC2 (K i s) = toC2 (K i t)) : ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
    (K.injective (Subtype.ext (coordsEquiv.injective hst))).2
  have hran (i : Fin m) :
      range (fun t => toC2 (L' i t)) ⊆ range fun t => toC2 (L (σ i) t) := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := hσ i ⟨t, rfl⟩
    exact ⟨s, congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => toC2 x) hs⟩
  have key (i : Fin m) : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) ∧ ∀ t, L' i t = L (σ i) (φ t) := by
    obtain ⟨t, c, hval, -, hd⟩ := Link.exists_ne_zero_smul_deriv_of_range_subset
      (contDiff_toC2_link L (σ i)) (hper L _) (velocity_ne_zero L _) (hinj L _)
      (contDiff_toC2_link L' i) (hran i) (velocity_ne_zero L' i 0)
    have h₀ := im_hermitian_pos h' i 0
    have hv : velocity L' i 0 = (c : ℂ) • velocity L (σ i) t := hd
    rw [hv, hermitian_smul, hval, Complex.im_ofReal_mul] at h₀
    obtain ⟨φ, h₁, h₂, h₃, h₄⟩ := Link.exists_reparam_of_range_subset (contDiff_toC2_link L (σ i))
      (hper L _) (velocity_ne_zero L _) (hinj L _) (contDiff_toC2_link L' i) (hper L' i)
      (velocity_ne_zero L' i) (hinj L' i) (hran i)
      ⟨0, t, hval, c, pos_of_mul_pos_left h₀ (im_hermitian_pos h (σ i) t).le, hd⟩
    exact ⟨φ, h₁, h₂, h₃, fun t => Subtype.ext (coordsEquiv.injective (h₄ t))⟩
  choose φ hφ using key
  exact ⟨σ, φ, hφ⟩

end Knot
