/-
The directions in which dual loops leave their common point.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.DualLoops
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Directions of dual loops

Dual loops leave and reach their common point in different directions, and so do their images under
a diffeomorphism.

## Main results

* `ContactClass.IsDualLoops.eq_or_ne_smul`: where two of the loops meet, they are one loop at one
  time, or they come from different directions.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The inward velocity of a curve that is a ray of a disc near its end. -/
theorem smul_mfderiv_eq_of_ray {g : ℝ → M} {u s : ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) g u) {χ : ℂ → M}
    (hχ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) χ 0) {a : ℂ}
    (h : ∀ᶠ r : ℝ in 𝓝 0, g (u + s * r) = χ (r * a)) :
    s • (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) g u (1 : ℝ)) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ 0 a := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => u + s * r) 0
      (s • ContinuousLinearMap.id ℝ ℝ) :=
    (((hasFDerivAt_id (0 : ℝ)).const_mul s).const_add u).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun r : ℝ => (r : ℂ) * a) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight a) := by
    have h3 := ((ContinuousLinearMap.id ℝ ℝ).smulRight a).hasFDerivAt (x := 0)
    exact h3.hasMFDerivAt
  have hu : u + s * 0 = u := by simp
  have ha : ((0 : ℝ) : ℂ) * a = 0 := by simp
  have h3 := HasMFDerivAt.comp (0 : ℝ) (g := g) (hu.symm ▸ hg).hasMFDerivAt h1
  have h4 := HasMFDerivAt.comp (0 : ℝ) (g := χ) (ha.symm ▸ hχ).hasMFDerivAt h2
  let G : ℝ → ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun v => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) g v
  let X : ℂ → ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun z => mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ z
  have h5 : G (u + s * 0) (s • (1 : ℝ)) = X ((0 : ℝ) * a) ((1 : ℝ) • a) :=
    congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A 1)
      (hasMFDerivAt_unique h3 (h4.congr_of_eventuallyEq h))
  rw [hu, ha, map_smul, one_smul] at h5
  exact h5

variable {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {κ : Type*} {F : κ → ℝ × ℝ → M} {w : M}
  {g : κ → ℝ → M}

/-- **Directions of dual loops.**  Where two dual loops meet after a diffeomorphism, they are one
loop at one time, or both are at an end, from which they leave in different directions. -/
theorem IsDualLoops.eq_or_ne_smul (hg : IsDualLoops π L F w g) (ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) {k k' : κ}
    {u u' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1) (h : ψ (g k u) = ψ (g k' u')) :
    k = k' ∧ u = u' ∨ ∃ s s' : ℝ, s * s = 1 ∧ s' * s' = 1 ∧ (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ s * (x - u)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ s' * (x - u')) ∧ ∀ r : ℝ, 0 < r →
        s • (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (ψ ∘ g k) u (1 : ℝ)) ≠
          r • s' • (show EuclideanSpace ℝ (Fin 3) from
            mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (ψ ∘ g k') u' (1 : ℝ)) := by
  have h0 : g k u = g k' u' := ψ.injective h
  by_cases h1 : u ∈ Ioo (0 : ℝ) 1
  · exact Or.inl (hg.eq_of_eq k k' u h1 u' hu' h0)
  by_cases h2 : u' ∈ Ioo (0 : ℝ) 1
  · exact Or.inl ((hg.eq_of_eq k' k u' h2 u hu h0.symm).imp Eq.symm Eq.symm)
  obtain ⟨χ, a, hχ, hχi, -, ha, ha1, hstar⟩ := hg.exists_star
  have hχ0 := hχ.self_of_nhds.mdifferentiableAt (by simp)
  have hψ : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) ψ x := ψ.contMDiff.mdifferentiable (by simp)
  let A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (ψ ∘ χ) 0
  have hA : Injective A := by
    have h3 : A = _ := mfderiv_comp 0 (hψ _) hχ0
    rw [h3]
    exact (ψ.mfderivToContinuousLinearEquiv (by simp) (χ 0)).injective.comp hχi
  have hend : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, u ∉ Ioo (0 : ℝ) 1 → ∃ (b : Bool) (s : ℝ), s * s = 1 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ s * (x - u)) ∧ u = (if b then 1 else 0) ∧
      s • (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (ψ ∘ g k) u (1 : ℝ)) =
        A (a (k, b)) := fun k u hu hu1 => by
    have hgk : ∀ u, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (ψ ∘ g k) u := fun u =>
      (hψ _).comp u ((hg.contMDiff k).mdifferentiable (by simp) u)
    rcases hu.1.eq_or_lt with rfl | h3
    · refine ⟨false, 1, one_mul 1, fun x hx => by linarith [hx.1], by simp,
        smul_mfderiv_eq_of_ray (hgk 0) ((hψ _).comp 0 hχ0) ?_⟩
      filter_upwards [hstar k] with r hr
      simp [hr.1]
    · obtain rfl : u = 1 := hu.2.antisymm (not_lt.1 fun h4 => hu1 ⟨h3, h4⟩)
      refine ⟨true, -1, by norm_num, fun x hx => by linarith [hx.2], by simp,
        smul_mfderiv_eq_of_ray (hgk 1) ((hψ _).comp 0 hχ0) ?_⟩
      filter_upwards [hstar k] with r hr
      simp [← hr.2, sub_eq_add_neg]
  obtain ⟨b, s, hs, hsx, hb, hv⟩ := hend k u hu h1
  obtain ⟨b', s', hs', hsx', hb', hv'⟩ := hend k' u' hu' h2
  by_cases hp : (k, b) = (k', b')
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hp
    exact Or.inl ⟨rfl, hb.trans hb'.symm⟩
  refine Or.inr ⟨s, s', hs, hs', hsx, hsx', fun r hr h3 => hp (ha ?_)⟩
  have h4 : a (k, b) = r • a (k', b') := hA (by
    rw [map_smul, ← hv, ← hv']
    exact h3)
  have h5 := congrArg norm h4
  rw [norm_smul, ha1, ha1, mul_one, Real.norm_of_nonneg hr.le] at h5
  rw [h4, ← h5, one_smul]

end ContactClass
