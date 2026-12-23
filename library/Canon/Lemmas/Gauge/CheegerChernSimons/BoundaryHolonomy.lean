/-
The holonomy along the boundary of a connection unipotent on the boundary.
-/
import Canon.Gauge.CheegerChernSimons
import Canon.Lemmas.Gauge.Holonomy.PathOrderedExp
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The holonomy along the boundary

The transport of a connection unipotent on the boundary along a path in the boundary is upper
unitriangular. So a representation that is the holonomy of such a connection takes the classes of
smooth loops in the boundary to upper unitriangular matrices.

## Main results

* `Gauge.Connection.IsUnipotentOnBoundary.hasHolonomyAlong_unitriangular`
* `Gauge.Connection.IsUnipotentOnBoundary.hasHolonomy_unitriangular`
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Set

noncomputable section

namespace Gauge.Connection.IsUnipotentOnBoundary

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {n : ℕ}
  {A : Connection (𝓡∂ 3) M
    (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin n) (Fin n) ℂ →* ℂ))}

/-- The holonomy along a path in the boundary of a connection unipotent on the boundary is upper
unitriangular. -/
theorem hasHolonomyAlong_unitriangular (hu : A.IsUnipotentOnBoundary) {Γ : ℝ → M}
    (hΓ : ∀ t ∈ Icc (0 : ℝ) 1, Γ t ∈ (𝓡∂ 3).boundary M) {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : A.HasHolonomyAlong Γ g) {i j : Fin n} (hji : j ≤ i) : (g - 1) i j = 0 := by
  obtain ⟨hs, h, h0, hd, -, rfl⟩ := hg
  let X : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t =>
    A (Γ t) ![mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 3) Γ (Icc (0 : ℝ) 1) t (1 : ℝ)]
  have hX : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ a b : Fin n, b ≤ a → X t a b = 0 := by
    intro t ht a b hba
    have hn : Icc (0 : ℝ) 1 ∈ nhds t := Icc_mem_nhds ht.1 ht.2
    have hm : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) Γ t :=
      ((hs t (Ioo_subset_Icc_self ht)).mdifferentiableWithinAt (by simp)).mdifferentiableAt hn
    have hv := Manifold.mfderiv_apply_zero_eq_zero hm BoundarylessManifold.isInteriorPoint
      (hΓ t (Ioo_subset_Icc_self ht)) (1 : ℝ)
    show A (Γ t) ![mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 3) Γ (Icc (0 : ℝ) 1) t (1 : ℝ)] a b = 0
    rw [mfderivWithin_of_mem_nhds hn]
    exact hu (Γ t) (hΓ t (Ioo_subset_Icc_self ht)) _ hv a b hba
  suffices key : ∀ k : ℕ, ∀ b : Fin n, (b : ℕ) < k → ∀ a, b ≤ a → ∀ t ∈ Icc (0 : ℝ) 1,
      h t a b = (1 : Matrix (Fin n) (Fin n) ℂ) a b by
    rw [Matrix.sub_apply, key n j j.isLt i hji 1 (right_mem_Icc.2 zero_le_one), sub_self]
  intro k
  induction k with
  | zero => intro b hb; omega
  | succ k ih =>
    intro b hb a hba
    let ℓ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap
        ({ toFun := fun Y => Y a b
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℂ)
    have hc : ContinuousOn (fun t => h t a b) (Icc (0 : ℝ) 1) := fun t ht =>
      (ℓ.hasFDerivAt.comp_hasDerivWithinAt t (hd t ht)).continuousWithinAt
    have hz : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t => h t a b) 0 t := by
      intro t ht
      have h1 := (ℓ.hasFDerivAt.comp_hasDerivWithinAt t
        (hd t (Ioo_subset_Icc_self ht))).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      refine h1.congr_deriv ?_
      show (h t * X t) a b = 0
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      rcases le_or_gt b c with hbc | hcb
      · rw [hX t ht c b hbc, mul_zero]
      · rw [ih c (by have : (c : ℕ) < (b : ℕ) := hcb; omega) a (hcb.le.trans hba) t
          (Ioo_subset_Icc_self ht), Matrix.one_apply_ne (hcb.trans_le hba).ne', zero_mul]
    intro t ht
    rw [← h0]
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · rfl
    · by_contra hne
      have hre : ∀ (f : ℂ →L[ℝ] ℝ), f (h t a b) = f (h 0 a b) := fun f => by
        obtain ⟨c, hc', he⟩ := exists_hasDerivAt_eq_slope (fun s => f (h s a b)) (fun _ => f 0)
          htpos (f.continuous.comp_continuousOn (hc.mono (Icc_subset_Icc_right ht.2)))
          fun s hs => f.hasFDerivAt.comp_hasDerivAt s (hz s ⟨hs.1, hs.2.trans_le ht.2⟩)
        rw [map_zero, eq_comm, div_eq_zero_iff, or_iff_left (by linarith)] at he
        linarith
      exact hne (Complex.ext (hre Complex.reCLM) (hre Complex.imCLM))

/-- A holonomy representation of a connection unipotent on the boundary takes the classes of
smooth loops in the boundary to upper unitriangular matrices. -/
theorem hasHolonomy_unitriangular (hu : A.IsUnipotentOnBoundary) {x₀ : M}
    {ρ : FundamentalGroup M x₀ →*
      MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin n) (Fin n) ℂ →* ℂ)} (hρ : A.HasHolonomy x₀ ρ) (γ : Path x₀ x₀)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ γ.extend (Icc 0 1))
    (hb : ∀ t, γ t ∈ (𝓡∂ 3).boundary M) {i j : Fin n} (hji : j ≤ i) :
    ((ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) : Matrix (Fin n) (Fin n) ℂ) - 1)
      i j = 0 :=
  hu.hasHolonomyAlong_unitriangular (Γ := γ.symm.extend) (fun _ _ => hb _)
    (by simpa only [Path.symm_symm] using hρ γ.symm (contMDiffOn_symm_extend hγ)) hji

end Gauge.Connection.IsUnipotentOnBoundary
