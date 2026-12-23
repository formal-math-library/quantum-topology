/-
The roots of a polar map are determined by their velocities at the poles.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.GraphMap
import Canon.Lemmas.GromovWitten.VirtualClass.GluedIso
import Canon.Lemmas.GromovWitten.VirtualClass.HolomorphicLimit
import Canon.Lemmas.GromovWitten.VirtualClass.PolarJoinRoots

/-!
# The velocities of roots

Roots of a polar map are determined by their derivatives at the poles.  So the stable map that is
glued from polar maps along roots depends on these derivatives only, and not on the region where the
roots are defined.

## Main results

* `GromovWitten.PolarMap.IsRoots.eqOn_of_curveDeriv_eq`
* `GromovWitten.IsGraphGlued.equiv_of_curveDeriv_eq`
-/

open Set Filter StableMappingClass.Moduli StableMappingClass.Recon
open GromovWitten.TorusKnotBrane GromovWitten.FixedMaps
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold Topology

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
  sigmaChartedSpace riemannSurface_sigma

noncomputable section

namespace GromovWitten

/-- **Roots with the same velocity** are equal. -/
theorem PolarMap.IsRoots.eqOn_of_curveDeriv_eq {n : ℕ} {μ : Fin n → ℕ} {P : PolarMap μ} {R : ℝ}
    {D D' : Fin n → ℂ → P.curve.carrier} (hR : 0 < R) (hD : P.IsRoots R D) (hD' : P.IsRoots R D')
    {i : Fin n} (h : curveDeriv (D i) 0 1 = curveDeriv (D' i) 0 1) :
    EqOn (D i) (D' i) (rootDisc (μ i) R) := by
  obtain ⟨ζ, -, hζ⟩ := hD.exists_eq_mul hR hD' i
  have h1 : D' i =ᶠ[𝓝 0] fun u => D i (ζ * u) := by
    have h0 : (0 : ℂ) ∈ rootDisc (μ i) R := by
      rwa [mem_rootDisc, norm_zero, zero_pow (P.order_pos i).ne']
    rw [rootDisc_eq_ball (P.order_pos i).ne' hR.le] at h0 hζ
    exact eventually_of_mem (Metric.isOpen_ball.mem_nhds h0) hζ
  have h2 : curveDeriv (D' i) 0 1 = ζ * curveDeriv (D i) 0 1 := by
    rw [← curveDeriv_comp_mul (hD.mdifferentiableAt_zero hR i)]
    exact DFunLike.congr_fun (h1.mfderiv_eq (I := 𝓘(ℂ)) (I' := 𝓘(ℂ))) (1 : ℂ)
  rw [← h] at h2
  obtain rfl := mul_right_cancel₀ (hD.isRootVector hR i).ne_zero ((one_mul _).trans h2)
  intro u hu
  rw [hζ u hu, one_mul]

variable {g d a b e : ℕ} {Γ : FixedGraph g d 0 a b e} {f f' : StableMap g 0 d}
  {P : ∀ v, PolarMap fun i : Fin (slots Γ ![] v).length => placeDegree Γ v i} {R R' : ℝ}
  {D D' : ∀ v, Fin (slots Γ ![] v).length → ℂ → (P v).curve.carrier}

/-- **Stable maps glued from the same polar maps** along roots with the same velocities are
isomorphic. -/
theorem IsGraphGlued.equiv_of_curveDeriv_eq (hR : 1 < R) (hR' : 1 < R')
    (hD : ∀ v, (P v).IsRoots R (D v)) (hD' : ∀ v, (P v).IsRoots R' (D' v))
    (h : ∀ v i, curveDeriv (D v i) 0 1 = curveDeriv (D' v i) 0 1) {j j'}
    (hf : IsGraphGlued Γ f P R D j) (hf' : IsGraphGlued Γ f' P R' D' j') : f ≈ f' := by
  have h1 : ∀ v i, EqOn (D v i) (D' v i) (rootDisc (placeDegree Γ v i) (min R R')) := fun v i =>
    ((hD v).mono (min_le_left ..)).eqOn_of_curveDeriv_eq (one_pos.trans (lt_min hR hR'))
      ((hD' v).mono (min_le_right ..)) (h v i)
  have hl : ∀ i, EqOn (PolarMap.sumRoots _ (leftSlots Γ) (fun v => D (.inl v)) i)
      (PolarMap.sumRoots _ (leftSlots Γ) (fun v => D' (.inl v)) i)
        (rootDisc (Γ.degree i) (min R R')) := fun i u hu =>
    congrArg _ (h1 _ _ (by rwa [← degree_leftSlots, Sigma.eta, Equiv.apply_symm_apply]))
  have hr : ∀ i, EqOn (PolarMap.sumRoots _ (rightSlots Γ) (fun v => D (.inr v)) i)
      (PolarMap.sumRoots _ (rightSlots Γ) (fun v => D' (.inr v)) i)
        (rootDisc (Γ.degree i) (min R R')) := fun i u hu =>
    congrArg _ (h1 _ _ (by rwa [← degree_rightSlots, Sigma.eta, Equiv.apply_symm_apply]))
  have h2 := IsGlued.mono (min_le_right R R') hf'
  obtain ⟨e, he, -⟩ := (IsGlued.mono (min_le_left R R') hf).exists_isMapIso (lt_min hR hR')
    (PolarMap.isRoots_sum _ fun v => (hD (.inl v)).mono (min_le_left ..))
    (PolarMap.isRoots_sum _ fun v => (hD (.inr v)).mono (min_le_left ..))
    { h2 with
      apply_root := fun i u hu hu' h0 => by
        rw [hl i hu, hr i hu', h2.apply_root i u hu hu' h0] }
  exact equiv_iff_exists_isMapIso.2 ⟨e, he⟩

end GromovWitten
