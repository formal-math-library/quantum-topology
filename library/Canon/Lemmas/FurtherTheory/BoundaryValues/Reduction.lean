/-
Boundary values in the Lie algebra of a closed subgroup, read by parallel transport.
-/
import Canon.Gauge.CheegerChernSimons.BoundaryValues
import Canon.Lemmas.FurtherTheory.BoundaryValues.ProductIntegral
import Canon.Lemmas.FurtherTheory.BoundaryValues.Transport
import Canon.Lemmas.Gauge.Patching.LimitValues
import Canon.Lemmas.Manifold.PointsInto

/-!
# Boundary values and parallel transport

## Main statement

* `FurtherTheory.BoundaryValues.hasBoundaryValuesIn_lieAlgebra_iff`: the boundary values of a
  connection lie in the Lie algebra of a closed group `S` exactly when the holonomies along the
  smooth paths in the boundary lie in `S`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace FurtherTheory.BoundaryValues

variable {m : ℕ} [NeZero m] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace m) M] [IsManifold (𝓡∂ m) ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}

/-- For a closed group `S`, the connection `A` has boundary values in the Lie algebra of `S`
exactly when its holonomies along the smooth paths in the boundary lie in `S`. -/
theorem hasBoundaryValuesIn_lieAlgebra_iff {S : Submonoid 𝔸} (hS : IsClosed (S : Set 𝔸))
    (A : Gauge.Connection (𝓡∂ m) M G) :
    HasBoundaryValuesIn A (Gauge.lieAlgebra S) ↔
      ∀ Γ : ℝ → M, (∀ t ∈ Icc (0 : ℝ) 1, Γ t ∈ (𝓡∂ m).boundary M) →
        ∀ g, A.HasHolonomyAlong Γ g → g ∈ S := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  refine ⟨?_, fun h x hx v hv => ?_⟩
  · rintro h Γ hΓb g ⟨hΓ, k, h0, hk, -, rfl⟩
    have hc := continuousOn_apply_velocity A.smooth' hΓ
    refine mem_of_hasDerivWithinAt_mul hS hc (fun t ht => ?_) h0 hk
    have hmem : ∀ s ∈ Ioo (0 : ℝ) 1,
        A (Γ s) ![mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ m) Γ (Icc 0 1) s (1 : ℝ)] ∈
          Gauge.lieAlgebra S := by
      intro s hs
      have hn : Icc (0 : ℝ) 1 ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
      have hm : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ m) Γ s :=
        ((hΓ s (Ioo_subset_Icc_self hs)).mdifferentiableWithinAt (by simp)).mdifferentiableAt hn
      rw [mfderivWithin_of_mem_nhds hn]
      exact h _ (hΓb s (Ioo_subset_Icc_self hs)) _
        (Manifold.mfderiv_apply_zero_eq_zero hm BoundarylessManifold.isInteriorPoint
          (hΓb s (Ioo_subset_Icc_self hs)) (1 : ℝ))
    have hcl := ((hc t ht).mono Ioo_subset_Icc_self).mem_closure
      (by rwa [closure_Ioo zero_ne_one]) hmem
    rwa [(Gauge.isClosed_lieAlgebra hS).closure_eq] at hcl
  · -- the semigroup of the value on a tangent vector is a limit of powers of holonomies
    have key : ∀ w : EuclideanSpace ℝ (Fin m), w 0 = 0 → ∀ t : ℝ, 0 ≤ t →
        NormedSpace.exp (t • A x ![w]) ∈ S := by
      intro w hw t ht
      obtain ⟨ε, hε, p, hp, hpb, hp0, hpv⟩ := Manifold.exists_boundary_path hx hw
      set δ := ε / 2 with hδ
      have hδ0 : 0 < δ := half_pos hε
      have hmap : MapsTo (fun u : ℝ => δ * u) (Icc 0 1) (Ioo (-ε) ε) := fun u hu =>
        ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
      have hΓ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ m) ∞ (fun u => p (δ * u)) (Icc 0 1) :=
        hp.comp (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn hmap
      obtain ⟨k, h0, hk, hhol⟩ := exists_hasHolonomyAlong A hΓ
      have hkS : ∀ s ∈ Icc (0 : ℝ) 1, k s ∈ S := fun s hs =>
        h _ (fun u hu => hpb _ (hmap ⟨mul_nonneg hs.1 hu.1, mul_le_one₀ hs.2 hu.1 hu.2⟩)) _
          (hhol s hs)
      have hvel : (show EuclideanSpace ℝ (Fin m) from mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ m)
          (fun u => p (δ * u)) (Icc 0 1) 0 (1 : ℝ)) = δ • w := by
        have h0mem : δ * 0 ∈ Ioo (-ε) ε := hmap ⟨le_rfl, zero_le_one⟩
        refine (mfderivWithin_comp_const_mul ⟨le_rfl, zero_le_one⟩ hmap
          ((hp _ h0mem).mdifferentiableWithinAt (by simp))).trans ?_
        rw [mfderivWithin_of_isOpen isOpen_Ioo h0mem, mul_zero]
        exact congrArg (δ • ·) hpv
      have hX : ∀ y, y = x → A y ![(δ • w : EuclideanSpace ℝ (Fin m))] = δ • A x ![w] := by
        rintro y rfl
        exact apply_smul_one (E := EuclideanSpace ℝ (Fin m)) (A y) δ w
      have hd := hk 0 ⟨le_rfl, zero_le_one⟩
      rw [h0, one_mul] at hd
      have hd' : HasDerivWithinAt k (δ • A x ![w]) (Icc 0 1) 0 :=
        hd.congr_deriv ((congrArg (fun u : EuclideanSpace ℝ (Fin m) => A (p (δ * 0)) ![u])
          hvel).trans (hX _ (by rw [mul_zero, hp0])))
      have := exp_smul_mem_of_hasDerivWithinAt hS h0 hd' hkS (div_nonneg ht hδ0.le)
      rwa [smul_smul, div_mul_cancel₀ _ hδ0.ne'] at this
    intro t
    rcases le_total 0 t with ht | ht
    · exact key v hv t ht
    · have h1 := key ((-1 : ℝ) • v) (by simp [hv]) (-t) (neg_nonneg.2 ht)
      have h2 := apply_smul_one (E := EuclideanSpace ℝ (Fin m)) (A x) (-1) v
      have h3 := congrArg (fun X : 𝔸 => NormedSpace.exp ((-t) • X)) h2
      simp only [smul_smul, neg_mul_neg, mul_one] at h3
      exact h3 ▸ h1

end FurtherTheory.BoundaryValues
