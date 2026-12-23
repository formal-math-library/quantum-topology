/-
A two-sided circle that bounds a disc between a tube and a surface about it has a meridian chart.
-/
import Canon.Bridge.Proofs.KneserMilnor.PlanarCut
import Canon.Bridge.Proofs.Waldhausen.Basic
import Canon.Lemmas.FurtherProofs.ContactClass.TubeSide.TwoSided

/-!
# Meridian charts off a tube

A two-sided circle in the surface `h = 0` about a tube `k ≤ 0` that bounds a singular disc between
the two is the rim of a meridian disc whose chart lies off the tube, its cylinder near the circle.

## Main results

* `FurtherProofs.ContactClass.IsTwoSidedCircle.exists_isMeridianChart`: the chart.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

open Canon Canon.Chartwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {k h : M → ℝ}

/-- The product of two functions is regular at a regular zero of the one off those of the other. -/
theorem mfderiv_mul_ne_zero (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    {x : M} (hx : h x = 0) (hkx : k x ≠ 0) (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => h y * k y) x ≠ 0 := fun h0 => by
  refine hreg (ContinuousLinearMap.ext fun v => ?_)
  have h1 := DFunLike.congr_fun ((hh.mdifferentiable (by simp) x).hasMFDerivAt.mul
    (hk.mdifferentiable (by simp) x).hasMFDerivAt).mfderiv v
  have h2 : (0 : ℝ) = h x * differential (𝓡 3) 𝓘(ℝ, ℝ) k x v +
      k x * differential (𝓡 3) 𝓘(ℝ, ℝ) h x v := (DFunLike.congr_fun h0 v).symm.trans h1
  rw [hx, zero_mul, zero_add] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left hkx

/-- A two-sided circle in the surface that bounds a singular disc off the tube has a meridian chart
off the tube in which the surface is near the circle. -/
theorem IsTwoSidedCircle.exists_isMeridianChart [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hkreg : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hkh : ∀ x, k x ≤ 0 → 0 < h x) {γ : Circle → M} (hγ : IsTwoSidedCircle h γ)
    {F : closedBall (0 : ℂ) 1 → M} (hF : Continuous F) (hF0 : ∀ z, 0 ≤ k (F z) ∧ 0 ≤ h (F z))
    (hFγ : ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = γ u) {O : Set M}
    (hO : IsOpen O) (hγO : range γ ⊆ O) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℝ) M, IsMeridianChart h e ∧ (∀ x ∈ e.target, 0 < k x) ∧
      (∀ p ∈ e.source, ‖p.1‖ = 1 → e p ∈ O) ∧ (fun z => e (z, 0)) '' sphere 0 1 = range γ := by
  classical
  obtain ⟨r, R, A, hr, hr1, hR, hA, hinj, hA0, hAγ⟩ := hγ
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => h x * k x := hh.mul hk
  have hk0 {x} (hx : h x = 0) : 0 < k x := not_le.1 fun hle => (hkh x hle).ne' hx
  have hqreg (x) (hx : h x * k x = 0) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => h x * k x) x ≠ 0 := by
    rcases mul_eq_zero.1 hx with h0 | h0
    · exact mfderiv_mul_ne_zero hk hh h0 (hk0 h0).ne' (hreg x h0)
    · rw [show (fun x => h x * k x) = fun x => k x * h x from funext fun x => mul_comm _ _]
      exact mfderiv_mul_ne_zero hh hk h0 (hkh x h0.le).ne' (hkreg x h0)
  let F' : ℂ → M := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then F ⟨z, hz⟩ else F ⟨0, by simp⟩
  have hF' {z} (hz : z ∈ closedBall (0 : ℂ) 1) : F' z = F ⟨z, hz⟩ := dif_pos hz
  have hAr : A '' sphere 0 1 = range γ := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, (hAγ ⟨z, hz⟩).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, u.2, hAγ u⟩
  obtain ⟨e, he, he', hsrc, hsign, hrim⟩ := exists_meridianChart_of_isCompact_zeros hq hqreg
    (isClosed_singleton.preimage hq.continuous).isCompact hr hr1 hR hA hinj
    (fun z hz => (hA0 z hz).2) (fun z hz => by simp [(hA0 z hz).1]) (F := F')
    (continuousOn_iff_continuous_domRestrict.2 (hF.congr fun z => (hF' z.2).symm))
    (fun z hz => by
      rw [hF' hz]
      exact mul_nonneg (hF0 _).2 (hF0 _).1)
    (fun z hz => by
      rw [hF' (mem_closedBall_zero_iff.2 hz.le)]
      exact (hFγ _ ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ rfl).trans (hAγ _).symm)
  have hγ0 {x} (hx : x ∈ range γ) : h x = 0 := by
    obtain ⟨u, rfl⟩ := hx
    rw [← hAγ u]
    exact (hA0 u (Circle.norm_coe u ▸ ⟨hr1, hR⟩)).1
  have hrim' (z : ℂ) (hz : ‖z‖ = 1) : e (z, 0) ∈ range γ :=
    (hrim.trans hAr).subset ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩
  -- the part of the chart off the tube in which the surface is near the circle
  have hW : IsOpen (e.source ∩ e ⁻¹' {x | 0 < k x} ∩
      ({p | ‖p.1‖ ≠ 1} ∪ e.source ∩ e ⁻¹' O)) :=
    (e.isOpen_inter_preimage (isOpen_lt continuous_const hk.continuous)).inter
      ((isOpen_ne_fun (continuous_norm.comp continuous_fst) continuous_const).union
        (e.isOpen_inter_preimage hO))
  have hsub : ∀ p ∈ (e.restrOpen _ hW).source,
      p ∈ e.source ∧ 0 < k (e p) ∧ (‖p.1‖ = 1 → e p ∈ O) := fun p hp =>
    ⟨hp.1, hp.2.1.2, fun h1 => (hp.2.2.resolve_left fun h2 => h2 h1).2⟩
  refine ⟨e.restrOpen _ hW, ⟨he.mono fun p hp => hp.1, he'.mono fun x hx => hx.1, ?_,
    fun p hp => ?_, fun p hp => ?_⟩, fun x hx => ?_, fun p hp => (hsub p hp).2.2, hrim.trans hAr⟩
  · rintro ⟨z, t⟩ ⟨hz, rfl : t = 0⟩
    have hz1 := mem_closedBall_zero_iff.1 hz
    have hp := hsrc (show ((z, (0 : ℝ)) : ℂ × ℝ) ∈ closedBall 0 1 ×ˢ {0} from ⟨hz, rfl⟩)
    refine ⟨hp, ⟨hp, ?_⟩, ?_⟩
    · rcases hz1.lt_or_eq with h1 | h1
      · have h2 := ((hsign _ hp).1).2 h1
        exact not_le.1 fun h3 => (mul_nonpos_of_nonneg_of_nonpos (hkh _ h3).le h3).not_gt h2
      · exact hk0 (hγ0 (hrim' z h1))
    · by_cases h1 : ‖z‖ = 1
      · exact Or.inr ⟨hp, hγO (hrim' z h1)⟩
      · exact Or.inl h1
  · obtain ⟨h1, h2, -⟩ := hsub p hp
    exact (mul_pos_iff_of_pos_right h2).symm.trans (hsign p h1).1
  · obtain ⟨h1, h2, -⟩ := hsub p hp
    exact (mul_eq_zero_iff_right h2.ne').symm.trans (hsign p h1).2
  · have h1 := (hsub _ ((e.restrOpen _ hW).map_target hx)).2.1
    rwa [show e ((e.restrOpen _ hW).symm x) = x from e.right_inv hx.1] at h1

end FurtherProofs.ContactClass

end
