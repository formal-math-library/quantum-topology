/-
Locally Lipschitz almost complex structures over a cobordism on the double covers of the surface.
-/
import Canon.Lemmas.InstantonFloer.OrbifoldLipschitz
import Canon.Lemmas.FurtherProofs.SingularCobordism.ConeMetric

/-!
# Lifts of endomorphisms to double covers

A field of endomorphisms of the tangent spaces of `ℝ × S³` which is locally Lipschitz on the
orbifold of a surface comes, near each point, from a field of linear maps on a double cover which is
branched along the surface.  These maps are Lipschitz, and they are small on vertical vectors near
the branch points.

## Main definitions

* `FurtherProofs.Orbifold.structureVector`: the images of tangent vectors.
* `FurtherProofs.Orbifold.IsLiftBound`: the bounds for the maps on the double cover.

## Main result

* `FurtherProofs.Orbifold.exists_isLiftBound`: the maps on the double covers.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Filter SingularInstanton Module
open Metric (sphere)

noncomputable section

namespace FurtherProofs.Orbifold

attribute [local instance] fact_finrank_four

variable {S U : Set (ℝ × ℍ[ℝ])} {ζ : ℝ → ℍ[ℝ] → ℂ} {J : Gram4}
  {L : ℝ × ℍ[ℝ] × ℂ → ℝ × ℍ[ℝ] × ℂ →L[ℝ] ℝ × ℍ[ℝ]}
  {q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The image under the field `J` of the tangent vector at `q` with the components `c`. -/
def structureVector (J : Gram4) (q : ℝ × ℍ[ℝ]) (c : Fin 4 → ℝ) : ℝ × ℍ[ℝ] :=
  ((J q.1 q.2).mulVec c 0, ∑ a : Fin 3, (J q.1 q.2).mulVec c a.succ • (q.2 * imUnit a))

theorem structureVector_vecMul (J : Gram4) (q : ℝ × ℍ[ℝ]) (t : Fin 4 → ℝ)
    (M : Matrix (Fin 4) (Fin 4) ℝ) :
    structureVector J q (Matrix.vecMul t M) = ∑ μ, t μ • structureVector J q (M μ) := by
  have h1 (i : Fin 4) : (J q.1 q.2).mulVec (Matrix.vecMul t M) i =
      ∑ μ, t μ * (J q.1 q.2).mulVec (M μ) i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  refine Prod.ext ?_ ?_
  · simp [structureVector, h1, Prod.fst_sum]
  · simp only [structureVector, h1, Prod.snd_sum, Prod.smul_snd, Finset.sum_smul, Finset.smul_sum,
      mul_smul]
    exact Finset.sum_comm

/-- A field of linear maps on a double cover which has values zero on the vertical vectors at the
branch points is small on these vectors near them. -/
private theorem exists_norm_apply_le (hζ : IsSurfaceFunctionOn S U ζ) (hU : cylinderPoint q ∈ U)
    (hS : cylinderPoint q ∈ S) (hL : LocallyLipschitzOn (doubleCover U ζ) L)
    (h0 : ∀ v ∈ doubleCover U ζ, v.2.2 = 0 → ∀ z, L v (0, 0, z) = 0) :
    ∃ K : ℝ, ∀ᶠ u in 𝓝 (q, (0 : ℂ)), u.2 ^ 2 = onCylinder ζ u.1 → ∀ z,
      ‖L (rootPoint Prod.fst Prod.snd u) (0, 0, z)‖ ≤ K * ‖u.2‖ * ‖z‖ := by
  have hT : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) =
      finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 2 := by simp
  have h1 := (eventually_cylinderPoint_mem hζ.1 hU).mono fun z hz => contMDiffAt_onCylinder hζ hz
  have h2 : onCylinder ζ q = 0 := (hζ.2.2.1 _ _ (norm_toQuaternion_coe q.2) hU).2 hS
  obtain ⟨t, ht, ht0⟩ := exists_coordinates hT (surjective_mfderiv_onCylinder hζ hU hS)
  obtain ⟨P, hP⟩ := exists_isCoverChart hT h1 h2 ht ht0
  set ψ : ℂ × EuclideanSpace ℝ (Fin 2) → ℝ × ℍ[ℝ] × ℂ := rootPoint P Prod.fst
  have hψ : ContDiffAt ℝ 1 ψ (0, t q) := ((contMDiffAt_rootPoint hP.contMDiffAt.self_of_nhds
    contDiff_fst.contMDiff.contMDiffAt).contDiffAt).of_le (by simp)
  obtain ⟨C, W, hW, hC⟩ := hψ.exists_lipschitzOnWith
  have hψ0 : ψ (0, t q) = (q.1, toQuaternion q.2, 0) := by
    simp only [ψ, rootPoint, hP.apply_zero h2]
  have hq : ψ (0, t q) ∈ doubleCover U ζ := hψ0 ▸
    ⟨norm_toQuaternion_coe _, hU, by rw [zero_pow two_ne_zero]; exact h2.symm⟩
  obtain ⟨K, D, hD, hK⟩ := hL hq
  have h3 : ∀ᶠ e in 𝓝 (0, t q), e ∈ W ∧ ψ e ∈ doubleCover U ζ ∧ ψ e ∈ D := by
    have h4 : ∀ᶠ e in 𝓝 (0, t q), ψ e ∈ doubleCover U ζ := by
      filter_upwards [hP.eq, hP.contMDiffAt.self_of_nhds.continuousAt.eventually
        ((hP.apply_zero h2).symm ▸ eventually_cylinderPoint_mem hζ.1 hU)] with e h5 h6
      exact ⟨norm_toQuaternion_coe _, h6, h5.1.symm⟩
    filter_upwards [hW, h4, hψ.continuousAt.eventually (eventually_nhdsWithin_iff.1 hD)]
      with e h5 h6 h7 using ⟨h5, h6, h7 h6⟩
  have hc (c : ℝ) : Tendsto (fun u : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) × ℂ =>
      (c • u.2, t u.1)) (𝓝 (q, 0)) (𝓝 (0, t q)) := by
    have h4 : ContinuousAt (fun u : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) × ℂ =>
        (c • u.2, t u.1)) (q, 0) := (continuousAt_snd.const_smul c).prodMk
      (ContinuousAt.comp (f := Prod.fst) ht.self_of_nhds.continuousAt continuousAt_fst)
    simpa [ContinuousAt] using h4
  refine ⟨K * C, ?_⟩
  filter_upwards [(hc 0).eventually h3, (hc 1).eventually h3,
    continuousAt_fst.eventually (f := Prod.fst) hP.apply_eq] with u h4 h5 h6 hu z
  simp only [zero_smul, one_smul] at h4 h5
  have h7 : ψ (u.2, t u.1) = rootPoint Prod.fst Prod.snd u := by
    simp only [ψ, rootPoint, h6 _ hu]
  have h8 : L (ψ (0, t u.1)) (0, 0, z) = 0 := h0 _ h4.2.1 rfl z
  have h9 : dist (ψ (u.2, t u.1)) (ψ (0, t u.1)) ≤ C * ‖u.2‖ := by
    refine (hC.dist_le_mul _ h5.1 _ h4.1).trans_eq ?_
    simp [Prod.dist_eq]
  have h10 : ‖((0, 0, z) : ℝ × ℍ[ℝ] × ℂ)‖ = ‖z‖ := by simp [Prod.norm_def]
  rw [← sub_zero (L _ _), ← h8, ← h7, ← sub_apply, ← h10]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  gcongr
  rw [← dist_eq_norm, mul_assoc]
  exact (hK.dist_le_mul _ h5.2.2 _ h4.2.2).trans (by gcongr)

/-- The field `L` of linear maps is Lipschitz near the point `v`, and small on vertical vectors. -/
structure IsLiftBound (D : Set (ℝ × ℍ[ℝ] × ℂ)) (L : ℝ × ℍ[ℝ] × ℂ → ℝ × ℍ[ℝ] × ℂ →L[ℝ] ℝ × ℍ[ℝ])
    (K : ℝ) (v : ℝ × ℍ[ℝ] × ℂ) : Prop where
  norm_le : ‖L v‖ ≤ K
  norm_sub_le : ∀ᶠ v' in 𝓝[D] v, ‖L v' - L v‖ ≤ K * ‖v' - v‖
  norm_apply_le (z : ℂ) : ‖L v (0, 0, z)‖ ≤ K * ‖v.2.2‖ * ‖z‖

/-- **Lifts of locally Lipschitz endomorphisms** to the double covers. -/
theorem exists_isLiftBound (hJ : IsOrbifoldLipschitz S J)
    (q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ∃ U ζ L K w, cylinderPoint q ∈ U ∧
      IsSurfaceFunctionOn S U ζ ∧ w ^ 2 = onCylinder ζ q ∧
      (∀ v ∈ doubleCover U ζ, ∀ c z, 2 * v.2.2 * z = surfaceDeriv ζ (v.1, v.2.1) c →
        L v (liftVector v.2.1 c z) = structureVector J (v.1, v.2.1) c) ∧
      ∀ᶠ u in 𝓝 (q, w), u.2 ^ 2 = onCylinder ζ u.1 →
        IsLiftBound (doubleCover U ζ) L K (rootPoint Prod.fst Prod.snd u) := by
  obtain ⟨U, ζ, L₀, hU, hζ, hL₀, h1⟩ := hJ q.1 (toQuaternion q.2) (norm_toQuaternion_coe _)
  let A : ℝ × ℍ[ℝ] × ℂ →L[ℝ] ℝ × ℍ[ℝ] := (ContinuousLinearMap.id ℝ ℝ).prodMap (.fst ℝ ℍ[ℝ] ℂ)
  set L : ℝ × ℍ[ℝ] × ℂ → ℝ × ℍ[ℝ] × ℂ →L[ℝ] ℝ × ℍ[ℝ] := fun v => A ∘L L₀ v with hLdef
  have hL : LocallyLipschitzOn (doubleCover U ζ) L := fun v hv => by
    obtain ⟨K, D, hD, hK⟩ := hL₀ hv
    exact ⟨_, D, hD, (ContinuousLinearMap.compL ℝ (ℝ × ℍ[ℝ] × ℂ) (ℝ × ℍ[ℝ] × ℂ) (ℝ × ℍ[ℝ])
      A).lipschitz.comp_lipschitzOnWith hK⟩
  have h2 : ∀ v ∈ doubleCover U ζ, ∀ c z, 2 * v.2.2 * z = surfaceDeriv ζ (v.1, v.2.1) c →
        L v (liftVector v.2.1 c z) = structureVector J (v.1, v.2.1) c := by
    intro v hv c z hz
    obtain ⟨z', -, h3⟩ := h1 v.1 v.2.1 v.2.2 hv c z hz
    exact congrArg A h3
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w ^ 2 = onCylinder ζ q := ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  set π : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) × ℂ → ℝ × ℍ[ℝ] × ℂ :=
    rootPoint Prod.fst Prod.snd
  have hπ : ContinuousAt π (q, w) := by
    have h3 := contMDiff_cylinderPoint.continuous.comp
      (continuous_fst (X := ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Y := ℂ))
    exact ((continuous_fst.comp h3).prodMk
      ((continuous_snd.comp h3).prodMk continuous_snd)).continuousAt
  have hq : π (q, w) ∈ doubleCover U ζ := ⟨norm_toQuaternion_coe _, hU, hw⟩
  have h3 : ∀ᶠ u in 𝓝 (q, w), u.2 ^ 2 = onCylinder ζ u.1 → π u ∈ doubleCover U ζ := by
    filter_upwards [(continuous_fst.continuousAt (x := (q, w))).eventually
      (eventually_cylinderPoint_mem hζ.1 hU)] with u hu hu'
    exact ⟨norm_toQuaternion_coe _, hu, hu'⟩
  obtain ⟨K, D, hD, hK⟩ := hL hq
  have h4 : ∀ᶠ u in 𝓝 (q, w), u.2 ^ 2 = onCylinder ζ u.1 → ‖L (π u)‖ ≤ ‖L (π (q, w))‖ + K := by
    filter_upwards [h3, hπ.eventually (eventually_nhdsWithin_iff.1 hD),
      hπ.eventually (Metric.closedBall_mem_nhds _ one_pos)] with u h5 h6 h7 hu
    have h8 := (hK.dist_le_mul _ (h6 (h5 hu)) _ (mem_of_mem_nhdsWithin hq hD)).trans
      (mul_le_of_le_one_right K.2 h7)
    rw [dist_eq_norm] at h8
    exact (norm_le_norm_add_norm_sub' (L (π u)) (L (π (q, w)))).trans (add_le_add_right h8 _)
  have h5 : ∃ K : ℝ, ∀ᶠ u in 𝓝 (q, w), u.2 ^ 2 = onCylinder ζ u.1 → ∀ z,
      ‖L (π u) (0, 0, z)‖ ≤ K * ‖u.2‖ * ‖z‖ := by
    by_cases hS : cylinderPoint q ∈ S
    · have h5 : w = 0 := (pow_eq_zero_iff two_ne_zero).1
        (hw.trans ((hζ.2.2.1 _ _ (norm_toQuaternion_coe q.2) hU).2 hS))
      rw [h5]
      refine exists_norm_apply_le hζ hU hS hL fun v hv hv0 z => ?_
      have h6 := h2 v hv 0 z (by simp [hv0, surfaceDeriv])
      simpa [liftVector, structureVector, ← Prod.zero_eq_mk] using h6
    · have h5 : 0 < ‖w‖ := norm_pos_iff.2 fun h5 => hS
        ((hζ.2.2.1 _ _ (norm_toQuaternion_coe q.2) hU).1 (hw.symm.trans (by simp [h5])))
      refine ⟨(‖L (π (q, w))‖ + K) / (‖w‖ / 2), ?_⟩
      filter_upwards [h4, continuousAt_snd.norm.eventually_const_lt (half_lt_self h5)]
        with u h6 h7 hu z
      have h8 : ‖((0, 0, z) : ℝ × ℍ[ℝ] × ℂ)‖ = ‖z‖ := by simp [Prod.norm_def]
      rw [← h8]
      refine ContinuousLinearMap.le_of_opNorm_le _ ((h6 hu).trans ?_) _
      rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos h5)]
      gcongr
  obtain ⟨K', hK'⟩ := h5
  refine ⟨U, ζ, L, max K' (‖L (π (q, w))‖ + K), w, hU, hζ, hw, h2, ?_⟩
  filter_upwards [h3, h4, hK', hπ.eventually (eventually_nhdsWithin_iff.1
    (eventually_eventually_nhdsWithin.2 hD))] with u h6 h7 h8 h9 hu
  refine ⟨(h7 hu).trans (le_max_right _ _), ?_, fun z => (h8 hu z).trans ?_⟩
  · filter_upwards [h9 (h6 hu)] with v h10
    have h11 := hK.dist_le_mul _ h10 _ ((h9 (h6 hu)).self_of_nhdsWithin (h6 hu))
    rw [dist_eq_norm, dist_eq_norm] at h11
    refine h11.trans ?_
    gcongr
    exact (le_add_of_nonneg_left (norm_nonneg (L (π (q, w))))).trans (le_max_right _ _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (norm_nonneg u.2)) (norm_nonneg z)

end FurtherProofs.Orbifold
